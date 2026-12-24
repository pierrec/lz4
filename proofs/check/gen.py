# Prints decode_*.s, encode_*.s or hc_*.s, for amd64 or arm64, as Lean data in the steps of Lz4/Machine.lean. Refuses what it does not
# know. Usage: gen.py FILE.s
import os,re,sys
file=os.path.basename(sys.argv[1]); kind,arch=re.fullmatch(r'(decode|encode|hc)_(amd64|arm64)\.s',file).groups(); x86,hc,dec=arch=='amd64',kind=='hc',kind=='decode'

# What the functions differ in: their names, the size of frame and arguments, the arguments and the results.
def fp(s): return {f'{n}+{8*k}(FP)':l for k,n,l in((int(k),n,l or n) for k,n,l in(re.fullmatch(r'(\d+):(\w+)(?:=(\w+))?',w).groups() for w in s.split()))}
if dec:
    TEXT={'decodeBlock':'$104-80'}; DEF={'decodeBlock':'code'}
    A=fp('0:dst_base=dstBase 1:dst_len=dstLen 3:src_base=srcBase 4:src_len=srcLen 6:dict_base=dictBase 7:dict_len=dictLen'); RS=fp('9:ret=o0')
    FR='mto mfrom mlen k0 k1 k2 k3 k4 k5 k6 k7 one tail'.split()   # `slots` in Lz4/Decode/Machine.lean
elif hc:
    TEXT={'hcNext16':'$64-104','hcNext32':'$64-104'}; DEF={'hcNext16':'code16','hcNext32':'code32'}
    A=fp('0:src 1:hash 2:chain 3:seqs 4:from=from_ 5:si 6:low 7:sn 8:longest 9:depth 10:room'); RS=fp('11:size=o0 12:searched=o1')
else:
    TEXT={'compressBlockChunk':'$64-120'}; DEF={'compressBlockChunk':'code'}
    A=fp('0:dst_base=dstBase 1:dst_len=dstLen 3:src_base=srcBase 4:src_len=srcLen 6:table 7:inUse 8:si 9:stop 10:di 11:anchor'); RS=fp('12:nextSi=o0 13:nextDi=o1 14:nextAnchor=o2')

num=lambda o:int(o[1:],0)%2**64
BIG={0x0101010101010101:'x0101010101010101',0x0001000100010001:'x1000100010001'}
src=lambda o:f'(.i {BIG.get(num(o),num(o))})' if o[0]=='$' else f'(.r {r(o)})'
mem=lambda o:'(' in o
F=lambda v:'.x'+re.fullmatch(r'[XF]([0-3])',v)[1]
def adr(o):
    m=re.fullmatch(r'(-?\d+)?\((\w+)\)(?:\((\w+)(\*1)?\))?',o); assert m and (not m[3] or bool(m[4])==x86) and (x86 or not(m[1] and m[3])),o
    return f'⟨{r(m[2])}, {"some "+r(m[3]) if m[3] else "none"}, {int(m[1] or 0)}⟩'
def table(o,w):
    """An entry of w bytes in one of the tables: which one, its address and the entry."""
    m=re.fullmatch(r'\((\w+)\)\((\w+)(?:\*([24])|<<([12]))\)',o)
    if dec or not m: return None
    t='u' if m[1]==U else 't'; assert w==int(m[3] or 2**int(m[4])) and w==(W if hc else dict(t=2,u=4)[t]),o
    return f'.{t}',r(m[1])+' '+r(m[2])
def listed(o,s): m=re.fullmatch(r'(\d*)\((\w+)\)',o); assert hc and m and m[2]==('SI' if x86 else 'R5'),o; return f'.qput {r(m[2])} {int(m[1] or 0)} {r(s)}'
get=lambda t,d:f'.tget {t[0]} {r(d)} {t[1]}'
put=lambda t,s:f'.tput {t[0]} {t[1]} {r(s)}'

if x86:
    regs='AX BX CX DX SI DI R8 R9 R10 R11 R12 R13 R14'.split()
    def r(x): assert x in regs,x; return '.'+x.lower()
    S=dict(zip(range(0,104,8),FR if dec else ('pos anc ptr mx mb best back off' if hc else 'ptr end_ sn anc off mb ll stop').split()))
    def slot(o): m=re.fullmatch(r'(\d*)\(SP\)',o); return '.'+S[int(m[1] or 0)] if m else None
    U='CX' if hc else 'DX'
    C=dict(JB='b',JCS='b',JAE='ae',JA='a',JBE='be',JE='e',JEQ='e',JZ='e',JNE='ne',JNZ='ne',JG='g',JLE='le',JL='l',JGE='ge')
else:
    N=dict(zip([0,1,2,3,5,6,7,8,9,10],'ax cx dx bx si di r8 r9 r10 r11'.split()))
    N|={6:'r8',7:'r9',8:'di',9:'r14',10:'r10',11:'r11',12:'r12',13:'r13'} if dec else \
      {1:'cx',2:'dx',5:'si',6:'di',7:'r8',8:'r9',9:'r10',10:'r11',11:'r12',12:'r13',13:'r14',19:'best',20:'pos',21:'mb',22:'off',23:'ptr',24:'mx',25:'back',26:'anc'} if hc else \
      {4:'r4',11:'one',12:'r12',13:'r13',14:'r14',19:'anc',20:'sn',21:'ptr',22:'off',23:'mb',24:'ll',25:'stop',26:'end_'}
    S=dict(zip(range(8,112,8),FR)) if dec else {}
    def slot(o): m=re.fullmatch(r'(\d*)\(RSP\)',o); return '.'+S[int(m[1] or 0)] if m else None
    def r(x): m=re.fullmatch(r'R(\d+)',x); assert m and int(m[1]) in N,x; return '.'+N[int(m[1])]
    U='R1' if hc else 'R2'; SC=('R15','R16')
    C=dict(BLO='b',BHS='ae',BHI='a',BLS='be',BEQ='e',BNE='ne',BGT='g',BLE='le',BLT='l',BGE='ge')
    def pair(o): m=re.fullmatch(r'\((F\d), (F\d)\)',o); assert m,o; return F(m[1]),F(m[2])

def amd64(b,k):
    """The step that starts at line k of block b, and how many lines it is."""
    o,a=b[k]; s,d=a if len(a)==2 else a*2 if a else ('',''); one=lambda x:(x,1)
    if o=='MOVQ' and d=='X0':
        assert b[k+1:k+5]==[('PUNPCKLQDQ',['X0','X0'])]+[('MOVOU',['X0',f'X{i}']) for i in(1,2,3)],b[k:k+5]; return f'.splat {r(s)}',5
    if o=='VMOVDQU':
        s,d=b[k][1][0],b[k+2][1][1]; assert s[0]==d[0]=='(' and b[k:k+4]==[(o,[s,'Y0']),(o,['32'+s,'Y1']),(o,['Y0',d]),(o,['Y1','32'+d])],b[k:k+4]
        return f'.copy64 {r(d[1:-1])} {r(s[1:-1])}',4
    if o=='BYTE': assert b[k:k+4]==[('BYTE',['$0x0f']),('BYTE',['$0x0d']),('BYTE',['$0x8f']),('LONG',['$512'])],b[k:k+4]; return '.prefetchw',4
    if o=='BSRQ': assert s==d and b[k+1]==('XORQ',['$0x3f',d]),b[k:k+2]; return f'.clz {r(d)}',2
    if o=='VZEROUPPER': return one('.vzeroupper')
    if o=='CMPB': assert d=='$0'; return one(f".feat .{ {'·hasAVX2(SB)':'avx2','·hasPrefetchW(SB)':'pfw'}[s]}")
    if o=='MOVQ':
        if s in A: return one(f'.arg {r(d)} .{A[s]}')
        if d in RS: return one(f'.res .{RS[d]} {r(s)}')
        if slot(d): return one(f'.mov {slot(d)} {src(s)}')
        if slot(s): return one(f'.mov {r(d)} (.r {slot(s)})')
        if mem(s): return one(f'.ld 8 {r(d)} {adr(s)}')
        if mem(d): return one(f'.st 8 {adr(d)} {src(s)}')
        assert s!='$0'; return one(f'.mov {r(d)} {src(s)}')
    if o=='MOVWQZX':
        if mem(s): t=table(s,2); return one(get(t,d) if t else f'.ld 2 {r(d)} {adr(s)}')
        return one(f'.uxth {r(d)} {r(s)}')
    if o=='MOVL':
        if mem(s): t=table(s,4); return one(get(t,d) if t else f'.ld 4 {r(d)} {adr(s)}')
        if mem(d): t=table(d,4); return one(put(t,s) if t else listed(d,s) if hc else f'.st 4 {adr(d)} {src(s)}')
        if s[0]=='$': assert 0<num(s)<2**32; return one(f'.mov {r(d)} {src(s)}')
        return one(f'.uxtw {r(d)} {r(s)}')
    if o=='MOVW': t=table(d,2); return one(put(t,s) if t else f'.st 2 {adr(d)} {r(s) and src(s)}')
    if o=='MOVB': return one(f'.st 1 {adr(d)} {src(s)}')
    if o=='MOVBQZX': return one(f'.ld 1 {r(d)} {adr(s)}')
    if o=='MOVOU': return one(f'.ldx {F(d)} {adr(s)}' if mem(s) else f'.stx {adr(d)} {F(s)}')
    if o=='LEAQ': return one(f'.lea {r(d)} {adr(s)}')
    if o in('ADDQ','SUBQ','ORQ'): return one(f'.{dict(ADDQ="add",SUBQ="subs",ORQ="or")[o]} {r(d)} {r(d)} {f"(.r {slot(s)})" if slot(s) else src(s)}')
    if o in('ANDQ','SHLQ','SHRQ','SHRL','ROLL'): return one(f'.{dict(ANDQ="ands",SHLQ="shl",SHRQ="shr",SHRL="shrw",ROLL="rolw")[o]} {r(d)} {r(d)} {num(s)}')
    if o=='XORQ':
        if mem(s): return one(f'.xorm {r(d)} {adr(s)}')
        assert s==d; return one(f'.zero {r(d)}')
    if o in('IMULQ','IMULL'): return one(f'.{dict(Q="mul",L="mulw")[o[-1]]} {r(d)} {r(d)} {r(s)}')
    if o=='INCQ': return one(f'.inc {r(d)}')
    if o=='DECQ': return one(f'.dec {r(d)}')
    if o=='CMPQ': return one(f'.cmp {r(s)} {f"(.r {slot(d)})" if slot(d) else src(d)}')
    if o=='CMPL': return one(f'.cmpm {r(s)} {adr(d)}' if mem(d) else f'.cmpw {r(s)} {r(d)}')
    if o=='TESTQ' and s!=d: return one(f'.tst {r(d)} {src(s)}')
    if o in('TESTQ','BSFQ'): assert s==d; return one(f'.{dict(TESTQ="test",BSFQ="ctz")[o]} {r(d)}')
    if o.startswith('CMOVQ'): return one(f'.csel .{dict(EQ="e",HI="a",LT="l",GT="g")[o[5:]]} {r(d)} {r(s)} {r(d)}')
    if o=='BTSL':
        if b[k+1][0]=='CMOVQCC': z,e=b[k+1][1]; return f'.seen {r(e)} {r(z)} {r(d)} {r(s)} none',2
        return one(f'.mark {r(d)} {r(s)} none')
    assert 0,(o,a)

def arm64(b,k):
    """The same. R15 and R16 are scratch registers, which no step names: nothing reads them after it."""
    o,a=b[k]; s,d=a[0],a[-1]; one=lambda x:(x,1); n=b[k+1] if k+1<len(b) else ('',['']); n2=b[k+2] if k+2<len(b) else None
    if o=='ADD' and d in SC:
        q,x=n; at=[j for j,y in enumerate(x) if re.fullmatch(rf'-?\d+\({d}\)',y)]; assert len(at)==1 and q in('MOVD','MOVWU','MOVHU','MOVBU','FMOVQ'),(b[k],n)
        i=at[0]; at=f"⟨{r(a[1])}, some {r(s)}, {int(x[i].split('(')[0])}⟩"
        if q=='FMOVQ': return (f'.stx {at} {F(x[0])}' if i else f'.ldx {F(x[1])} {at}'),2
        assert i==0; return f'.ld {dict(MOVD=8,MOVWU=4,MOVHU=2,MOVBU=1)[q]} {r(x[1])} {at}',2
    if d in SC and o=='MOVWU' and mem(s): assert n[0]=='CMPW' and n[1][0]==d; return f'.cmpm {r(n[1][1])} {adr(s)}',2
    if d in SC and o=='MOVD' and mem(s):
        e=n[1][-1]; assert n==('EOR',[d,e,e]) and n2==('TST',[e,e]),(n,n2); return f'.xorm {r(e)} {adr(s)}',3
    if d in SC and o=='MOVD' and slot(n[1][1]): assert s[0]=='$' and n[0]=='MOVD' and n[1][0]==d; return f'.mov {slot(n[1][1])} {src(s)}',2
    if d in SC and o=='MOVD': assert s[0]=='$' and n[0]=='MOVB' and n[1][0]==d; return f'.st 1 {adr(n[1][1])} {src(s)}',2
    if o=='RBIT': assert s==d and n==('CLZ',[d,d]); return f'.ctz {r(d)}',2
    if o=='CLZ': assert s==d; return one(f'.clz {r(d)}')
    if o=='LSLW':
        assert r(a[1])=='.one'
        if n[0]=='TSTW': w=n[1][0]; q,e=n2; assert n[1]==[w,d] and q=='CSEL' and e[0]=='EQ' and e[2]==e[3] and b[k+3]==('ORRW',[d,w,w]),b[k:k+4]; return f'.seen {r(e[3])} {r(e[1])} {r(w)} {r(s)} (some {r(d)})',4
        w=n[1][-1]; assert n==('ORRW',[d,w,w]); return f'.mark {r(w)} {r(s)} (some {r(d)})',2
    if o=='FLDPQ': x,y=pair(d); return one(f'.ldx2 {x} {y} {adr(s)}')
    if o=='FSTPQ': x,y=pair(s); return one(f'.stx2 {adr(d)} {x} {y}')
    if o=='VDUP': assert b[k:k+4]==[(o,[s,f'V{i}.D2']) for i in range(4)],b[k:k+4]; return f'.splat {r(s)}',4
    if o=='MOVD':
        if s in A: return one(f'.arg {r(d)} .{A[s]}')
        if d in RS: return one(f'.res .{RS[d]} {r(s)}')
        if slot(d): return one(f'.mov {slot(d)} {src(s)}')
        if slot(s): return one(f'.mov {r(d)} (.r {slot(s)})')
        if mem(s): return one(f'.ld 8 {r(d)} {adr(s)}')
        if mem(d): return one(f'.st 8 {adr(d)} {src(s)}')
        return one(f'.mov {r(d)} {src(s)}')
    if o in('MOVHU','MOVWU') and not mem(s): return one(f'.uxt{o[3].lower()} {r(d)} {r(s)}')
    if o=='MOVHU': t=table(s,2); return one(get(t,d) if t else f'.ld 2 {r(d)} {adr(s)}')
    if o=='MOVWU': t=table(s,4); return one(get(t,d) if t else f'.ld 4 {r(d)} {adr(s)}')
    if o=='MOVH': t=table(d,2); return one(put(t,s) if t else f'.st 2 {adr(d)} {src(s)}')
    if o=='MOVW': t=table(d,4); return one(put(t,s) if t else listed(d,s) if hc else f'.st 4 {adr(d)} {src(s)}')
    if o=='MOVBU': return one(f'.ld 1 {r(d)} {adr(s)}')
    if o=='MOVB': return one(f'.st 1 {adr(d)} {src(s)}')
    if o=='FMOVQ': return one(f'.ldx {F(d)} {adr(s)}' if mem(s) else f'.stx {adr(d)} {F(s)}')
    if o=='SUBS' and s=='$1': assert a[1]==d; return one(f'.dec {r(d)}')
    if o in('ADD','SUB','SUBS','ORR'): return one(f'.{dict(ORR="or").get(o,o.lower())} {r(d)} {r(a[1])} {src(s)}')
    if o in('AND','ANDS','LSL','LSR','LSRW'): return one(f'.{dict(LSL="shl",LSR="shr",LSRW="shrw").get(o,o.lower())} {r(d)} {r(a[1])} {num(s)}')
    if o=='RORW': return one(f'.rolw {r(d)} {r(a[1])} {32-num(s)}')
    if o in('MUL','MULW'): return one(f'.{o.lower()} {r(d)} {r(a[1])} {r(s)}')
    if o=='CMP': return one(f'.cmp {r(d)} {src(s)}')
    if o=='TST' and s!=d: return one(f'.tst {r(d)} {src(s)}')
    if o=='TST': return one(f'.test {r(d)}')
    if o=='CMPW': return one(f'.cmpw {r(d)} {r(s)}')
    if o=='CSEL': return one(f'.csel .{dict(EQ="e",HI="a",LT="l",GT="g")[s]} {r(d)} {r(a[1])} {r(a[2])}')
    assert 0,(o,a)

fns,B={},None
for l in open(sys.argv[1]):
    l=l.split('//')[0].strip()
    if l.startswith('TEXT'):
        m=re.fullmatch(r'TEXT ·(\w+)\(SB\),(?: NOSPLIT,)? (\S+)',l); assert m and TEXT[m[1]]==m[2] and m[1] not in fns,l
        fns[m[1]]=B={'entry':[]}; cur='entry'
    elif B is None or not l or l=='NO_LOCAL_POINTERS' or l.startswith('PCALIGN'): continue
    elif l.endswith(':'): n=l[:-1]; assert n not in B,n; B[cur].append(('JMP',[n])); cur=n; B[n]=[]
    else: o,_,a=l.partition(' '); B[cur].append((o,[x.strip() for x in re.split(r',(?![^(]*\))',a)] if a else []))
assert list(fns)==list(TEXT) and len({tuple(B) for B in fns.values()})==1
for B in fns.values():
    for b in B.values():
        # What follows a jump or a return is never reached.
        for k,(o,a) in enumerate(b):
            if o in C or o=='JMP': assert a[0] in B,a
            if o in('JMP','RET'): del b[k+1:]; break
def lines(b):
    k=0
    while k<len(b):
        o,a=b[k]
        if o in C: yield f'.jcc .{C[o]} .L_{a[0]}'; k+=1
        elif o=='JMP': yield f'.jmp .L_{a[0]}'; k+=1
        elif o=='RET': yield '.ret'; k+=1
        elif o=='CALL': assert dec and a==['runtime·memmove(SB)'],a; yield '.call'; k+=1
        else:
            x,n=(amd64 if x86 else arm64)(b,k); k+=n
            yield f'.i ({x})'
fn='HC' if hc else 'Decode' if dec else 'Fast'; ns=f'Lz4.{arch.upper()}.{fn}'
print(f'import Lz4.{fn}.Machine\n'+('' if x86 else 'import Lz4.ARM64.Vg\n')+f'/-! Generated by gen.py from lz4\'s {file}: {len(B)} labels{" each" if hc else ""}, '
  +' and '.join(str(sum(map(len,B.values()))) for B in fns.values())+f' lines. -/\nnamespace {ns}\nopen Lz4.{fn}')
if x86 and not dec: print('/-- The numbers in the frame, from SP up. -/\ndef slots : List N := ['+', '.join('.'+n for n in S.values())+']')
if not x86: print('/-- The register that each number is in. -/\ndef regs : N → Option VG.AArch64.Reg\n'+''.join(f'  | .{n} => some .x{k}\n' for k,n in N.items())+'  | _ => none')
for f,B in fns.items():
    W=4 if f=='hcNext32' else 2
    print(f'def {DEF[f]} : Lab → List Ln')
    for b in B: print(f'  | .L_{b} => [\n    '+',\n    '.join(lines(B[b]))+']')
    if dec and not x86: print('  | _ => []')   # labels that amd64 alone has
print(f'end {ns}')
