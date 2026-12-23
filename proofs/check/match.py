# Compares a proved listing with the machine code that Go linked. Both are walked together from the first instruction after the
# prologue, and every instruction, branch condition, branch target, call and return has to agree. What is linked and not reached is
# reported, and is an error. A listing is printed by a Dump*.lean: "L" starts a label, "i" is an instruction, and the rest are jumps.
import collections,os,re,subprocess,tempfile

def listing(path):
    B={}
    for l in open(path):
        k,_,r=l.strip().partition(' ')
        if k=='L': B[r]=cur=[]
        elif k: cur.append((k,r.strip()))
    return B
def assemble(gas,objdump,src):
    with tempfile.TemporaryDirectory() as d:
        s,o=os.path.join(d,'a.s'),os.path.join(d,'a.o'); open(s,'w').write(src)
        subprocess.run([gas,'-o',o,s],check=True)
        return subprocess.run([objdump,'-d',o],capture_output=True,text=True,check=True).stdout
class Mismatch(Exception): pass

class Arm64:
    objdump='aarch64-linux-gnu-objdump'; NOP=0xd503201f
    # STR X30,[SP,#-n]!; STUR X29,[SP,#-8]; SUB X29,SP,#8. A function that calls nothing keeps X30 on return.
    PRO={128:[0xf8180ffe,0xf81f83fd,0xd10023fd],80:[0xf81b0ffe,0xf81f83fd,0xd10023fd]}
    EPI={128:[0xf85f83fd,0xf84807fe,0xd65f03c0],80:[0x910123fd,0x910143ff,0xd65f03c0]}
    @staticmethod
    def words(t): return {int(m[1],16):int(m[2],16) for m in re.finditer(r'^ +([0-9a-f]+):\t([0-9a-f]{8})',t,re.M)}
    def __init__(s,B,code,frame,memmove):
        s.M=s.words(code); s.frame=frame; s.memmove=memmove; s.first=min(s.M); s.nx=lambda a:a+4
    def nop(s,a): return s.M.get(a)==s.NOP
    def seq(s,a,W,what):
        for w in W:
            if s.M.get(a)!=w: raise Mismatch(what,hex(a),hex(s.M.get(a,0)),hex(w))
            s.used.add(a); a+=4
        return a
    def pro(s,a): return s.seq(a,s.PRO[s.frame],'prologue')
    def epi(s,a): return s.seq(a,s.EPI[s.frame],'ret')
    def ins(s,a,k,r): return s.seq(a,[int(x) for x in r.split()],r)
    @staticmethod
    def sx(v,b): return v-(1<<b) if v>>(b-1)&1 else v
    def jcc(s,a,c):
        w=s.M[a]
        if w>>24!=0x54 or w&31!=int(c): raise Mismatch('branch',hex(a),hex(w),c)
        s.used.add(a); return a+4*s.sx(w>>5&0x7ffff,19)
    def jmp(s,a):
        w=s.M[a]
        if w>>26!=5: return a
        s.used.add(a); return a+4*s.sx(w&0x3ffffff,26)
    def call(s,a):
        w=s.M[a]
        if w>>26!=0x25 or a+4*s.sx(w&0x3ffffff,26)!=s.memmove: raise Mismatch('call',hex(a),hex(w))
        s.used.add(a)

class Amd64:
    """Verified Garbage prints Intel syntax, so GNU as assembles that, objdump reads it and Go's code, and the texts are compared."""
    objdump='objdump'; gas='as'
    r64={**{f'r{i}':f'r{i}d' for i in range(8,16)},**{'r'+x:'e'+x for x in('ax','bx','cx','dx','si','di')}}
    own=lambda r:r=='PREFETCHW'   # Verified Garbage does not have it
    @staticmethod
    def dis(t): return re.findall(r'^ +([0-9a-f]+):\t(?:[0-9a-f]{2} )+ *(?:\t(.*))?$',t,re.M)
    clean=staticmethod(lambda t:re.sub(r'\s+',' ',re.sub(r'\s*(#|<).*','',t)).strip())
    def __init__(s,B,code,frame,memmove):
        raw=[(int(a,16),t) for a,t in s.dis(code) if t]; s.M=dict(raw); s.frame=frame; s.memmove=memmove; s.first=raw[0][0]
        s.vzu={int(a,16) for a in re.findall(r'^ +([0-9a-f]+):\tc5 f8 77 +\tvzeroupper',code,re.M)}
        n=dict(zip([a for a,_ in raw],[a for a,_ in raw[1:]]+[None])); s.nx=n.__getitem__; s.eqv=collections.Counter()
        u=sorted({r for b in B.values() for k,r in b if k=='i' and not Amd64.own(r)})
        d=[t for _,t in s.dis(assemble(s.gas,s.objdump,'.intel_syntax noprefix\n'+''.join(x+'\n' for x in u))) if t]; assert len(d)==len(u),(len(d),len(u))
        s.X=dict(zip(u,map(s.clean,d)))
    def nop(s,a): c=s.clean(s.M[a]) if a in s.M else ''; return bool(re.match(r'nop|cs nopw|data16',c)) or c=='xchg %ax,%ax'
    def seq(s,a,W,what):
        for w in W:
            if s.clean(s.M[a])!=w: raise Mismatch(what,hex(a),s.M[a],w)
            s.used.add(a); a=s.nx(a)
        return a
    def pro(s,a): return s.seq(a,['push %rbp','mov %rsp,%rbp',f'sub ${s.frame:#x},%rsp'],'prologue')
    def epi(s,a): return s.seq(a,[f'add ${s.frame:#x},%rsp','pop %rbp','ret'],'ret')
    def same(s,p,g):
        """Whether the proved `p` and Go's `g` are the same instruction. The spellings that Go picks are counted."""
        if p==g: return True
        def ok(w): s.eqv[w]+=1; return True
        m=re.fullmatch(r'movz([bw])q (.*),%(\w+)',g)
        if m and p==f'movz{m[1]}l {m[2]},%{s.r64[m[3]]}': return ok('movzx to 64 or 32 bits')
        a,b=(re.fullmatch(r'mov(?:abs)? \$(0x[0-9a-f]+),%(\w+)',x) for x in(p,g))
        if a and b:
            v=int(b[1],16)
            if b[2]==s.r64.get(a[2]) and int(a[1],16)==v<2**32: return ok('mov imm to 32-bit register')
            if a[2]==b[2] and int(a[1],16)==v: return ok('mov imm, movabs')
        m=re.fullmatch(r'(.*\()(%\w+),(%\w+),1(\).*)',g)
        if m and p==f'{m[1]}{m[3]},{m[2]},1{m[4]}': return ok('base and index swapped, scale 1')
        m=re.fullmatch(r'test (%\w+),(%\w+)',g)
        if m and p==f'test {m[2]},{m[1]}': return ok('test operands swapped')
        m=re.fullmatch(r'movdqu (%xmm\d+,%xmm\d+)',g)
        if m and p=='movdqa '+m[1]: return ok('movdqu, movdqa between registers')
        return False
    def ins(s,a,k,r):
        t=s.M[a]; c=s.clean(t)
        if k=='bool': good=re.fullmatch(r'cmpb \$0x0,0x[0-9a-f]+\(%rip\)',c) and f'lz4block.{r}>' in t
        elif r=='PREFETCHW': good=c=='prefetchw 0x200(%rdi)'
        else: good=s.same(s.X[r],c) and (c!='vzeroupper' or a in s.vzu)   # objdump prints that for invalid encodings too
        if not good: raise Mismatch(hex(a),t,r)
        s.used.add(a); return s.nx(a)
    def jcc(s,a,c):
        t=s.clean(s.M[a]).split()
        if t[0]!='j'+c: raise Mismatch('branch',hex(a),t,c)
        s.used.add(a); return int(t[1],16)
    def jmp(s,a):
        t=s.clean(s.M[a]).split()
        if t[0]!='jmp': return a
        s.used.add(a); return int(t[1],16)
    def call(s,a):
        t=s.clean(s.M[a]).split()
        if t[0]!='call' or int(t[1],16)!=s.memmove: raise Mismatch('call',hex(a),s.M[a])
        s.used.add(a)

def match(arch,B,code,frame,memmove):
    """Returns the numbers of labels and of instructions that agree, or raises Mismatch."""
    A=arch(B,code,frame,memmove); A.used=set(); seen=set(); silent={}; work=[('L_entry',A.pro(A.first))]
    while work:
        l,a=work.pop()
        if (l,a) in seen: continue
        seen.add((l,a)); start=a
        for k,r in B[l]:
            while A.nop(a): A.used.add(a); a=A.nx(a)
            if a not in A.M: raise Mismatch(l,'past the end')
            if k=='jcc': c,t=r.split(); work.append((t,A.jcc(a,c))); a=A.nx(a)
            elif k=='jmp':
                b=A.jmp(a); work.append((r,b))
                if a==b==start: silent[l,a]=r   # Go left out the jump, and nothing is before it
                break
            elif k=='call': A.call(a); a=A.nx(a)
            elif k=='ret': A.epi(a); break
            else: a=A.ins(a,k,r)
        else: raise Mismatch(l,'the listing runs off its end')
    for l,a in silent:
        n=0
        while (l,a) in silent:
            l=silent[l,a]; n+=1
            if n>len(B): raise Mismatch(l,'the listing loops here, and the code does not')
    rest=[hex(a) for a in A.M if a not in A.used and not A.nop(a)]
    if rest: raise Mismatch('linked but not proved',rest)
    left=set(B)-{l for l,_ in seen}
    if left: raise Mismatch('proved but not linked',sorted(left))
    return len(B),len(A.used)
