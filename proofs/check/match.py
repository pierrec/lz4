# Compares a proved listing with the machine code that Go linked. Both are walked together from the first instruction after the
# prologue, and the bytes of every instruction, the condition and target of every branch, and every call and return have to agree. What
# is linked and not reached is an error too. Dump.lean prints the listings: "L" starts a label, "i" is an instruction, "bool" is
# CMPB $0 with one of Go's variables, and the rest are jumps.
import re,struct
class Mismatch(Exception): pass

def listing(text):
    B={}
    for l in text.split('\n'):
        k,_,r=l.strip().partition(' ')
        if k=='L': B[r]=cur=[]
        elif k: cur.append((k,bytes(map(int,r.split())) if k=='i' else r))
    return B

def linked(path):
    """The symbols of an executable for Linux: the address and the bytes of each, or no bytes if the file has none for it."""
    f=open(path,'rb').read(); off,n=struct.unpack_from('<40xQ12xH',f)
    S=[struct.unpack_from('<IIQQQQIIQQ',f,off+64*i) for i in range(n)]   # name, type, flags, address, offset, size, link
    tab=next(s for s in S if s[1]==2); names=S[tab[6]][4]; r={}
    for name,_,_,sec,a,size in struct.iter_unpack('<IBBHQQ',f[tab[4]:tab[4]+tab[5]]):
        s=S[sec] if 0<sec<n else None; at=s and s[4]+a-s[3]
        r[f[names+name:f.index(0,names+name)].decode()]=a,f[at:at+size] if s and s[1]==1 else b''
    return r

i32=lambda b:int.from_bytes(b,'little',signed=True)
class Arm64:
    NOPS=[bytes.fromhex('1f2003d5')]
    # STR X30,[SP,#-n]!; STUR X29,[SP,#-8]; SUB X29,SP,#8. A function that calls nothing keeps X30 on return.
    PRO={0:'',128:'fe0f18f8 fd831ff8 fd2300d1',80:'fe0f1bf8 fd831ff8 fd2300d1'}
    EPI={0:'c0035fd6',128:'fd835ff8 fe0748f8 c0035fd6',80:'fd230191 ff430191 c0035fd6'}
    @staticmethod
    def spellings(p): return [p]
    @staticmethod
    def branch(c):
        """The kind of jump that c starts with, its condition, where it goes from its start, and its length."""
        w=int.from_bytes(c[:4],'little'); rel=lambda v,b:4*(v-(v>>(b-1)<<b))
        if w>>24==0x54 and not w&16: return 'jcc',w&15,rel(w>>5&0x7ffff,19),4
        if w>>24==0xb4: return 'jcc',16+(w&31),rel(w>>5&0x7ffff,19),4   # CBZ
        if w>>26 in(5,0x25): return 'jmp' if w>>26==5 else 'call',None,rel(w&0x3ffffff,26),4

class Amd64:
    # As Go's assembler pads.
    NOPS=[bytes.fromhex(x) for x in('90','6690','0f1f00','0f1f4000','0f1f440000','660f1f440000','0f1f8000000000','0f1f840000000000','660f1f840000000000')]
    # PUSHQ BP; MOVQ SP, BP; SUBQ $n, SP, and back.
    PRO={0:''}|{n:f'55 4889e5 4883ec{n:02x}' for n in(0x68,0x40)}
    EPI={0:'c3'}|{n:f'4883c4{n:02x} 5d c3' for n in(0x68,0x40)}
    @staticmethod
    def spellings(p):
        """The proved instruction p, and what Go's assembler has in its place. MOVBQZX and MOVWQZX from memory have a REX.W, to say that
        the register has 64 bits, and p clears its upper half anyway. Between registers, MOVOU is MOVDQU, and p is MOVDQA."""
        if m:=re.fullmatch(rb'([\x40-\x4f]?)(\x0f[\xb6\xb7][\x00-\xbf].*)',p,re.S): return [p,bytes([(m[1] or b'\x40')[0]|8])+m[2]]
        if re.fullmatch(rb'\x66[\x40-\x4f]?\x0f\x6f[\xc0-\xff]',p): return [p,b'\xf3'+p[1:]]
        return [p]
    @staticmethod
    def branch(c):
        if 0x70<=c[0]<0x80: return 'jcc',c[0]&15,2+i32(c[1:2]),2
        if c[0]==0x0f and 0x80<=c[1]<0x90: return 'jcc',c[1]&15,6+i32(c[2:6]),6
        if c[0]==0xeb: return 'jmp',None,2+i32(c[1:2]),2
        if c[0] in(0xe9,0xe8): return 'jmp' if c[0]==0xe9 else 'call',None,5+i32(c[1:5]),5

def match(A,B,symbols,pkg,fn,frame):
    """Returns the numbers of labels and of instructions that agree, or raises Mismatch."""
    pkg=f'github.com/pierrec/lz4/v4/internal/{pkg}.'; base,code=symbols[pkg+fn+'.abi0']; used={}
    def nop(a): return max((len(x) for x in A.NOPS if code.startswith(x,a)),default=0)
    def take(a,n): used[a]=n; return a+n
    def whole(a,h,what):
        for p in map(bytes.fromhex,h.split()):
            if not code.startswith(p,a): raise Mismatch(what,hex(base+a),code[a:a+16].hex(),p.hex())
            a=take(a,len(p))
        return a
    def jump(a,kind,cond=None):
        k,c,d,n=A.branch(code[a:]) or(None,)*4
        if (k,c)!=(kind,cond): raise Mismatch(kind,cond,hex(base+a),code[a:a+16].hex())
        take(a,n); return a+d,a+n
    seen=set(); silent={}; work=[('L_entry',whole(0,A.PRO[frame],'prologue'))]
    while work:
        l,a=work.pop()
        if (l,a) in seen: continue
        seen.add((l,a)); start=a
        for k,r in B[l]:
            while n:=nop(a): a=take(a,n)
            if not 0<=a<len(code): raise Mismatch(l,'past the end')
            if k=='jcc': c,t=r.split(); b,a=jump(a,k,int(c)); work.append((t,b))
            elif k=='jmp':
                b=jump(a,k)[0] if (A.branch(code[a:]) or k)[0]==k else a; work.append((r,b))
                if a==b==start: silent[l,a]=r   # Go left out the jump, and nothing is before it
                break
            elif k=='call':
                b,a=jump(a,k)
                if base+b!=symbols['runtime.memmove.abi0'][0]: raise Mismatch('call',hex(base+a),hex(base+b))
            elif k=='ret': whole(a,A.EPI[frame],k); break
            elif k=='bool':
                if code[a:a+2]!=b'\x80\x3d' or code[a+6]!=0 or base+a+7+i32(code[a+2:a+6])!=symbols[pkg+r][0]: raise Mismatch(r,hex(base+a),code[a:a+16].hex())
                a=take(a,7)
            else:
                p=next((p for p in A.spellings(r) if code.startswith(p,a)),None)
                if not p: raise Mismatch(l,hex(base+a),code[a:a+16].hex(),r.hex())
                a=take(a,len(p))
        else: raise Mismatch(l,'the listing runs off its end')
    for l,a in silent:
        n=0
        while (l,a) in silent:
            l=silent[l,a]; n+=1
            if n>len(B): raise Mismatch(l,'the listing loops here, and the code does not')
    a,n=0,0
    while a<len(code):
        if a not in used and len(code)-a<16 and not any(code[a:]): break   # what fills an arm64 function up to 16 bytes
        if a not in used and not nop(a): raise Mismatch('linked but not proved',hex(base+a),code[a:a+16].hex())
        n+=a in used; a+=used.get(a) or nop(a)
    if n!=len(used): raise Mismatch('two ways to read the same bytes')
    left=set(B)-{l for l,_ in seen}
    if left: raise Mismatch('proved but not linked',sorted(left))
    return len(B),len(used)
