#!/usr/bin/env python3
"""Checks that lz4's block codec assembly is what the proofs in this directory are about, and that the proofs hold.

  0. Fetches Verified Garbage's instruction models, at the commit VG, into .lake/verified-garbage.
  1. Writes the listings, the files Code.lean, from ../internal/lz4block/*.s. Git does not keep them.
  2. The proofs cover every assembly function in the module, for any system or build tag, but for those in OTHERS.
  3. Lean accepts every proof, from Lean's three standard axioms alone, and so does leanchecker, which gives each one to
     Lean's kernel again.
  4. The proved listings are, instruction by instruction, the machine code that Go links.

Needs git, lake, go, and GNU binutils for x86-64 and for aarch64-linux-gnu."""
import concurrent.futures,os,re,shutil,subprocess,sys,tempfile
sys.dont_write_bytecode=True
D=os.path.dirname(os.path.abspath(__file__)); os.chdir(os.path.dirname(D)); sys.path.insert(0,D)
import match
ASM='../internal/lz4block/'
def die(*a): print('FAIL:',*a); sys.exit(1)

# Git names a commit by a hash of its files, so this fixes what the models say.
VG='22a08b42f3c6193fc57487ef86cad3b5109b4d3b'
def git(*a): return subprocess.run(['git','-C','.lake/verified-garbage',*a],check=True,capture_output=True,text=True).stdout.strip()
def have():
    try: return git('rev-parse','--show-prefix','HEAD').split()==[VG] and not git('status','--porcelain')
    except (OSError,subprocess.CalledProcessError): return False
if not have():
    shutil.rmtree('.lake/verified-garbage',ignore_errors=True); os.makedirs('.lake/verified-garbage')
    try:
        git('init','-q'); git('remote','add','origin','https://github.com/pyca/verified-garbage')
        git('sparse-checkout','set','--no-cone','/lean/VerifiedGarbage/TCB/','/LICENSE*')
        git('fetch','-q','--depth=1','--filter=blob:none','origin',VG); git('-c','advice.detachedHead=false','checkout','-q',VG)
    except subprocess.CalledProcessError as e: die('cannot fetch Verified Garbage:',e.stderr.strip())
    if not have(): die('.lake/verified-garbage is not Verified Garbage at',VG)
print('models: Verified Garbage at',VG[:12])

for arch in('amd64','arm64'):
    for d,s in(('Decode','decode'),('Fast','encode'),('HC','hc')):
        out,asm=f'Lz4/{arch.upper()}/{d}/Code.lean',f'{s}_{arch}.s'
        r=subprocess.run([sys.executable,'-I','check/gen.py',ASM+asm],capture_output=True,text=True)
        if r.returncode: die('gen.py does not know something in',asm+':',r.stderr.strip().split('\n')[-1])
        if os.path.exists(out) and r.stdout==open(out).read(): continue
        open(out,'w').write(r.stdout); print('wrote',out,'from',asm)
print('listings: up to date with the assembly')

# Each function, and the size of its frame, with what arm64 saves there.
FUNCS=[('amd64','decodeBlock',0x68),('arm64','decodeBlock',128)]+[(a,f,n) for f in('compressBlockChunk','hcNext16','hcNext32') for a,n in(('amd64',0x40),('arm64',80))]
PROVED={f'internal/lz4block/{f}_{a}.s':fns for a in('amd64','arm64') for f,fns in dict(decode=['decodeBlock'],encode=['compressBlockChunk'],hc=['hcNext16','hcNext32']).items()}
# Assembly that has no proof here: questions about the CPU, the checksum, and the 32-bit arm decoder.
OTHERS={'internal/lz4block/cpu_amd64.s':['cpuHasAVX2','cpuHasPrefetchW'],'internal/lz4block/decode_arm.s':['decodeBlock'],
  **{f'internal/xxh32/xxh32zero_{a}.s':['ChecksumZero','update'] for a in('amd64','arm64','arm')}}
# Reads the files, and not what Go builds from them, which depends on the system and on build tags.
found={}
for p,ds,fs in os.walk('..'):
    ds[:]=[d for d in ds if not d.startswith('.') and os.path.join(p,d)!='../proofs']
    for f in fs:
        if not f.endswith(('.s','.S','.h','.syso')): continue
        n=os.path.relpath(os.path.join(p,f),'..'); text=re.sub(r'//.*','',open(os.path.join(p,f),errors='replace').read())
        found[n]=re.findall(r'\bTEXT\b\s*·?([^\s,(]*)',text)
        # A macro or a condition could make a proved function another one on another system.
        if n in PROVED and (x:={l for l in map(str.strip,text.split('\n')) if l.startswith('#')}-{'#include "textflag.h"','#include "funcdata.h"'}): die(n,'has preprocessor lines that the proofs do not cover:',*sorted(x))
listed=PROVED|OTHERS
for n in sorted(found.keys()|listed.keys()):
    have,want=set(found.get(n,[])),set(listed.get(n,[]))
    if n not in listed or have-want: die('assembly with no proof:',n,*sorted(have-want),'- prove it, or list it in OTHERS in check/check.py')
    if n not in found or want-have: die('check/check.py lists assembly that is not there:',n,*sorted(want-have))
    if len(found[n])!=len(have): die(n,'has a function twice:',*found[n])
print('functions: all assembly is proved, but for',*(f'{n} ({", ".join(fns)})' for n,fns in OTHERS.items()))

THEOREMS=[f'Lz4.{a}.{t}' for a in ('AMD64','ARM64') for t in ('Decode.decodeBlock_vg','Fast.compress_vg','HC.hcNext16_vg','HC.hcNext32_vg','Decode.decodeBlock_go','Fast.compress_go','HC.hcNext16_go','HC.hcNext32_go')]+[
  'Lz4.Enc.compressBlock_ok','Lz4.Hc.compressBlockHC_ok']
for p,_,fs in os.walk('Lz4'):
    for f in fs:
        if f.endswith('.lean') and re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|skipKernelTC)\b',open(os.path.join(p,f)).read()): die('not allowed in a proof:',os.path.join(p,f))
r=subprocess.run(['lake','build','Lz4','VerifiedGarbage.TCB.X86_64.Print','VerifiedGarbage.TCB.AArch64.Encode'],capture_output=True,text=True); out=r.stdout+r.stderr
if r.returncode:
    # A signal, as when memory runs out, leaves no error to print.
    print('\n'.join(re.findall(r'^error: .*(?:\n(?!\S+ \[|\w+: ).*){0,20}',out,re.M))[:8000] or out[-2000:])
    die(f'lake build, exit status {r.returncode}. If the assembly has changed, the proofs about what changed need repair')
ax=dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",out))
for t in THEOREMS:
    if t not in ax: die('no report of the axioms of',t)
    if set(re.split(r',\s*',ax[t]))-{'propext','Classical.choice','Quot.sound'}: die(t,'depends on',ax[t])
mods=sorted(os.path.join(p,f)[:-5].replace(os.sep,'.') for p,_,fs in os.walk('Lz4') for f in fs if f.endswith('.lean'))
# One process for each, as one for all of them needs over 6 GB of memory.
with concurrent.futures.ThreadPoolExecutor(min(4,len(os.sched_getaffinity(0)))) as ex:
    for m,r in zip(mods,ex.map(lambda m:subprocess.run(['lake','env','leanchecker',m],capture_output=True,text=True),mods)):
        if r.returncode: ex.shutdown(cancel_futures=True); die('leanchecker:',m,(r.stdout+r.stderr)[-4000:])
print(f'proofs: Lean accepts all {len(THEOREMS)} theorems, and leanchecker all {len(mods)} modules')

with tempfile.TemporaryDirectory() as T:
    for d in('Amd64','Arm64'):
        r=subprocess.run(['lake','env','lean',f'check/Dump{d}.lean'],capture_output=True,text=True)
        if r.returncode: die(f'Dump{d}.lean',r.stdout[-2000:]+r.stderr[-2000:])
        for part in re.split(r'^== ',r.stdout,flags=re.M)[1:]: n,_,b=part.partition('\n'); open(f'{T}/{d}.{n}','w').write(b)
    for arch in('amd64','arm64'):
        bin=f'{T}/{arch}.test'; subprocess.run(['go','test','-c','-o',bin,'./internal/lz4block'],cwd='..',env=dict(os.environ,GOARCH=arch,GOOS='linux',CGO_ENABLED='0'),check=True)
        A=dict(amd64=match.Amd64,arm64=match.Arm64)[arch]
        sym=lambda n:re.search(rf'^([0-9a-f]+) .* {re.escape(n)}$',subprocess.run([A.objdump,'-t',bin],capture_output=True,text=True,check=True).stdout,re.M)
        memmove=int(sym('runtime.memmove.abi0')[1],16)
        for a,fn,frame in FUNCS:
            if a!=arch: continue
            code=subprocess.run([A.objdump,'-d',f'--disassemble=github.com/pierrec/lz4/v4/internal/lz4block.{fn}.abi0',bin],capture_output=True,text=True,check=True).stdout
            try: l,n=match.match(A,match.listing(f'{T}/{arch.capitalize()}.{fn}'),code,frame,memmove)
            except match.Mismatch as e: die(arch,fn,'is not the proved listing:',*e.args)
            print(f'machine code: {arch} {fn}, {l} labels and {n} instructions, with padding, agree')
print('ok')
