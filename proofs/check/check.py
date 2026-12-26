#!/usr/bin/env python3
"""Checks that lz4's block codec assembly is what the proofs in this directory are about, and that the proofs hold.

  0. Fetches Verified Garbage's instruction models and go2lean, at the commits that REPOS names, into .lake.
  1. Writes the listings, the files Code.lean, from ../internal/lz4block/*.s, and has go2lean write a model in Lean of the
     Go code there into .lake/model. Git keeps neither. Every amd64 and arm64 system builds the Go files that go2lean reads.
  2. The proofs cover every assembly function in the module, for any system or build tag, but for those in OTHERS.
  3. Lean accepts every proof, and so does leanchecker, which gives each one to Lean's kernel again. The proofs use only
     Lean's three standard axioms, and for the Go code those that its trusted functions keep their contracts, each of which
     another theorem proves from what is trusted of the function.
  4. The proved listings are, byte for byte, the machine code that Go links.

Needs git, lake and go (1.24 or later)."""
import concurrent.futures,os,re,shutil,subprocess,sys,tempfile
sys.dont_write_bytecode=True
D=os.path.dirname(os.path.abspath(__file__)); os.chdir(os.path.dirname(D)); sys.path.insert(0,D)
import match
ASM='../internal/lz4block/'
def die(*a): print('FAIL:',*a); sys.exit(1)

# The files that it uses of each repository. Git names a commit by a hash of its files, so this fixes what they say.
REPOS={'verified-garbage':('https://github.com/pyca/verified-garbage','22a08b42f3c6193fc57487ef86cad3b5109b4d3b',['/lean/VerifiedGarbage/TCB/','/LICENSE*']),
  'go2lean':('https://github.com/lizthegrey/go2lean','8a9527a39a458a0dcb5c3a2d963749a96092f640',['/lean/','/cmd/','/internal/','/std/','/go.*','/.gitignore','/LICENSE*'])}
for name,(url,commit,files) in REPOS.items():
    repo='.lake/'+name
    def git(*a): return subprocess.run(['git','-C',repo,*a],check=True,capture_output=True,text=True).stdout.strip()
    def have():
        try: return git('rev-parse','--show-prefix','HEAD').split()==[commit] and not git('status','--porcelain')
        except (OSError,subprocess.CalledProcessError): return False
    if not have():
        os.makedirs(repo,exist_ok=True)
        try:
            # This leaves what Lean has built, and Lake builds again only what is out of date.
            git('init','-q'); git('config','remote.origin.url',url); git('sparse-checkout','set','--no-cone',*files)
            git('fetch','-q','--depth=1','--filter=blob:none','origin',commit); git('-c','advice.detachedHead=false','checkout','-q','-f',commit); git('clean','-qfd')
        except subprocess.CalledProcessError as e: die('cannot fetch',name+':',e.stderr.strip())
        if not have(): die(repo,'is not',name,'at',commit)
    print('fetched:',name,'at',commit[:12])

for arch in('amd64','arm64'):
    for d,s in(('Decode','decode'),('Fast','encode'),('HC','hc')):
        out,asm=f'Lz4/{arch.upper()}/{d}/Code.lean',f'{s}_{arch}.s'
        r=subprocess.run([sys.executable,'-I','check/gen.py',ASM+asm],capture_output=True,text=True)
        if r.returncode: die('gen.py does not know something in',asm+':',r.stderr.strip().split('\n')[-1])
        if os.path.exists(out) and r.stdout==open(out).read(): continue
        open(out,'w').write(r.stdout); print('wrote',out,'from',asm)
print('listings: up to date with the assembly')

# The model of lz4block, and of the package with the errors that it returns.
MODELS=['internal/lz4block/lz4block_gen.lean','internal/lz4errors/lz4errors_gen.lean']
with tempfile.TemporaryDirectory() as T:
    subprocess.run(['go','build','-o',T+'/go2lean','./cmd/go2lean'],cwd='.lake/go2lean',check=True)
    models={}
    for arch in('amd64','arm64'):
        # A copy, because go2lean writes its other files into the module.
        shutil.copytree('../internal',f'{T}/{arch}/internal',ignore=lambda d,fs:[f for f in fs if f in('testdata','_gen') or f.endswith('_test.go')])
        shutil.copy('../go.mod',f'{T}/{arch}/go.mod'); open(f'{T}/{arch}/lakefile.toml','w').write('[[lean_lib]]\nroots = [\n]\n')
        r=subprocess.run([T+'/go2lean','gen','./internal/lz4block'],cwd=f'{T}/{arch}',env=dict(os.environ,GOOS='linux',GOARCH=arch,CGO_ENABLED='0',GOFLAGS='-tags=lean'),capture_output=True,text=True)
        if r.returncode: die('go2lean:',(r.stdout+r.stderr)[-4000:])
        models[arch]=[open(f'{T}/{arch}/{m}').read() for m in MODELS]
    if models['amd64']!=models['arm64']: die('the Go code in internal/lz4block has another model on arm64 than on amd64')
for m,s in zip(MODELS,models['amd64']): os.makedirs('.lake/model/'+os.path.dirname(m),exist_ok=True); open('.lake/model/'+m,'w').write(s)
print('model: up to date with the Go code')
# go2lean read the files that Linux builds with the tag lean. Without it, every system must build the same, but for contract_lean.go.
def files(goos,arch,cgo,*tags): return subprocess.run(['go','list',*tags,'-f','{{.ImportPath}}: {{.GoFiles}} {{.CgoFiles}} {{.SFiles}}',*('./'+os.path.dirname(m) for m in MODELS)],
    cwd='..',env=dict(os.environ,GOOS=goos,GOARCH=arch,CGO_ENABLED=cgo,GOFLAGS=''),check=True,capture_output=True,text=True).stdout
systems=re.findall(r'^(\w+)/(amd64|arm64)$',subprocess.run(['go','tool','dist','list'],check=True,capture_output=True,text=True).stdout,re.M)
for goos,arch in systems:
    model,built=files('linux',arch,'0','-tags=lean').replace(' contract_lean.go',''),files(goos,arch,'1')
    if model!=built: die(f'the model is not of the files that {goos}/{arch} builds. It is of\n{model}and not of\n{built}')
print(f'Go files: the model is of those that all {len(systems)} amd64 and arm64 systems build')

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
  'Lz4.Enc.Valid.decode']+[f'internal.lz4block.{f}.contract' for f in('decodeBlock','compressBlockChunk','hcNext16','hcNext32')]
# The theorems about the Go code, and the functions in assembly whose contracts each takes for axioms.
# Those contracts are theorems in THEOREMS, if a call of the function is a run of its machine code.
GO={'UncompressBlock':['decodeBlock'],'Compressor.CompressBlock':['compressBlockChunk'],'CompressorHC.CompressBlock':['hcNext16','hcNext32']}
TRUST={t:{'propext','Classical.choice','Quot.sound'} for t in THEOREMS}|{f'internal.lz4block.{f}.correct':{'propext','Classical.choice','Quot.sound',*(f'internal.lz4block.{t}.trusted' for t in ts)} for f,ts in GO.items()}
for p,_,fs in os.walk('Lz4'):
    for f in fs:
        if f.endswith('.lean') and re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|skipKernelTC)\b',open(os.path.join(p,f)).read()): die('not allowed in a proof:',os.path.join(p,f))
r=subprocess.run(['lake','build','Lz4','VerifiedGarbage.TCB.X86_64.Encode','VerifiedGarbage.TCB.AArch64.Encode'],capture_output=True,text=True); out=r.stdout+r.stderr
if r.returncode:
    # A signal, as when memory runs out, leaves no error to print.
    print('\n'.join(re.findall(r'^error: .*(?:\n(?!\S+ \[|\w+: ).*){0,20}',out,re.M))[:8000] or out[-2000:])
    die(f'lake build, exit status {r.returncode}. If the assembly, or the Go code around it, has changed, the proofs about what changed need repair')
ax=dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",out))
for t in TRUST:
    if t not in ax: die('no report of the axioms of',t)
    if set(re.split(r',\s*',ax[t]))-TRUST[t]: die(t,'depends on',ax[t])
mods=sorted(os.path.join(p,f)[:-5].replace(os.sep,'.') for p,_,fs in os.walk('Lz4') for f in fs if f.endswith('.lean'))+[m[:-5].replace('/','.') for m in MODELS]
# One process for each, as one for all of them needs over 6 GB of memory.
with concurrent.futures.ThreadPoolExecutor(min(4,len(os.sched_getaffinity(0)))) as ex:
    for m,r in zip(mods,ex.map(lambda m:subprocess.run(['lake','env','leanchecker',m],capture_output=True,text=True),mods)):
        if r.returncode: ex.shutdown(cancel_futures=True); die('leanchecker:',m,(r.stdout+r.stderr)[-4000:])
print(f'proofs: Lean accepts all {len(TRUST)} theorems, and leanchecker all {len(mods)} modules')

r=subprocess.run(['lake','env','lean','check/Dump.lean'],capture_output=True,text=True)
if r.returncode: die('Dump.lean',r.stdout[-2000:]+r.stderr[-2000:])
listings={n:match.listing(b) for n,_,b in(p.partition('\n') for p in re.split(r'^== ',r.stdout,flags=re.M)[1:])}
with tempfile.TemporaryDirectory() as T:
    for arch,A in dict(amd64=match.Amd64,arm64=match.Arm64).items():
        bin=f'{T}/{arch}.test'; subprocess.run(['go','test','-c','-o',bin,'./internal/lz4block'],cwd='..',env=dict(os.environ,GOARCH=arch,GOOS='linux',CGO_ENABLED='0'),check=True)
        symbols=match.linked(bin)
        for a,fn,frame in FUNCS:
            if a!=arch: continue
            try: l,n=match.match(A,listings[f'{arch} {fn}'],symbols,fn,frame)
            except match.Mismatch as e: die(arch,fn,'is not the proved listing:',*e.args)
            print(f'machine code: {arch} {fn}, {l} labels and {n} instructions, with padding, agree')
for f,ts in GO.items(): print(f'Go code: {f}, if a call of {" or ".join(ts)} is a run of its machine code')
print('ok')
