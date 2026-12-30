#!/usr/bin/env python3
"""Checks that lz4's assembly, and the Go code around it, is what the proofs in this directory are about, and that the proofs hold.

  0. Fetches Verified Garbage's instruction models, go2lean, and lz4's own specification of the block format, at the commits that REPOS
     names, into .lake.
  1. Writes the listings of the block codec, the files Code.lean, from ../internal/lz4block/*.s, and has go2lean write models in Lean of the
     Go code there and in ../internal/xxh32 and ../internal/lz4stream into .lake/model. Git keeps neither. Every amd64 and arm64 system builds the Go files that go2lean reads.
  2. The proofs cover every assembly function in the module, for any system or build tag, but for those in OTHERS.
  3. Lean accepts every proof, and so does leanchecker, which gives each one to Lean's kernel again. The theorems state what
     Statements.lean says. They use only Lean's three standard axioms, and for the Go code those that its trusted functions keep
     their contracts, each of which another theorem proves from what is trusted of the function.
  4. The proved listings are, byte for byte, the machine code that Go links.

Needs git, lake and go (1.24 or later)."""
import concurrent.futures,os,re,shutil,subprocess,sys,tempfile
sys.dont_write_bytecode=True
D=os.path.dirname(os.path.abspath(__file__)); os.chdir(os.path.dirname(D)); sys.path.insert(0,D)
import match
ASM='../internal/lz4block/'
def die(*a): print('FAIL:',*a); sys.exit(1)

# The files that it uses of each repository. Git names a commit by a hash of its files, so this fixes what they say.
REPOS={'verified-garbage':('https://github.com/pyca/verified-garbage','54397710f36654635cebd3e1db73f6e6efe014fa',['/lean/VerifiedGarbage/TCB/','/LICENSE*']),
  'go2lean':('https://github.com/lizthegrey/go2lean','e86bfbca25d07ece3f87fe665df09cf531916339',['/lean/','/cmd/','/internal/','/std/','/go.*','/.gitignore','/LICENSE*']),
  'lz4':('https://github.com/lz4/lz4','9ee3b8ac10430d2899160d578dc5c247abb5e5bd',['/contrib/verified/spec/Lz4/Basic.lean','/contrib/verified/spec/Lz4/Block.lean','/LICENSE*'])}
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

# The models of lz4block, of the package with the errors that it returns, of xxh32, and of lz4stream.
MODELS=['internal/lz4block/lz4block_gen.lean','internal/lz4errors/lz4errors_gen.lean','internal/xxh32/xxh32_gen.lean','internal/lz4stream/lz4stream_gen.lean']
with tempfile.TemporaryDirectory() as T:
    subprocess.run(['go','build','-o',T+'/go2lean','./cmd/go2lean'],cwd='.lake/go2lean',check=True)
    models={}
    for arch in('amd64','arm64'):
        # A copy, because go2lean writes its other files into the module.
        shutil.copytree('../internal',f'{T}/{arch}/internal',ignore=lambda d,fs:[f for f in fs if f in('testdata','_gen') or f.endswith('_test.go')])
        shutil.copy('../go.mod',f'{T}/{arch}/go.mod'); open(f'{T}/{arch}/lakefile.toml','w').write('[[lean_lib]]\nroots = [\n]\n')
        r=subprocess.run([T+'/go2lean','gen','./internal/lz4block','./internal/xxh32','./internal/lz4stream'],cwd=f'{T}/{arch}',env=dict(os.environ,GOOS='linux',GOARCH=arch,CGO_ENABLED='0',GOFLAGS='-tags=lean'),capture_output=True,text=True)
        if r.returncode: die('go2lean:',(r.stdout+r.stderr)[-4000:])
        # xxh32 declares its assembly in one file for each, which comments name.
        models[arch]=[open(f'{T}/{arch}/{m}').read().replace(f'(xxh32zero_{arch}.go:','(xxh32zero_ARCH.go:') for m in MODELS]
    if models['amd64']!=models['arm64']: die('the Go code has another model on arm64 than on amd64')
for m,s in zip(MODELS,models['amd64']): os.makedirs('.lake/model/'+os.path.dirname(m),exist_ok=True); open('.lake/model/'+m,'w').write(s)
print('model: up to date with the Go code')
# go2lean read the files that Linux builds with the tag lean. Without it, every system must build the same, but for the two *_lean.go, and
# load_unsafe.go in place of load_other.go, which only the Go code that stands in for the assembly may use, below.
PKGS=['./'+os.path.dirname(m) for m in MODELS]
def files(goos,arch,cgo,*tags,pkgs=PKGS): return subprocess.run(['go','list',*tags,'-f','{{.ImportPath}}: {{.GoFiles}} {{.CgoFiles}} {{.SFiles}}',*pkgs],
    cwd='..',env=dict(os.environ,GOOS=goos,GOARCH=arch,CGO_ENABLED=cgo,GOFLAGS=''),check=True,capture_output=True,text=True).stdout
DIST=subprocess.run(['go','tool','dist','list'],check=True,capture_output=True,text=True).stdout
systems=re.findall(r'^(\w+)/(amd64|arm64)$',DIST,re.M)
for goos,arch in systems:
    model,built=re.sub(r' (contract|proof)_lean\.go|\b(contract|proof)_lean\.go ','',files('linux',arch,'0','-tags=lean')).replace(' load_other.go',' load_unsafe.go'),files(goos,arch,'1')
    if model!=built: die(f'the model is not of the files that {goos}/{arch} builds. It is of\n{model}and not of\n{built}')
# Where xxh32 has no assembly, it is the model's Go code, and a file that only calls it.
CALLS='''package xxh32

func ChecksumZero(input []byte) uint32 { return checksumZeroGo(input) }

func update(v *[4]uint32, buf *[16]byte, input []byte) {
	updateGo(v, buf, input)
}
'''
if re.sub(r'^//(?:go:build)? .*\n+','',open('../internal/xxh32/xxh32zero_other.go').read(),flags=re.M)!=CALLS: die('internal/xxh32/xxh32zero_other.go does more than call the functions that are proved')
# Where lz4block has no assembly for the decoder, a file only calls decodeBlockGo, which promises, word for word, what decodeBlock does.
CALL='package lz4block\n\nfunc decodeBlock(dst, src, dict []byte) int { return decodeBlockGo(dst, src, dict) }\n'
if re.sub(r'^//go:build .*\n+','',open('../internal/lz4block/decode_other.go').read())!=CALL: die('internal/lz4block/decode_other.go does more than call the function that is proved')
def contract(f,name): return [l for l in re.findall(r'^//lean:.*',re.search(r'((?:^//.*\n)*)^func '+re.escape(name)+r'\(',open('../internal/lz4block/'+f).read(),re.M)[1],re.M) if l!='//lean:trusted']
if [l.replace('dict, ret)','dict, result)') for l in contract('decode_go.go','decodeBlockGo')]!=contract('decode_asm.go','decodeBlock'): die('decodeBlockGo and decodeBlock have different contracts')
without=[(goos,arch,t) for goos,arch in re.findall(r'^(\w+)/(\w+)$',DIST,re.M) for t in ['noasm','purego']+['']*(arch not in('amd64','arm64','arm'))]
with concurrent.futures.ThreadPoolExecutor(8) as ex:
    for b,built in zip(without,ex.map(lambda b:files(*b[:2],'0','-tags='+b[2],pkgs=['./internal/lz4block','./internal/xxh32']),without)):
        block,xxh=built.splitlines(); fs=set(re.findall(r'\bdecode_\w+\.\w+',block))
        if not xxh.endswith(': [xxh32zero.go xxh32zero_other.go] [] []'): die('the proofs of xxh32 are not about the files that this system and tag build:',*b,xxh)
        if fs!={'decode_go.go','decode_other.go'}: die('the proof of decodeBlockGo is not about the files that this system and tag build:',*b,block)
# What is proved must not use srcReader, whose methods the build above has in another form than the model, but for these two.
defs=re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure) (\S+)(.*?)(?=^/--|\Z)',models['amd64'][0],re.M|re.S); reach={'srcReader'}
while more:={n for n,b in defs if n not in reach and reach&set(re.findall(r'[\w.]+',b))}: reach|=more
proved=set(re.findall(r'^proved ([\w.]+)\.correct\b',open('check/Statements.lean').read(),re.M))
if reach&proved!={'compressBlockCoreGo','hcTables.nextOther'}: die('these are proved, and use srcReader, which is not checked to be what the model has:',*sorted(reach&proved))
# Where lz4block has no assembly for Fast, a file only calls compressBlockCoreGo, which promises, word for word, what compressBlockCore does.
CALL='''package lz4block

func compressBlockCore(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32) (di, anchor int) {
	return compressBlockCoreGo(dst, src, table, inUse)
}
'''
if re.sub(r'^//go:build .*\n+','',open('../internal/lz4block/encode_other.go').read())!=CALL: die('internal/lz4block/encode_other.go does more than call the function that is proved')
if [l.replace('result0','di').replace('result1','anchor') for l in contract('block.go','compressBlockCoreGo')]!=contract('encode_asm.go','compressBlockCore'): die('compressBlockCoreGo and compressBlockCore have different contracts')
# Where it has none for HC, a file only has next, which calls nextGo. go2lean reads the other next, so proof_lean.go has this one as nextOther.
NEXT='func (t *hcTables[T]) next'; text={f:open(f'../internal/lz4block/{f}').read() for f in ['hc_other.go','proof_lean.go']}
def body(f,name): return re.search('^'+re.escape(name)+r'(\(.*?^}\n)',text[f],re.M|re.S)[1]
if re.sub(r'^//.*\n+','',text['hc_other.go'],flags=re.M)!='package lz4block\n\n'+NEXT+body('proof_lean.go',NEXT+'Other'): die('internal/lz4block/hc_other.go is not nextOther in proof_lean.go, which is proved')
if contract('proof_lean.go',NEXT[5:]+'Other')!=contract('hc_asm.go',NEXT[5:]): die('nextOther and next have different contracts')
without=[(goos,arch,t) for goos,arch in re.findall(r'^(\w+)/(\w+)$',DIST,re.M) for t in ['nounsafe','purego']+['']*(arch not in('amd64','arm64'))]
with concurrent.futures.ThreadPoolExecutor(8) as ex:
    for b,built in zip(without,ex.map(lambda b:files(*b[:2],'0','-tags='+b[2],pkgs=['./internal/lz4block']),without)):
        fs=set(re.findall(r'\w+\.\w+',built.split(': ',1)[1]))
        if not {'block.go','encode_other.go','hc_other.go','load_other.go'}<=fs or fs&{'encode_asm.go','hc_asm.go','load_unsafe.go'}: die('the proofs of compressBlockCoreGo and nextOther are not about the files that this system and tag build:',*b,built)
# `Configured`, in Lz4/TCB/Writer.lean, says by hand that a Writer's descriptor changes only by the methods that are proved, in any order and
# with any arguments. So no other line may use a descriptor, but for these, which do not change one of a Writer, or only its checksum.
SAFE=r'\.Descriptor\.(?:(?:SetBlockSize|SetSize|SetDictID|initW|Write|Flags\.(?:BlockChecksumSet|ContentChecksumSet|BlockChecksum|ContentChecksum|Size|DictID|BlockIndependence|BlockSizeIndex))\()'
LINES={'reader.go':['if n := r.frame.Descriptor.ContentSize; r.frame() && n <= math.MaxInt {','if fd := &r.frame.Descriptor; fd.Flags.DictID() {',
    'return fmt.Errorf("%w: dictionary ID %#x without a dictionary", lz4errors.ErrInvalidFrameDescriptor, fd.DictID)','if r.dictID != 0 && fd.DictID != r.dictID {',
    'return fmt.Errorf("%w: dictionary ID %#x; expected %#x", lz4errors.ErrInvalidFrameDescriptor, fd.DictID, r.dictID)'],
  'internal/lz4stream/frame.go':['parser','f.Descriptor.Checksum = 0','if f() && f.size != f.Descriptor.ContentSize {',
    'return fmt.Errorf("%w: wrote %d; expected %d", lz4errors.ErrInvalidContentSize, f.size, f.Descriptor.ContentSize)','f.parser, f.checksum = r.frame.parser, r.frame.checksum',
    'type FrameDescriptor struct {','func (fd *FrameDescriptor) Write(f *Frame, dst io.Writer) error {','if fd.Checksum > 0 {','_, err := WriteAll(dst, f.buf[:fd.header(f.buf[:], f.isLegacy())])',
    'func (x *DescriptorFlags) DictIDSet(v bool) {']}
for f in sorted(x for d in('','internal/lz4stream/') for x in (d+n for n in os.listdir('../'+d)) if x.endswith('.go') and not x.endswith(('_test.go','_lean.go','/format.go','/frame_gen.go','/gen.go'))):
    # Without the methods that the proofs are about, and comments. format.go has the parser and header, and frame_gen.go the setters.
    text=re.sub(r'^func \(fd \*FrameDescriptor\) (?:initW|SetBlockSize|SetSize|SetDictID)\(.*?^}\n','',open('../'+f).read(),flags=re.M|re.S)
    used=[l for l in (re.sub(SAFE,'(',re.sub(r'\s*//.*','',l)).strip() for l in text.split('\n')) if re.search(r'\b(?:Descriptor|FrameDescriptor|parser|fd|VersionSet|BlockIndependenceSet|BlockSizeIndexSet|SizeSet|DictIDSet)\b',l)]
    if used!=LINES.get(f,[]): die(f'{f} uses a frame descriptor in a way that Configured in Lz4/TCB/Writer.lean may not have. See LINES in check/check.py:',*sorted(set(used)^set(LINES.get(f,[])) or used))
# Other tags choose files too, and no build above sets them: a level of a CPU, as amd64.v3, a version of Go, or race. So a file may use only
# these. The README says which of them the proofs do not cover.
TAGS={'amd64','arm64','arm','gc','noasm','nounsafe','purego','lz4contract','lean','ignore'}
# These lines would take back that a function does not panic, or that it returns. All that the README promises that of are exported.
WEAK=r'^//lean:(?:may_panic|on_panic|may_block)\b.*'
for d in map(os.path.dirname,MODELS):
    for f in sorted(os.listdir('../'+d)):
        if not f.endswith(('.go','.s')) or f.endswith('_test.go'): continue
        text=open(f'../{d}/{f}').read()
        if x:={t for l in re.findall(r'^\s*//\s*(?:go:|\+)build\b(.*)',text,re.M) for t in re.findall(r'[\w.]+',l)}-TAGS: die(f'{d}/{f}','has a build tag that is not in TAGS in check/check.py:',*sorted(x))
        for doc,name in re.findall(r'((?:^//.*\n)+)^func (?:\([^)]*\) )?([A-Z]\w*)',text,re.M):
            if x:=re.findall(WEAK,doc,re.M): die(f'{d}/{f}:',name,'has',*x)
print(f'Go files: the model and the listings are of those that all {len(systems)} amd64 and arm64 systems build')

# Each function, its package, and the size of its frame, with what arm64 saves there.
FUNCS=[('amd64','lz4block','decodeBlock',0x68),('arm64','lz4block','decodeBlock',128)]+[(a,'lz4block',f,n) for f in('compressBlockChunk','hcNext16','hcNext32') for a,n in(('amd64',0x40),('arm64',80))]+[(a,'xxh32',f,0) for f in('ChecksumZero','update') for a in('amd64','arm64')]
PROVED={f'internal/lz4block/{f}_{a}.s':fns for a in('amd64','arm64') for f,fns in dict(decode=['decodeBlock'],encode=['compressBlockChunk'],hc=['hcNext16','hcNext32']).items()}
PROVED|={f'internal/xxh32/xxh32zero_{a}.s':['ChecksumZero','update'] for a in('amd64','arm64')}
# Assembly that has no proof here: questions about the CPU, and what is for 32-bit arm.
OTHERS={'internal/lz4block/cpu_amd64.s':['cpuHasAVX2','cpuHasPrefetchW'],'internal/lz4block/decode_arm.s':['decodeBlock'],
  'internal/xxh32/xxh32zero_arm.s':['ChecksumZero','update']}
# Reads the files, and not what Go builds from them, which depends on the system and on build tags.
found={}
for p,ds,fs in os.walk('..'):
    ds[:]=[d for d in ds if not d.startswith('.') and os.path.join(p,d)!='../proofs']
    for f in fs:
        if not f.endswith(('.s','.S','.h','.syso')): continue
        n=os.path.relpath(os.path.join(p,f),'..'); text=re.sub(r'//.*','',open(os.path.join(p,f),errors='replace').read())
        found[n]=re.findall(r'\bTEXT\b\s*·?([^\s,(]*)',text)
        # A condition could make a proved function another one on another system. A macro that no condition is about cannot.
        if n in PROVED and (x:={l for l in map(str.strip,text.split('\n')) if re.match(r'#(?!define\b)',l)}-{'#include "textflag.h"','#include "funcdata.h"'}): die(n,'has preprocessor lines that the proofs do not cover:',*sorted(x))
listed=PROVED|OTHERS
for n in sorted(found.keys()|listed.keys()):
    have,want=set(found.get(n,[])),set(listed.get(n,[]))
    if n not in listed or have-want: die('assembly with no proof:',n,*sorted(have-want),'- prove it, or list it in OTHERS in check/check.py')
    if n not in found or want-have: die('check/check.py lists assembly that is not there:',n,*sorted(want-have))
    if len(found[n])!=len(have): die(n,'has a function twice:',*found[n])
print('functions: all assembly is proved, but for',*(f'{n} ({", ".join(fns)})' for n,fns in OTHERS.items()))

for p,_,fs in os.walk('Lz4'):
    for f in fs:
        if f.endswith('.lean') and re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|skipKernelTC)\b',open(os.path.join(p,f)).read()): die('not allowed in a proof:',os.path.join(p,f))
r=subprocess.run(['lake','build','Lz4','VerifiedGarbage.TCB.X86_64.Encode','VerifiedGarbage.TCB.AArch64.Encode'],capture_output=True,text=True); out=r.stdout+r.stderr
if r.returncode:
    # A signal, as when memory runs out, leaves no error to print.
    print('\n'.join(re.findall(r'^error: .*(?:\n(?!\S+ \[|\w+: ).*){0,20}',out,re.M))[:8000] or out[-2000:])
    die(f'lake build, exit status {r.returncode}. If the assembly, or the Go code around it, has changed, the proofs about what changed need repair')
# `stop` leaves the rest of a proof out, and needs none of those words.
if x:=re.findall(r'^warning: (.*declaration uses .*)',out,re.M): die('not proved:',*x)
r=subprocess.run(['lake','env','lean','check/Statements.lean'],capture_output=True,text=True)
if r.returncode: die('Statements.lean:',(r.stdout+r.stderr)[-4000:])
print(r.stdout,end='')
mods=sorted(os.path.join(p,f)[:-5].replace(os.sep,'.') for p,_,fs in os.walk('Lz4') for f in fs if f.endswith('.lean'))+[m[:-5].replace('/','.') for m in MODELS]+['Lz4.Basic','Lz4.Block']
# One process for each, as one for all of them needs over 6 GB of memory.
with concurrent.futures.ThreadPoolExecutor(min(4,len(os.sched_getaffinity(0)))) as ex:
    for m,r in zip(mods,ex.map(lambda m:subprocess.run(['lake','env','leanchecker',m],capture_output=True,text=True),mods)):
        if r.returncode: ex.shutdown(cancel_futures=True); die('leanchecker:',m,(r.stdout+r.stderr)[-4000:])
print(f'proofs: Lean accepts all, and leanchecker all {len(mods)} modules')

r=subprocess.run(['lake','env','lean','check/Dump.lean'],capture_output=True,text=True)
if r.returncode: die('Dump.lean',r.stdout[-2000:]+r.stderr[-2000:])
listings={n:match.listing(b) for n,_,b in(p.partition('\n') for p in re.split(r'^== ',r.stdout,flags=re.M)[1:])}
with tempfile.TemporaryDirectory() as T:
    for arch,A in dict(amd64=match.Amd64,arm64=match.Arm64).items():
        symbols={}
        for pkg in('lz4block','xxh32'):
            bin=f'{T}/{pkg}_{arch}.test'; subprocess.run(['go','test','-c','-o',bin,'./internal/'+pkg],cwd='..',env=dict(os.environ,GOARCH=arch,GOOS='linux',CGO_ENABLED='0'),check=True)
            symbols[pkg]=match.linked(bin)
        for a,pkg,fn,frame in FUNCS:
            if a!=arch: continue
            try: l,n=match.match(A,listings[f'{arch} {fn}'],symbols[pkg],pkg,fn,frame)
            except match.Mismatch as e: die(arch,fn,'is not the proved listing:',*e.args)
            print(f'machine code: {arch} {fn}, {l} labels and {n} instructions, with padding, agree')
print('ok')
