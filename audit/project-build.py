"""Compile the 10 original modules plus the independent bridge and audit. Fail closed."""
from pathlib import Path
from datetime import datetime,timezone
import os,re,shlex,subprocess,hashlib,sys,tempfile,time
base=Path.cwd()
deps=base/'upstream/fresh'
lean=base/'upstream/lean-4.19.0-linux/bin/lean'
orig=base/'input/hanna-limit-lean'; extra=base/'audit/extra'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def utc():return datetime.now(timezone.utc).isoformat(timespec='seconds')
modules='HannaCertificate HannaRecurrence HannaPrefix HannaEndpoint HannaWeight HannaTail HannaConvergence HannaUnscale HannaSource HannaTheorem'.split()
addition=['HannaFormalExp','HannaGenerating','HannaAudit']
assert {p.stem for p in orig.glob('*.lean')}==set(modules)
assert {p.stem for p in extra.glob('*.lean')}==set(addition)
assert len(list(deps.rglob('*.olean')))==1661
out=Path(tempfile.mkdtemp(prefix='hanna-build-',dir=base/'upstream'))
env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+str(deps))
print('BEGIN',utc(),'new empty directory',out,'LEAN_PATH',env['LEAN_PATH'],flush=True)
for cmd in [[str(lean),'--version'],[str(lean),'--githash']]:
 print('RUN',shlex.join(cmd),flush=True);subprocess.run(cmd,check=True,env=env)
for i,n in enumerate(modules+addition):
 src=orig if i<len(modules) else extra
 f=src/(n+'.lean'); output=out/(n+'.olean')
 cmd=[str(lean),'-DwarningAsError=true','-R','.', '-o',str(output),f.name]
 print('BEGIN-MODULE',n,utc(),'sha256',digest(f),'cwd',src,flush=True)
 print('RUN',shlex.join(cmd),flush=True)
 t=time.monotonic();p=subprocess.run(cmd,cwd=src,env=env)
 print('END-MODULE',n,'exit',p.returncode,'seconds',round(time.monotonic()-t,3),utc(),flush=True)
 if p.returncode:sys.exit(p.returncode)
 print('OUTPUT sha256',digest(output),output.name,flush=True)
print('SUCCESS',len(modules),'original modules,',len(addition),'supplementary modules incl. audit;',utc(),flush=True)
