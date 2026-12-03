"""Restore the pinned inputs for a no-Mathlib-cache Linux x86_64 reproduction."""
from pathlib import Path
import subprocess,hashlib,json,concurrent.futures,zipfile,sys
root=Path.cwd()
up=root/'upstream'
if up.exists():sys.exit('Use a fresh extracted copy of the audit package (upstream already exists).')
up.mkdir()
pins=json.loads((root/'audit/pins.json').read_text())
def fetch(url,path,digest):
    subprocess.run(['curl','-fLsS','--retry','3','--max-time','600','-o',str(path),url],check=True)
    with path.open('rb') as f: actual=hashlib.file_digest(f,'sha256').hexdigest()
    if actual!=digest:raise ValueError(f'Unexpected SHA-256 for {path}: {actual}')
    print('SHA256 OK',actual,url,flush=True)
arc=root/'input/Hanna-limit-Lean.zip'
assert hashlib.sha256(arc.read_bytes()).hexdigest()==pins['input']
with zipfile.ZipFile(arc) as z:z.extractall(root/'input')
leanArc=up/'lean.tar.zst';mathArc=up/'mathlib.tar.gz';widgetArc=up/'widget.tar.gz'
for url,file in [('https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst',leanArc),
                 ('https://codeload.github.com/leanprover-community/mathlib4/tar.gz/refs/tags/v4.19.0',mathArc),
                 ('https://github.com/leanprover-community/ProofWidgets4/releases/download/v0.0.57/ProofWidgets4.tar.gz',widgetArc)]:
    fetch(url,file,pins[file.name])
for f in [leanArc,mathArc]:subprocess.run(['tar','xf',f,'-C',up],check=True)
math=up/'mathlib4-4.19.0';pkgDir=math/'.lake/packages'; pkgDir.mkdir(parents=True,exist_ok=True)
def package(p):
    url=p['url'].removesuffix('.git').replace('https://github.com/','https://codeload.github.com/')+'/tar.gz/'+p['rev']
    arc=up/(p['name']+'.tar.gz'); dest=pkgDir/p['name'];dest.mkdir()
    fetch(url,arc,pins[arc.name])
    subprocess.run(['tar','xf',arc,'--strip-components=1','-C',dest],check=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
    list(pool.map(package,json.loads((math/'lake-manifest.json').read_text())['packages']))
js=pkgDir/'proofwidgets/.lake/build';js.mkdir(parents=True,exist_ok=True)
subprocess.run(['tar','xzf',widgetArc,'-C',js,'--wildcards','*js/*.js'],check=True)
print('No dependency .olean in the Mathlib source checkout:',not any(math.rglob('*.olean')),flush=True)
assert not any(math.rglob('*.olean'))
