from pathlib import Path
import subprocess,hashlib,json,concurrent.futures
root=Path.cwd();up=root/"upstream";pins=json.loads((root/"audit/pins.json").read_text())
def fetch(url,path,digest):
    subprocess.run(['curl','-fLsS','--retry','3','--max-time','600','-o',str(path),url],check=True)
    with path.open('rb') as f: actual=hashlib.file_digest(f,'sha256').hexdigest()
    if actual!=digest:raise ValueError(f'Unexpected SHA-256 for {path}: {actual}')
    print('SHA256 OK',actual,url,flush=True)
def oeis(seq):
    f=root/'audit/oeis'/(seq+'.seq'); f.parent.mkdir(parents=True,exist_ok=True)
    url='https://raw.githubusercontent.com/oeis/oeisdata/'+pins['oeis_commit']+'/seq/A397/'+f.name
    fetch(url,f,pins[f.name])
    g=up/(seq+'.btxt')
    fetch('https://oeis.org/'+seq+'/b'+seq[1:]+'.txt',g,pins[g.name])
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:list(pool.map(oeis,pins['sequences']))
