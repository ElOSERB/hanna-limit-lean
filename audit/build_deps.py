"""Build the transitive source imports needed by the audit, in an isolated olean directory."""
import concurrent.futures as futures
from graphlib import TopologicalSorter
from pathlib import Path
import json,os,re,subprocess,sys,time,shlex
root=Path.cwd(); math=root/'upstream/mathlib4-4.19.0'; src=root/'input/hanna-limit-lean'
out=root/'upstream/fresh'; out.mkdir(parents=True,exist_ok=True)
lean=root/'upstream/lean-4.19.0-linux/bin/lean'
paths=[math,*sorted((math/'.lake/packages').iterdir())]
env=os.environ.copy(); env['LEAN_PATH']=str(out)
graph={}; sources={}
def imports(p):
    # Only the initial Lean import header, skipping nested comments.
    txt=p.read_text(); pos=0; result=[]
    while pos<len(txt):
        m=re.match(r'\s+|--[^\n]*',txt[pos:])
        if m:pos+=len(m[0]);continue
        if txt.startswith('/-',pos):
            end=pos+2; depth=1
            while depth:
                token=re.search(r'/-|-/',txt[end:]); end+=token.end()
                depth+=1 if token[0]=='/-' else -1
            pos=end;continue
        m=re.match(r'(?:public\s+)?(?:meta\s+)?import[ \t]+([\w.\'«»]+)|prelude\b',txt[pos:])
        if not m:break
        if m[1]:result.append(m[1])
        pos+=len(m[0])
    return result
def visit(name):
    if name.split('.')[0] in {'Init','Std','Lean','Lake'}:return False
    if name in graph:return True
    rel=Path(*name.split('.')).with_suffix('.lean')
    base=next((p for p in paths if (p/rel).is_file()),None)
    if not base:raise ValueError(name)
    sources[name]=(base,rel);graph[name]=set()
    graph[name]={i for i in imports(base/rel) if visit(i)}
    return True
for p in src.glob('*.lean'):
    for n in imports(p):
        if not n.startswith('Hanna'):visit(n)
for n in ['Mathlib.RingTheory.PowerSeries.Derivative','Mathlib.RingTheory.PowerSeries.WellKnown']:visit(n)
print('CLOSURE',len(graph),'modules; paths',out,flush=True)
sorter=TopologicalSorter(graph);sorter.prepare()
def build(n):
    base,rel=sources[n]; target=out/rel.with_suffix('.olean')
    if target.exists():return
    target.parent.mkdir(parents=True,exist_ok=True)
    cmd=[str(lean),'-j1','-R','.', '-o',str(target),str(rel)]
    if base==math:cmd.insert(2,'-DautoImplicit=false')
    print('RUN',n,shlex.join(cmd),'cwd',base,flush=True)
    t=time.monotonic();res=subprocess.run(cmd,cwd=base,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print('END',n,'exit',res.returncode,'seconds',round(time.monotonic()-t,2),res.stdout,flush=True)
    if res.returncode:target.unlink(missing_ok=True);raise RuntimeError(n)
with futures.ThreadPoolExecutor(max_workers=7) as pool:
    running={}
    while sorter.is_active():
        for n in sorted(sorter.get_ready()):running[pool.submit(build,n)]=n
        done,_=futures.wait(running,return_when=futures.FIRST_COMPLETED)
        for f in done: f.result();sorter.done(running.pop(f))
print('SUCCESS',len(graph),'modules',flush=True)
