"""Independent source integrity check and lexical screening, including comments."""
import hashlib, pathlib, zipfile, re
from pathlib import Path
r=Path.cwd(); src=r/'input/hanna-limit-lean'; extra=r/'audit/extra'
def sha(b):return hashlib.sha256(b).hexdigest()
arc=r/'input/Hanna-limit-Lean.zip'
print('INPUT',sha(arc.read_bytes()),arc.name)
assert sha(arc.read_bytes())=='d96102b32b397f50ab923ab159ad57305a77835ca9dd3135268bbcd2c2d73532'
with zipfile.ZipFile(arc) as z:
 for name in z.namelist():
  data=z.read(name);print('ZIP',len(data),sha(data),name)
  assert data==(r/'input'/name).read_bytes()
 assert not any(n.endswith(('.olean','.ilean','.so','.a','.o')) for n in z.namelist())
ps=list(src.glob('*.lean'))+[extra/'HannaFormalExp.lean',extra/'HannaGenerating.lean']
rx=r'(?<![\w\x27])(?:sorry|sorryAx|admit|admitAx|native_decide|axiom|axioms|constant|opaque|unsafe|extern|implemented_by|run_tac|run_cmd|ofReduceBool|reduceBool|trustCompiler|mkSorry)(?![\w\x27])'
for p in sorted(ps):
 s=p.read_text(); original=p.parent==src
 print('SOURCE',('submitted' if original else 'added'),p.name,sha(p.read_bytes()),'explicit theorems:',len(re.findall(r'^(?:private )?(?:theorem|lemma) ',s,re.M)))
 for no,line in enumerate(s.splitlines(),1):
  if '#print axioms' in line:line=line.replace('#print axioms','')
  # Prose inside comments is retained and labelled for review.
  for m in re.finditer(rx,line): print('REVIEW-MATCH',p.name,no,repr(m[0]),line.strip())
 for no,line in enumerate(s.splitlines(),1):
  if 'set_option' in line or re.search(r'\bby decide\b',line):print('SETTING/DECIDE',p.name,no,line.strip())
print('INPUT comparison and archive inventory: PASS')
