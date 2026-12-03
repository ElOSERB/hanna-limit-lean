"""Independent exact integer recurrence; finite Taylor substitution uses rational arithmetic."""
from fractions import Fraction as F
from decimal import Decimal,localcontext
from math import factorial
from pathlib import Path
import re
root=Path.cwd()
seqs={1:('A397242',1000),2:('A397346',1000),3:('A397348',800),4:('A397245',900),5:('A397345',800)}
table=[0,1]
for n in range(2,65): table.append(n*sum(j*table[j]*table[n-j] for j in range(1,n)))
assert all(p<=factorial(n)**2 for n,p in enumerate(table))
src=(root/'input/hanna-limit-lean/HannaPrefix.lean').read_text()
literal=re.search(r'private def ptab[^\n]*?#\[([^\]]*)\]',src)[1]
assert list(map(int,literal.split(',')))==table
print('P[0..64] exact literal equality and factorial bounds: PASS; P64/(64!)^2 =',float(F(table[64],factorial(64)**2)),flush=True)

def check_exp(q,a,N=16):
 h=[F(0),F(1)]+[F(q*k*k-1,q*k*k)*a[k] for k in range(2,N+1)]
 power=[F(1)]+[F(0)]*N; exp=power[:]
 for k in range(1,N+1):
  power=[sum(power[j]*h[i-j] for j in range(i+1)) for i in range(N+1)]
  for i in range(N+1): exp[i]+=power[i]/factorial(k)
 assert exp==a[:N+1]

for q,(seq,N) in seqs.items():
 lines=(root/'audit/oeis'/(seq+'.seq')).read_text().splitlines()
 items=''.join(s.split(' ',2)[2] for s in lines if s.startswith(('%S ','%T ','%U ')))
 oeis=list(map(int,items.split(',')))
 # d_n = a_n/n, n>=1; substitution into the original recurrence removes all divisions.
 d=[0,1]; a=[1,1]
 for n in range(2,N+1):
  d.append(q*a[n-1]+sum((q*j*j-1)*d[j]*a[n-j] for j in range(2,n)))
  a.append(n*d[n])
 assert a[:len(oeis)]==oeis
 check_exp(q,a)
 with localcontext() as ctx:
  ctx.prec=55
  ratio=Decimal(a[N])/Decimal(q**N*factorial(N)**2)
  comment=next(s for s in lines if 'appears to be finite and nonzero' in s)
  digits=re.search(r'= (0\.\d+)\.\.\.',comment)[1]
  assert abs(ratio-Decimal(digits))<Decimal(10)**-len(digits.split('.')[1])
 print(seq,'q=',q,'published initial terms=',len(oeis),'direct Taylor through 16: PASS','N=',N,'ratio=',ratio,'OEIS prefix=',digits,flush=True)
 bp=root/'upstream'/(seq+'.btxt')
 assert bp.is_file(), bp
 if bp.exists():
  pairs=[s.split() for s in bp.read_text().splitlines() if re.match(r'^\d+\s+[-+]?\d+\s*$',s)]
  assert len(pairs)=={1:501,2:521,3:401,4:401,5:401}[q]
  if pairs:
   assert all(int(k)==i and a[i]==int(x) for i,(k,x) in enumerate(pairs))
   print(seq,'b-file contiguous verified rows=',len(pairs),'last n=',pairs[-1][0],flush=True)
print('PASS exact finite independent checks',flush=True)
