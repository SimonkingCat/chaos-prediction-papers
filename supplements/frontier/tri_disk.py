"""Exhaustive disk obstruction for one short message; see OneShort.md.
B is a cyclic tuple of (type, remaining incident triangle count).
n1 counts interior vertices of degree six, a and b count types 000 and 001.
"""
from itertools import product
from functools import lru_cache
from collections import Counter
def canon(B):
 return min(D[i:]+D[:i] for D in [B,B[::-1]] for i in range(len(B)))
def needed(B):
 # Required interior vertices of degree five, from Euler.
 return 6-3*len(B)+sum(f for t,f in B)
def num3(B,n1,n0,a,b):
 return sum(f*t for t,f in B)+6*n1-2*(2*(n0+n1)+len(B)-2)+2*a+b
def check(B,n1,a,b):
 h=len(B); n0=needed(B)
 if min(n0,n1,a,b)<0 or h<3:return False
 if min(f for t,f in B)<1 or max(f for t,f in B)>n1+n0+h-2:return False
 d=num3(B,n1,n0,a,b)
 if min(d,2*(n0+n1)+h-2-a-b-d)<0:return False
 if (sum(1 for i in range(h) if B[i][0]==B[i-1][0]==0)+3*a+b)%2:return False
 return True
def go(B,n1,a,b):
 if not check(B,n1,a,b):return 0
 return solve(canon(B),n1,a,b)
@lru_cache(None)
def solve(B,n1,a,b):
 n0=needed(B)
 h=len(B)
 i=min(range(h),key=lambda i:(B[i][1],B[(i+1)%h][1]))
 B=B[i:]+B[:i]
 if h==3 and n1+n0==0:
  return int(all(f==1 for t,f in B))
 ta,fa=B[0];tb,fb=B[1]
 if fa==1:
  if h<=3:return 0
  tc,fc=B[-1]
  k=ta+tb+tc
  return go(((tb,fb-1),)+B[2:-1]+((tc,fc-1),),n1,a-(k==0),b-(k==1))
 total=0
 for t,nn in enumerate([n0,n1]):
  if nn==0:continue
  k=ta+tb+t
  total+=go(((ta,fa-1),(t,4+t),(tb,fb-1))+B[2:],n1-t,a-(k==0),b-(k==1))
 # Existing third vertex. Adjacent choices would require an ear.
 for j in range(3,h-1):
  t,f=B[j]
  if f<3:continue
  k=ta+tb+t
  ar=a-(k==0);br=b-(k==1)
  for fl in range(1,f-1):
   L=((tb,fb-1),)+B[2:j]+((t,fl),)
   R=((t,f-1-fl),)+B[j+1:]+((ta,fa-1),)
   if min(needed(L),needed(R))<0:continue
   for al in range(ar+1):
    for bl in range(br+1):
     for nl in range(n1+1):
      if not check(L,nl,al,bl) or not check(R,n1-nl,ar-al,br-bl):continue
      lv=go(L,nl,al,bl)
      if lv:total+=lv*go(R,n1-nl,ar-al,br-bl)
 return total
def check_disks():
 rings={canon(tuple((t,t+3) for t in r)) for r in product(range(2),repeat=7)}
 tried=0
 for B in sorted(rings):
  ct=Counter(t+B[i-1][0] for i,(t,f) in enumerate(B))
  n1=17-sum(t for t,f in B)
  n0=needed(B)
  assert n0+n1==23
  for a in range(52):
   for b in range(52-a):
    d=num3(B,n1,n0,a,b)
    if min(d,51-a-b-d)<0 or 2*a+b<ct[0]:continue
    slack=-4000*ct[0]-1000*ct[1]+6800*ct[2]+6000*a+1400*b+2400*d
    if slack>0 or not check(B,n1,a,b):continue
    tried+=1
    assert go(B,n1,a,b)==0
 print('PASS no triangulated disk; boundary words',len(rings),'admissible cases',tried,'cached states',solve.cache_info().currsize)
 assert go(((0,2),)*6,1,0,6)==1
if __name__=='__main__':check_disks()
