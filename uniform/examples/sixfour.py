from pathlib import Path
import numpy as np, scipy.optimize as opt
from scipy.sparse import lil_matrix
from itertools import combinations_with_replacement as comb
import json
def matrix(m,k):
 n=(4*k+2 if m==4 else 6*k+3)
 if m==4: return [[1]*n]*3+[[3]*n]+[[2]*(n-1)+[0]]*(n-4)
 return [[2]*n]*2+[[4]*n]+[[5]*(n-1)+[2]]+[[1]*(n-1)+[4]]*(n-4)
def search(m,k,limit,extra=1):
 A=matrix(m,k)
 n=len(A)
 d=A[0][0]*n%m
 assert all(sum(row)%m==d for row in A+list(zip(*A)))
 r=2*n-2*n//m+extra
 packets={a:[p for t in range(limit+1) for p in comb(range(1,m),t) if sum(p)%m==a] for a in range(m)}
 X=[(i,j,p) for i in range(n) for j in range(n) for p in packets[A[i][j]]]
 b=m-1
 M=lil_matrix((n*n+2*b*n+1,len(X)+b))
 for z,(i,j,p) in enumerate(X):
  M[i*n+j,z]=1
  for c in p:
   M[n*n+i*b+c-1,z]+=1;M[n*n+(n+j)*b+c-1,z]+=1
 for i in range(2*n):
  for c in range(b):M[n*n+i*b+c,len(X)+c]=-1
 M[-1,-b:]=1
 B=np.r_[np.ones(n*n),np.zeros(2*b*n),r]
 res=opt.milp(np.zeros(len(X)+b),integrality=1,bounds=opt.Bounds(0,np.r_[np.ones(len(X)),np.full(b,r)]),constraints=opt.LinearConstraint(M.tocsr(),B,B),options={'time_limit':10})
 print(m,n,r,limit,res.message,flush=True)
 if res.x is None:return False
 C=np.rint(res.x[-b:]).astype(int);print(C)
 data=np.zeros((m,n,n),dtype=int)
 for (i,j,p),v in zip(X,res.x):
  if v>0.5:
   for c in p:data[c,i,j]+=1
 terms=[]
 for c in range(1,m):
  for _ in range(C[c-1]):
   I,J=opt.linear_sum_assignment(data[c]==0)
   assert (data[c,I,J]>0).all()
   data[c,I,J]-=1
   terms.append([c,J.tolist()])
 assert not data.any()
 json.dump(terms,open(f'm{m}n{n}.json','w'))
 return True
if __name__=='__main__':
 for m,k in [(4,2),(6,1),(4,3),(6,2)]:
  for l in [2,3,4]:
   if search(m,k,l):break
