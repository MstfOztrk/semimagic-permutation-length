"""Constructive all-moduli upper bound via equitable bipartite edge coloring.
Requires numpy and scipy. Certificates are explicitly reconstructed and checked.
"""
import numpy as np
from scipy.optimize import linear_sum_assignment
from collections import defaultdict
import argparse


def transport(row, col):
    row=np.array(row,dtype=np.int64).copy(); col=np.array(col,dtype=np.int64).copy()
    assert min(row, default=0)>=0 and min(col, default=0)>=0 and row.sum()==col.sum()
    out=np.zeros((len(row),len(col)),dtype=np.int64)
    i=j=0
    while i<len(row) and j<len(col):
        a=min(row[i],col[j]); out[i,j]=a; row[i]-=a;col[j]-=a
        if row[i]==0:i+=1
        if col[j]==0:j+=1
    assert not row.any() and not col.any()
    return out


def split_regular(W):
    W=W.copy();n=len(W); degree=int(W.sum(1)[0]);assert np.all(W.sum(0)==degree) and np.all(W.sum(1)==degree)
    for _ in range(degree):
        i,j=linear_sum_assignment(W==0)
        assert np.all(W[i,j]>0)
        W[i,j]-=1;yield j.copy()
    assert not W.any()


def equitable_color(mask,m):
    """Every vertex's count of each color is floor/ceil(original degree/m)."""
    n=len(mask); edges=np.argwhere(mask); colors=np.full(mask.shape,-1,dtype=int)
    if len(edges)==0:return colors
    # Clone each vertex, partition incident edges into groups of size <= m.
    row_clone={}; col_clone={};nr=nc=0
    for i in range(n):
        js=np.flatnonzero(mask[i,:]);
        for k,j in enumerate(js):row_clone[i,int(j)]=nr+k//m
        nr+=(len(js)+m-1)//m
    for j in range(n):
        ii=np.flatnonzero(mask[:,j]);
        for k,i in enumerate(ii):col_clone[int(i),j]=nc+k//m
        nc+=(len(ii)+m-1)//m
    N=max(nr,nc);W=np.zeros((N,N),dtype=np.int64); real=defaultdict(list)
    for i,j in edges:
        x,y=row_clone[int(i),int(j)],col_clone[int(i),int(j)];W[x,y]+=1;real[x,y].append((i,j))
    W+=transport(m-W.sum(1),m-W.sum(0))
    for a,p in enumerate(split_regular(W)):
        for x,y in enumerate(p):
            if real[x,int(y)]:
                i,j=real[x,int(y)].pop();colors[i,j]=a
    assert np.all(colors[mask]>=0)
    for a in range(m):
        for axis in (0,1):
            count=(colors==a).sum(axis);degree=mask.sum(axis)
            assert np.all(count>=degree//m) and np.all(count<=(degree+m-1)//m)
    return colors


def constructive(A,m):
    A=np.asarray(A,dtype=np.int64)%m;n=len(A);assert n>0 and A.shape==(n,n) and m>=2
    d=A.sum(1)[0]%m;assert np.all(A.sum(1)%m==d) and np.all(A.sum(0)%m==d)
    C=np.zeros((m,n,n),dtype=np.int64)
    for s in np.unique(A):
        mask=A==s; colors=equitable_color(mask,m)
        i,j=np.where(mask);a=colors[i,j];b=(s-a)%m
        C[a,i,j]+=1;C[b,i,j]+=1
    assert np.array_equal(np.einsum('a,aij->ij',np.arange(m),C)%m,A)
    out=[];error=np.zeros_like(A); max_discrepancy=0.
    for a in range(1,m):
        W=C[a];row=W.sum(1);col=W.sum(0)
        max_discrepancy=max(max_discrepancy,float(np.max(np.abs(row-2*n/m))),float(np.max(np.abs(col-2*n/m))))
        assert np.all(np.abs(row*m-2*n)<=2*m*m) and np.all(np.abs(col*m-2*n)<=2*m*m)
        p=int(max(row.max(),col.max())); Z=transport(p-row,p-col)
        assert max(Z.sum(0).max(),Z.sum(1).max())<=4*m
        error+=a*Z
        out.extend((a,x) for x in split_regular(W+Z))
    R=error%m; row=R.sum(1);col=R.sum(0);K=int(max(row.max(),col.max()));assert np.all((K-row)%m==0) and np.all((K-col)%m==0)
    assert K<=4*m*(m-1)**2
    lift=R+m*transport((K-row)//m,(K-col)//m)
    out.extend((m-1,x) for x in split_regular(lift))
    reconstructed=np.zeros_like(A)
    for a,p in out:reconstructed[np.arange(n),p]+=a
    assert np.array_equal(reconstructed%m,A)
    assert m*len(out)<=2*(m-1)*n+m*(2*m*(m-1)+4*m*(m-1)**2)
    return out,max_discrepancy


def random_semimagic(n,m,rng,d):
    A=np.zeros((n,n),dtype=np.int64);A[:-1,:-1]=rng.integers(m,size=(n-1,n-1))
    A[:-1,-1]=(d-A[:-1,:-1].sum(1))%m;A[-1,:-1]=(d-A[:-1,:-1].sum(0))%m;A[-1,-1]=(d-A[-1,:-1].sum())%m
    return A


def lower_witness(n,m):
    assert n>=m>=2
    A=np.zeros((n,n),dtype=np.int64)
    for a in range(1,m):A[a-1,:-1]=a
    A[:-1,-1]=-A[:-1,:-1].sum(1)%m;A[-1,:-1]=-A[:-1,:-1].sum(0)%m;A[-1,-1]=-A[-1,:-1].sum()%m
    assert np.all(A.sum(1)%m==0) and np.all(A.sum(0)%m==0)
    return A

if __name__=='__main__':
    rng=np.random.default_rng(20261206);count=0;max_disc=0
    for m in [2,3,4,5,7,11]:
        costs=[]
        for n in [1,2,4,7,11,20]:
            for _ in range(3):
                A=random_semimagic(n,m,rng,int(rng.integers(m)));out,disc=constructive(A,m);costs.append(len(out));count+=1;max_disc=max(max_disc,disc)
            if n>=m: lower_witness(n,m)
        print(f'm={m} certificates={len(costs)} maximum_constructed_length={max(costs)}')
    print(f'PASS certificates={count}; max observed discrepancy={max_disc:.6f}')
