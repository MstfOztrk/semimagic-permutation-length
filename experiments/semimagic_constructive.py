"""Constructive certificate for the mod-3 semi-magic upper bound."""
import numpy as np
import networkx as nx
from scipy.optimize import linear_sum_assignment

def construct(A):
    A=np.asarray(A,dtype=int)%3; n=len(A)
    assert A.shape==(n,n)
    d=int(A.sum(1)[0]%3)
    assert np.all(A.sum(1)%3==d) and np.all(A.sum(0)%3==d)
    sign=-1 if d==2 else 1
    A=(sign*A)%3; d=int(A.sum(1)[0]%3)
    B=(3-A)%3
    C=B.copy()
    if d:
        Z=A==0
        forbidden=Z & ((Z.sum(1)==1)[:,None] | (Z.sum(0)==1)[None,:])
        i,j=linear_sum_assignment(forbidden.astype(int))
        assert not forbidden[i,j].any()
        C[i,j]+=1
    assert np.all(C.sum(0)%3==0) and np.all(C.sum(1)%3==0)
    G=nx.DiGraph(); s=('s',); t=('t',)
    G.add_node(s,demand=-int(C.sum()//3));G.add_node(t,demand=int(C.sum()//3))
    low={}
    def edge(u,v,L,U):
        L=int(L); U=int(U)
        if u not in G:G.add_node(u,demand=0)
        if v not in G:G.add_node(v,demand=0)
        G.nodes[u]['demand']+=L;G.nodes[v]['demand']-=L
        G.add_edge(u,v,capacity=U-L,weight=0);low[u,v]=L
    def interval(u,v,z):edge(u,v,z//3,(z+2)//3)
    for i in range(n):
        interval(s,('r',i),C[i,:].sum())
        interval(('c',i),t,C[:,i].sum())
        for a in range(3):
            interval(('r',i),('rt',i,a),C[i,A[i,:]==a].sum())
            interval(('ct',i,a),('c',i),C[A[:,i]==a,i].sum())
    for i in range(n):
        for j in range(n):
            a=int(A[i,j]);interval(('rt',i,a),('ct',j,a),C[i,j])
    _,f=nx.network_simplex(G)
    H=np.zeros_like(A)
    for i in range(n):
        for j in range(n):
            a=int(A[i,j]);u=('rt',i,a);v=('ct',j,a)
            H[i,j]=low[u,v]+f[u][v]
    M=3*H-B
    assert np.all(M%3==A) and np.all(M.sum(0)==d) and np.all(M.sum(1)==d)
    X=np.maximum(M,0);Y=np.maximum(-M,0)
    p=int(max(X.sum(0).max(),X.sum(1).max()))
    if d==0: assert p<=(2*n+2)//3
    else: assert p<=(2*n+4)//3
    rs=p-X.sum(1);cs=p-X.sum(0)
    for i in range(n):
        for j in range(n):
            a=min(rs[i],cs[j]);rs[i]-=a;cs[j]-=a;X[i,j]+=a;Y[i,j]+=a
    assert not rs.any() and not cs.any()
    def split(W):
        out=[]
        while W.sum():
            i,j=linear_sum_assignment((W==0).astype(int));assert (W[i,j]>0).all()
            W[i,j]-=1;out.append(j.copy())
        return out
    out=[(sign,j) for j in split(X)]+[(-sign,j) for j in split(Y)]
    reconstructed=np.zeros_like(A)
    for v,j in out:reconstructed[np.arange(n),j]+=v
    assert np.all(reconstructed%3==(sign*A)%3)
    k,r=divmod(n,3); assert len(out)<=[4*k+1,4*k+3,4*k+4][r]
    return out

def random_semimagic(n,rng,d):
    A=np.zeros((n,n),dtype=int);A[:-1,:-1]=rng.integers(0,3,(n-1,n-1))
    A[:-1,-1]=(d-A[:-1,:-1].sum(1))%3
    A[-1,:-1]=(d-A[:-1,:-1].sum(0))%3
    A[-1,-1]=(d-A[-1,:-1].sum())%3
    return A

if __name__=='__main__':
    rng=np.random.default_rng(20261204)
    total=0
    for n in [5,6,7,8,9,10,12,20,30,50]:
        costs=[]
        for d in range(3):
            for _ in range(10):
                out=construct(random_semimagic(n,rng,d));costs.append(len(out));assert len(out)<=(3*n+1)//2
        total+=len(costs)
        print(n,len(costs),max(costs),flush=True)
    print('verified certificates:',total)
