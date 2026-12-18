"""Finite cross-checks only. No Lean component depends on this file."""
from collections import deque
from itertools import permutations
from math import isqrt
from fractions import Fraction

def bfs(m,n):
    # Any common sum and top-left block extend uniquely. Work in these coordinates.
    k = n-1
    zero = (0,)*(k*k+1)
    gens = {tuple(c*int(p[i]==j) for i in range(k) for j in range(k))+(c,)
            for p in permutations(range(n)) for c in range(1,m)}
    dist = {zero:0}
    q = deque([zero])
    while q:
        x = q.popleft()
        for g in gens:
            y = tuple((a+b)%m for a,b in zip(x,g))
            if y not in dist:
                dist[y] = dist[x]+1
                q.append(y)
    assert len(dist)==m**(k*k+1)
    d = 0 if any(k*i%m==1 for i in range(m)) else 1
    stripe = tuple((i+1)%m for i in range(k) for _ in range(k))+(d,)
    u = min(m,n)
    lower = ((2*n-1)*(u-1)+u-1)//u
    worst = max(dist.values())
    assert lower<=dist[stripe]<=worst
    assert m*worst<=2*(m-1)*n+52*m*m
    print(f'm={m} n={n} states={len(dist)} lower={lower} witness={dist[stripe]} exact_B={worst}')
def bases(m):
    for threshold,s,t in [(16,1,2),(26,2,2),(36,2,3),(50,3,3),(64,3,4)]:
        if m<=threshold:
            return s,t
    s = (isqrt(m-2)+1)//2
    return s,s
def check(m):
    D=4*m+1
    fee=lambda s: 3*D+36*s+32*s*s
    if m<=12:
        f=(m-1)*D
    else:
        s,t=bases(m)
        assert m-1<=(2*s+1)*(2*t+1)
        f=fee(s)+fee(t)
    assert 4*(m-1)+1+f<=52*m
    return 4*(m-1)+1+f
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled')
    for n,limit in [(1,5),(2,9),(3,6),(4,3)]:
        for m in range(2,limit+1):
            bfs(m,n)
    x=max(range(2,1000001),key=lambda m:check(m)/m)
    print('Cost checks, m=2..1000000. Largest tested overhead/m for this construction:',Fraction(check(x),x),'at m=',x)
