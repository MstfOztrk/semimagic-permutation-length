"""Independent check of the four finite upper certificates (Python 3)."""
from pathlib import Path
import json
root = Path(__file__).parent
for m,n,r in [(4,10,16),(4,14,22),(6,9,16),(6,15,26)]:
    terms=json.loads((root/f'm{m}n{n}.json').read_text())
    A=([[1]*n]*3+[[3]*n]+[[2]*(n-1)+[0]]*(n-4) if m==4 else
       [[2]*n]*2+[[4]*n]+[[5]*(n-1)+[2]]+[[1]*(n-1)+[4]]*(n-4))
    assert len(terms)==r and len({tuple(p) for _,p in terms})==r
    B=[[0]*n for _ in range(n)]
    for c,p in terms:
        assert type(c) is int and 0<c<m
        assert all(type(j) is int for j in p) and sorted(p)==list(range(n))
        for i,j in enumerate(p): B[i][j]=(B[i][j]+c)%m
    assert B==A
    assert {sum(row)%m for row in A+list(zip(*A))}=={2 if m==4 else 0}
    print(f'PASS m={m} n={n} r={r} distinct terms, {n*n} entries, {2*n} margins')
