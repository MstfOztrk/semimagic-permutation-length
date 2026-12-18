# A linear bound for permutation decompositions of semimagic matrices over F₃

Let $A$ be an $n\times n$ matrix over $\mathbb F_3$, with $n\ge 1$, such that all row and column sums equal a common residue $d$. Write $\beta(A)$ for the fewest permutation matrices in a linear combination representing $A$. Integer coefficients and coefficients in $\mathbb F_3$ give the same minimum since coefficients reduce modulo 3 and every residue has an integer lift.

**Theorem.** For $n=3k,3k+1,3k+2$, respectively, $\beta(A)$ is at most $4k+1,4k+3,4k+4$. In addition, $\beta(A)\le\lceil 3n/2\rceil$ for every $n\ge 1$, answering the third question Gerry Myerson posed on MathOverflow on 11 August 2025.

Leep and Myerson (1999, Section 9, Theorem 9) give the prior bound $(q-1)n$ over $\mathbb Z/q\mathbb Z$, which is $2n$ for $q=3$. Brualdi and Meyer (2015, Lemma 2.2) use a related lift and line-sum completion. Choosing the largest original integer line sum as the target in their proof also recovers $(q-1)n$. The per-symbol rounding and the bound on the positive and negative parts here give $4n/3+O(1)$ for $q=3$.

## Constructing an integral lift

Negating $A$ preserves $\beta(A)$, so assume $d=0$ or $1$. Let $B$ be the entrywise representative of $-A$ in $\{0,1,2\}$. If $d=0$, set $E=0$. If $d=1$, choose a permutation matrix $E$ avoiding zeros that are the only zero in their row or column. To see that one exists, apply Hall's theorem to the allowed entries. A violation would give an entirely forbidden rectangle with side lengths summing to more than $n$. If both sides have at least two elements, every cell in the rectangle has another zero in both its row and column and is therefore allowed. If a side has one element, the other has size $n$, giving an all-zero line and contradicting $d=1$.

The matrix $H^*=(B+E)/3$ has entries in $[0,1]$ and integral line sums. Round it to a binary matrix $H$ while preserving line totals and rounding each symbol subtotal in each row and column to its floor or ceiling. Build a directed network whose layers are rows, row–symbol pairs, column–symbol pairs, and columns. A cell contributes an edge between its two symbol vertices. Edge values on the outer layers are the symbol subtotals. Bounds on each edge are its original floor and ceiling. The line totals are the fixed balances at the row and column vertices. The fractional values give a feasible flow, so an integral flow yields the required $H$.

In Lean, flow rounding follows from Hall's theorem. After subtracting the floor on each edge, view its fractional remainder as weight assigned to its tail and the complementary weight as assigned to its head. Each edge contributes one unit, and each vertex receives an integral quota because the net balances are integral. Replace each vertex by as many slots as its quota. The fractional assignment implies Hall's inequalities between edges and slots. A matching assigns each edge to one endpoint within its original support, producing an integral remainder with the required balances.

## Bounding the number of permutations

The integer matrix $M=3H-B$ reduces to $A$ and has common integer line sum $d$. In any line let $a,b,c$ be the counts of symbols $1,2,0$, and let $h_1,h_2,h_0$ be the corresponding counts of ones in $H$. Then $T=h_1+h_2+h_0=(2a+b+d)/3$. The positive entries of $M$ in that line sum to

$$
P=h_1+2h_2+3h_0=2T-h_1+h_0.
$$

Rounding the subtotal for symbol 1 gives $h_1\ge\lfloor 2a/3\rfloor$. If $d=0$, then $h_0=0$, giving $P\le\lfloor(2n+2)/3\rfloor$. If $d=1$, then $h_0\le1$, and the choice of $E$ gives $h_0=0$ for $c\le1$. Thus $P\le(2(n-c)+4)/3+h_0\le (2n+4)/3$.

Let $p$ be the applicable integer bound on $P$. Write $M=X-Y$ as the difference of its nonnegative parts. The row and column deficits of $X$ relative to $p$ have equal totals. Fill them using a nonnegative integer matrix $Z$, adding the same $Z$ to $Y$. Then $X+Z$ and $Y+Z$ have constant line sums $p$ and $p-d$, respectively. A nonnegative integer matrix with positive constant line sum $r$ has a supported permutation by Hall's theorem, counting $r$ units in each row and at most $r$ per adjacent column. Subtract such a permutation and induct on $r$. At $r=0$ the matrix is zero. This represents $M$ by $2p-d$ signed permutation terms. Reduction modulo 3 gives the claimed piecewise bound by taking the larger bound over $d=0,1$.

## The original bound and order four

The piecewise bound implies $\lceil3n/2\rceil$ for $n=3$ and $n\ge5$. In order one there is one permutation. In order two, the semimagic condition forces equal diagonal entries and equal off-diagonal entries, so two permutations suffice.

The exact order-four maximum of six is due to Leep and Myerson (1999, Section 9). The Lean proof reproduces the upper bound as part of the uniform result. For line sum zero the normalized argument gives six terms directly. Negation reduces line sum two to line sum one. For line sum one the upper-left nine entries uniquely determine the whole matrix. `SemimagicFour.lean` checks six-slot witnesses for all $3^9=19{,}683$ possible upper-left blocks. Each witness gives genuine permutations and coefficients, including zero padding. Lean checks the nine entries and the common line sum, then uses uniqueness to verify equality of the complete matrices. The certificate search may be run externally. Lean verifies the certificate.

## References and related work

- David B. Leep and Gerry Myerson, [“Marriage, Magic, and Solitaire”](https://www.jstor.org/stable/2589146), *American Mathematical Monthly* 106(5), 419–429 (1999), Section 9 and Theorem 9.
- Richard A. Brualdi and Seth A. Meyer, [“A Gale–Berlekamp permutation-switching problem,” Lemma 2.2](https://people.math.wisc.edu/~rbrualdi/GBreprint.pdf#page=4), *European Journal of Combinatorics* 44, 43–56 (2015). The main switching problem studies minimum weight and intensity in a coset.
- Gerry Myerson, [“Semi-magic squares and permutation matrices”](https://www.unsw.edu.au/science/our-schools/maths/engage-with-us/seminars/2016/semi-magic-squares-permutation-matrices), UNSW seminar, 10 May 2016.
- Gerry Myerson, [third semimagic question in answer 499014 to “Open problems which might benefit from computational experiments”](https://mathoverflow.net/a/499014), MathOverflow, 11 August 2025. See the [revision record](https://api.stackexchange.com/2.3/posts/499014/revisions?site=mathoverflow&filter=withbody).
- Richard A. Brualdi and Seth A. Meyer, [“Combinatorial properties of integer matrices and integer matrices mod k”](https://doi.org/10.1080/03081087.2017.1356260), *Linear and Multilinear Algebra* 66(7), 1380–1402, and their [corrigendum](https://doi.org/10.1080/03081087.2018.1538314).

## Subsequent work and replay

[T. Bakhodirkhodzhaev’s Zenodo record](https://zenodo.org/records/25262539) reports the sharp value $B_3(n)=\lceil4n/3\rceil$ for $n\geq6$. This is one term below each piecewise bound above in that range. The present Lean files prove the original bounds stated at the top of this note. The [general-modulus preprint](paper/semimagic-permutation-length-en.pdf) develops a separate uniform estimate and an even-modulus obstruction.

Run from the repository root with elan and Git installed.

```sh
lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Tactic Mathlib.Combinatorics.Hall.Basic
lake build +SemimagicFour:olean
lake env lean CheckAxioms.lean
```

The [recorded build](reports/portable-build-log.txt) includes the axiom reports. The order-four certificate can take several minutes to check. To regenerate it separately, run `python3 certificate/generate.py SemimagicFour.regenerated.lean`.
