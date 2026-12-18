# Uniform bounds for permutation length of modular semimagic matrices

Mustafa Öztürk · 18 December 2026 · Preprint, revision 2

### Abstract

How many weighted permutation matrices suffice for any semimagic matrix of order $n$ modulo $m$? We bound the worst-case length by $(2-2/m)n+52m$. The error is linear in the modulus, so the estimate also controls growing moduli. We strengthen the lower bound by choosing a common sum that forces an extra hit in each selected row. For every even modulus at least four we exhibit infinitely many orders where rounding the leading term up is insufficient.

## 1. The problem and main results

Let $m\geq 2$, $n\geq 1$ and $R=\mathbb{Z}/m\mathbb{Z}$. A matrix over $R$ is semimagic when all rows and columns have the same sum. Write $P_\pi$ for the permutation matrix with ones at $(i,\pi(i))$. For an $n\times n$ semimagic matrix $A$, define

$$
\beta_m(A)=\min\{r:A=\sum_{j=1}^r c_jP_{\pi_j},\ c_j\in R\},\qquad B_m(n)=\max_A\beta_m(A).
$$

Combining equal permutations and dropping zero coefficients preserves the minimum. This is the support problem of Leep and Myerson [1]. Myerson asked about the case $m=3$ [2]. Brualdi and Meyer discuss related modular questions [3, 4].

**Theorem 1.** Put $u=\min(m,n)$. For prime and composite moduli alike,

$$
\left\lceil\frac{(2n-1)(u-1)}{u}\right\rceil\leq B_m(n)\leq\left\lfloor\frac{2(m-1)n}{m}+52m\right\rfloor.
$$

**Theorem 2.** For $h\geq 2$ and $t\geq 6h+4$, the gap satisfies

$$
1\leq B_{2h}(ht)-(2h-1)t\leq104h.
$$

The upper endpoint follows from Theorem 1. The lower endpoint rules out a universal ceiling formula. Neither constant is asserted to be optimal.

---

## 2. A lower bound from the last column

Put $N=n-1$. Choose $d=0$ if $N$ is a unit in $R$, and $d=1$ otherwise. In both cases $d-Na\neq 0$ for every nonzero $a$. In the second case equality would provide an inverse of $N$. In row $i$ for $1\leq i\leq N$, put the residue $i$ in the first $N$ cells and $d-Ni$ in the last. Complete the last row to give every column sum $d$. This row sums to $nd-Nd=d$.

In an expression with $r$ terms, let $C_a$ count terms with coefficient $a$. A hit means a permutation selects a given cell. In a cell of value $a\neq 0$, the number of hits plus the number with coefficient $a$ is at least two. Indeed, a single hit must have coefficient $a$. In each of the first $u-1$ rows the last cell needs at least one more hit. Each term hits each row once. Thus

$$
2N+1\leq r+C_a,\qquad (u-1)(2N+1)\leq (u-1)r+\sum_{a=1}^{u-1}C_a\leq ur.
$$

This proves the lower bound. If $m\mid n$, all selected rows are constant and one may use $2n$ in place of $2n-1$. When $m\geq n$, the general bound rounds up to $2n-2$.

### Two completion facts

**Regular completion.** We call a row or column a line. Integral nonnegative row and column quotas with equal totals can be filled by matching a positive row and column and assigning the smaller remaining quota. This completes any nonnegative integer matrix of line sums at most $p$ to one with every sum $p$. Hall’s theorem [5] then gives a decomposition into $p$ permutations. For $p>0$, any $k$ rows send $kp$ units to columns of capacity $p$, hence have at least $k$ neighbors. Subtract a matching and repeat.

**Signed cost.** For an integer matrix of zero line sums, call the sum of absolute values on a line its mass. If every line has mass at most $L$, both parts of the positive-minus-negative decomposition have identical corresponding margins at most $\lfloor L/2\rfloor$. Add the same completion to both and subtract their decompositions. The cost is at most $L$ terms.

**Baseline.** For ordinary representatives modulo $m$, all line sums are congruent. Complete them to the largest sum using multiples of $m$ by filling the deficits divided by $m$. This also gives $B_m(n)\leq (m-1)n$ [1].

---

## 3. Rounding pairs of labels

The first version [6] used equitable edge coloring [7] separately for each residue. Here we control all label counts at once. Only the upper deviations matter because we can fill deficits afterwards.

**Rounding lemma.** Each of $h$ objects has finitely many options with rational probabilities. Each option carries nonnegative rational weights on finitely many constraints, with total weight at most four. One can select a single option per object so each load is at most its initial expectation plus four.

**Proof.** Write $S$ for the positive support of the current probabilities $x_i$. For a constraint of initial load $R$ and weights $w_i$, retain its equality only while $\sum_{i\in S}w_i>R+4$. When dropped it remains safe as support shrinks. Each retained constraint satisfies $\sum_{i\in S}w_i(1-x_i)>4$. Summing these quantities over the retained constraints gives at most

$$
4\sum_{i\in S}(1-x_i)=4(|S|-h).
$$

If $|S|>h$, there are fewer than $|S|-h$ retained equations. Together with the $h$ object equations they admit a nonzero rational null direction on $S$. It has both signs because the sum within each object is fixed. Move until the first probability reaches zero. This strictly shrinks $S$. At size $h$ the selection is integral.

### Application to a regular multigraph

Let $W$ be a nonnegative integer matrix of common sum $D$. View $W_{ij}$ as the number of edges at cell $(i,j)$. Encode a target modulo $b$ that vanishes wherever $W$ vanishes. Give one edge at each occupied cell the target value and all remaining edges zero. For an edge of value $x$ choose the labels $u,x-u$ modulo $b$, initially with $u$ uniform.

Count occurrences of each label in each line, including repetitions. Each option contributes four in total, and every expected count is $2D/b$. The lemma bounds each count by $p=\lfloor 2D/b\rfloor+4$. Complete each label matrix to degree $p$. The total additions on any line are $bp-2D\leq4b$. For any weights vanishing at label zero the completed sum costs at most $(b-1)p$ permutations.

---

## 4. The residual and its digits

Apply §3 to $A$ with modulus $m$ and all edge counts one. Weight each label by its own residue. The completed sum $S$ costs at most $(2-2/m)n+4(m-1)$. The difference $A-S$ is semimagic. Subtract its common sum times the identity, costing one term. The residual has zero line sums and is supported on added labels and the diagonal. Complete those multiplicities to a common sum $D=4m+1$ and call the resulting matrix $W$.

**Lifting.** A rational matrix with integral margins can be rounded to floors or ceilings preserving all margins. The fractional positions form a bipartite graph without degree-one vertices. On an even cycle alternately increase and decrease entries to the first integer boundary. Repeat until integral. Thus a zero-margin matrix modulo $b$ lifts to an integer matrix of zero margins, with zeros preserved and absolute entries below $b$. For ordinary representatives $R$, subtract $b$ times a rounding of $R/b$ from $R$. Lift our residual this way modulo $m$ to obtain $X$.

### The cost of one digit

Let $b=2s+1$. Take an integer matrix $T$ of zero margins supported on $W$ with $|T_{ij}|\leq b$. Encode it modulo $b$ by §3, weighting labels by the integers from $-s$ to $s$. Write $P$ for the weighted original labels and $E$ for the additions. Each line of $P+E$ sums to zero because the weights sum to zero. It costs at most $2D+8s$ terms. Each line of $E$ has mass at most $4bs$.

Write $T=P+bY$. At a cell of multiplicity $w>0$ we have $b|Y_{ij}|\leq b+(b-1)w<b(w+1)$, so $|Y_{ij}|\leq w$. Elsewhere the carry is zero. Thus $Y$ has line mass at most $D$. Its signed line sums have magnitude at most $e=4s$ because multiplying them by $b$ gives the corresponding sums of $E$.

Add a matrix with margins $e$ minus those of $Y$ and subtract one with all margins $e$, both nonnegative by §2. The net change $G$ has line mass at most $3e$. Now $F=Y+G$ and $-E-bG$ have zero margins and masses at most $D+12s$ and $16bs$. Apply §2 to both in $T=(P+E)+bF-E-bG$. Scaling costs no terms. The total is bounded by

$$
f(D,s)=2D+8s+D+12s+16bs=3D+36s+32s^2.
$$

---

## 5. Choosing the two bases

For $m\leq12$, apply §2 directly to $X$. Its line mass is at most $(m-1)D$. Including the first stage, the overhead beyond $(2-2/m)n$ is at most $4(m-1)+1+(m-1)D\leq52m$.

Otherwise take $b=2s+1$ and $c=2t+1$ with $bc\geq m-1$. Use §4 to lift $X$ modulo $b$ to $Z$ with $|Z_{ij}|<b$. Write $X=Z+bY$. Since $|X_{ij}|\leq bc$, integrality gives $|Y_{ij}|\leq c$. Both digits have zero margins and vanish off the support of $W$. Apply the digit construction to $Z$ and $Y$ separately and reduce their recombination modulo $m$. The overhead is at most

$$
4(m-1)+1+f(D,s)+f(D,t)=28m+3+36(s+t)+32(s^2+t^2).
$$

| $m$ | $s$ | $t$ | $bc$ |
|---|---|---|---|
| 13–16 | 1 | 2 | 15 |
| 17–26 | 2 | 2 | 25 |
| 27–36 | 2 | 3 | 35 |
| 37–50 | 3 | 3 | 49 |
| 51–64 | 3 | 4 | 63 |

Check $bc\geq m-1$ at each right endpoint and the overhead bound at the left. For $m\geq65$ take $k=\lfloor\sqrt{m-2}\rfloor$ and $s=t=\lfloor(k+1)/2\rfloor$. Then $2s+1\geq k+1$ and $2s-1\leq k$, giving $bc\geq m-1$ and $m\geq4s^2-4s+3$. We need $64s^2+72s+3\leq24m$. For $s\leq4$ use $m\geq65$. For $s\geq5$ the difference is at least

$$
32s^2-168s+69=32(s-5)^2+152(s-5)+29>0.
$$

This completes Theorem 1. For $n\geq m$, dividing by $n$ gives

$$
-\frac{1-1/m}{n}\leq\frac{B_m(n)}{n}-\left(2-\frac{2}{m}\right)\leq\frac{52m}{n}.
$$

For fixed $m$ the ratio tends to $2-2/m$. If $m=o(n)$ the difference still tends to zero. If also $m\to\infty$, the ratio tends to two. If $m^2=o(n)$, the sharper expansion is $B_m(n)=2n-2n/m+o(n/m)$.

---

## 6. The obstruction for odd multipliers

Write $m=2h$, $n=ht$. Suppose $(2h-1)t$ terms suffice, padding with zeros if necessary. Let $C_x$ count coefficient $x$. A constant nonzero row of value $x$ forces $C_x\geq t$. At equality every cell has either one hit of value $x$ or two hits summing to $x$. Thus whenever $2y=x$, the count $C_y$ must be even. For a row beginning with $n-1$ copies of $x\neq 0$, let $H$ count last-cell hits and $H_x$ those of coefficient $x$. Section 2 gives

$$
H+H_x\leq 2+C_x-t.
$$

**Case $h=2$.** Let $t\geq5$ be odd. Take three constant rows of ones, one of threes, then rows of twos ending in zero. All line sums are two modulo four. We have $C_1,C_3\geq t$ and $t-2\leq C_2\leq t$. If $C_2<t$, the bottom last cells can receive at most one hit and hence no nonzero hit. The last column requires

$$
C_1+C_2+C_3\leq 3(2+C_1-t)+(2+C_3-t).
$$

Using $C_1\leq2t-C_2$ gives $3C_2\leq8$, impossible. Otherwise all three counts equal $t$. No coefficient two can hit a bottom last cell, since a hit of coefficient two would have to stand alone. Each of the top four cells in the last column accepts at most two hits and cannot contain two copies of coefficient two, which would sum to zero. Four slots cannot hold $t$ twos.

**Case $h=3$.** For odd $t\geq3$, take constant rows $2,2,4$, one row of fives ending in two, then rows of ones ending in four. All sums vanish modulo six. Equality $C_2=C_4=t$ contradicts parity since $4+4=2$. Thus at most $3t-1=n-1$ terms are odd. The first $n-1$ cells of every nonconstant row use all of them. Both $C_2,C_4\leq t+1$, so the first three last cells each receive at most three hits, at most two odd by parity. Six cannot accommodate $n-1\geq8$.

**Case $h\geq4$.** For odd $t\geq3$, start with ones ending in $-(n-1)$, then constant rows $2i$ for $1\leq i\leq n-2$. Complete the columns to zero. Each nonzero even residue occurs as a constant row. The first row leaves at most one term beyond the required $(h-1)t$ even terms, and none when $h=4$ since the last entry is then odd too. Each pair $(2,4)$ and $(-2,-4)$ needs an excess term by parity. They are disjoint for $h\geq5$. For $h=4$ the first pair suffices.

---

## 7. Even multipliers and exact witnesses

Suppose $t=2k$, $k\geq3h+2$. Put $a=h$, $m=2h$, $n=mk$ and $S=R\setminus\{0,a\}$. A row labeled $x$ has $n-1$ copies of $x$ followed by $x+a$. Use each label in $S$ once, add labels $1,h-1$, then $n-m$ copies of $a$. The elements of $S$ sum to zero by negation, and the extra pair sums to $a$. As $n-m$ and $n$ are even, all line sums are $a$.

Assume $r=(m-1)t$ terms. For $x\in S$ ignore hits of coefficient $a$ and give every other hit one point, with one extra point for $x$ or $x+a$. Each cell of row $x$ needs two points. Hits of $a$ alone sum to zero or $a$. If only one other hit occurs, it has coefficient $x$ or $x+a$. Consequently

$$
r-C_a+C_x+C_{x+a}\geq2n.
$$

Sum once per pair $\{x,x+a\}$, of which there are $h-1$. Since their total count is at most $r-C_a$, we get $C_a\leq t$. The rows labeled $a$ give $C_a\geq t-2$. Their final cells are zero and cannot take an $a$ since $H+H_a\leq2$.

For $x\in S$ at least one last-cell hit differs from $a$. Thus at most $D_x=C_x+1-t$ hits of $a$ occur there and $D_x\geq0$. Summing gives

$$
\sum_{x\in S}D_x\leq r-C_a+(m-2)(1-t)\leq m.
$$

Each extra row contributes at most $m$ too. The final column can receive at most $3m$ hits of $a$, contradicting $C_a\geq t-2>3m$. Together with §6 this proves Theorem 2.

### Four matrices from §6

| $m$ | $n$ | $(2-2/m)n$ | $\beta_m(A)$ |
|---|---|---|---|
| 4 | 10 | 15 | 16 |
| 4 | 14 | 21 | 22 |
| 6 | 9 | 15 | 16 |
| 6 | 15 | 25 | 26 |

Explicit lists attain these lengths. Each length is exact for its matrix and provides a lower bound for $B_m(n)$.

---

## 8. Scope and reproducibility

**Ternary case.** Our earlier mod 3 proof gives $B_3(n)\leq\lceil 3n/2\rceil$ in all positive orders. Bakhodirkhodzhaev [8] reports $B_3(n)=\lceil4n/3\rceil$ for $n\geq6$. Theorem 2 shows why this rounding pattern cannot extend to all even moduli. Neither theorem uses the reported ternary result as an assumption.

**Formal scope.** In the uniform subproject, Lean 4.19.0 with Mathlib v4.19.0 checks the upper bound (UniformSM), lower bound and even gap (LowerSM), and the estimates for growing moduli (MovingSM). Limit statements there use eventual inequalities after clearing denominators for every positive integer precision parameter. The independent original proof states the fixed-modulus limit over the reals.

**Evidence.** The clean build log records 14 modules and 20 axiom reports. Only propext, Classical.choice and Quot.sound appear. A separate Lean file (Examples) checks the four exact lengths. An independent breadth-first search enumerated 72,571 matrices across 19 parameter pairs. These experiments do not enter the proofs. The first version [6] retains the equitable-coloring argument and additional exact cases.

**Disclosure.** ChatGPT, Codex and Claude assisted with exploration, formalization, computation and writing. This preprint makes no claim of priority or independent peer review.

### References

[1] D. B. Leep and G. Myerson. [Marriage, Magic, and Solitaire](https://doi.org/10.2307/2589146). American Mathematical Monthly 106 (1999), 419–429. See §9.

[2] G. Myerson. [Open problems which might benefit from computational experiments](https://mathoverflow.net/a/499014). MathOverflow, answer 499014, item 3 (2025).

[3] R. A. Brualdi and S. A. Meyer. [Combinatorial properties of integer matrices and integer matrices mod k](https://doi.org/10.1080/03081087.2017.1356260). Linear and Multilinear Algebra 66 (2018), 1380–1402.

[4] R. A. Brualdi and S. A. Meyer. [Corrigendum to item 3](https://doi.org/10.1080/03081087.2018.1538314). Linear and Multilinear Algebra 67 (2019), 647–648.

[5] P. Hall. [On Representatives of Subsets](https://doi.org/10.1112/jlms/s1-10.37.26). Journal of the London Mathematical Society 10 (1935), 26–30.

[6] M. Öztürk. [Permutation length of semimagic matrices modulo m](https://github.com/MstfOztrk/semimagic-permutation-length/tree/a954850fea6d870bb708b9d26279303ad5613295/paper). First version, 6 December 2026.

[7] D. de Werra. [Equitable colorations of graphs](https://www.numdam.org/item/M2AN_1971__5_3_3_0/). R.I.R.O. Série rouge 5 (1971), 3–8.

[8] T. Bakhodirkhodzhaev. [Ternary permutation support, Theorem 1](https://zenodo.org/records/25262539). Zenodo, record 25262539.
