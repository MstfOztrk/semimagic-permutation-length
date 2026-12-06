# Permutation length of semimagic matrices modulo m

AUTHOR: Mustafa Öztürk
DATE: 6 December 2026 • Preprint

## Abstract

Let βₘ(A) be the minimum number of scalar-weighted permutation matrices that sum to an n × n matrix A over ℤ/mℤ, and let Bₘ(n) be the maximum of βₘ(A) over matrices with a common row and column sum. For each fixed integer m ≥ 2 we prove Bₘ(n) = (2 − 2/m)n + Oₘ(1). A family of matrices with constant segments in selected rows gives the lower bound by charging single-hit cells to their coefficients. For the upper bound, equitable edge colorings yield a split of each entry into two residues with nearly uniform coefficient counts. Regular completion and a modular correction then give a decomposition. The fixed-modulus limit was formalized in Lean 4 and also verified with a separate native Windows build.

**Keywords.** Semimagic matrices, permutation matrices, equitable edge coloring, modular linear combinations, formal verification.

## 1. Introduction and statement

Fix m ≥ 2 and put R = ℤ/mℤ. For π ∈ Sₙ write P_π for the matrix whose (i,j)-entry is 1 if π(i) = j and 0 otherwise. Call A ∈ Rⁿˣⁿ semimagic if every row and every column sums to a common d ∈ R. Define βₘ(A) to be the least r such that A = ∑_{t=1}ʳ c_t P_{π_t} with c_t ∈ R, and define Bₘ(n) to be the maximum of βₘ(A) over semimagic A. Zero coefficients may be discarded and repeated permutations may be combined. Allowing repeated permutations and zero coefficients therefore gives the same minimum as counting distinct permutations with nonzero coefficients.

Leep and Myerson studied permutation decompositions of semimagic matrices [1]. Myerson later asked whether B₃(n) ≤ ⌈3n/2⌉ [2]. Brualdi and Meyer studied related generating-set and decomposition questions over ℤ and ℤ/mℤ [3, 4]. The companion mod-3 development in the repository gives the bounds 4k+1, 4k+3 and 4k+4 for n = 3k, 3k+1 and 3k+2, respectively, as well as Myerson’s bound for every n ≥ 1 [6].

**Theorem 1.** For m ≥ 2 and n ≥ 1, put p = 2⌊n/m⌋ + 2m and D = 4m(m−1)². Then Bₘ(n) ≤ (m−1)p + D. For n ≥ m,

> Bₘ(n) ≥ ⌈2(m−1)(n−1)/m⌉.

If additionally m divides n, n−1 can be replaced by n. Consequently, for every fixed m ≥ 2,

> lim_{n→∞} Bₘ(n)/n = 2 − 2/m.

The result applies to prime and composite m. The constants in the upper bound depend on m, which is held fixed in the limit. The proof below also gives a finite algorithm for producing a decomposition.

## 2. Integer completion and modular lifting

**Lemma 2 (transport and regular decomposition).** Given nonnegative integer row and column quotas with the same total, there is a nonnegative integer matrix with those quotas. A square nonnegative integer matrix with every line sum equal to k is a sum of k permutation matrices.

**Proof.** If the common total is positive, choose a row and a column with positive remaining quotas and allocate their minimum at the corresponding entry. This decreases the total still to allocate and keeps the two quota totals equal. Iterate. For regular decomposition, the case k = 0 gives the zero matrix. If k > 0, send a set X of rows to the columns N(X) met by positive entries. The k|X| units in these rows fit into at most k|N(X)| units in those columns. Hall’s theorem [7] gives a perfect matching in the support. Subtract its permutation matrix and apply induction at degree k−1. □

**Lemma 3 (modular lift).** Suppose the least nonnegative representatives of a semimagic matrix E have every integer line sum at most D. Then βₘ(E) ≤ D.

**Proof.** Write R_E for the integer matrix of representatives and K for its largest row or column sum. Each line sum is congruent to the common sum of E, so every deficit from K is a nonnegative multiple of m. Total row and column deficits agree. Use Lemma 2 to fill the deficits divided by m, then multiply the filling matrix by m. The resulting lift is K-regular and has the same reduction as E. Lemma 2 gives a decomposition of length K ≤ D. □

The same argument applied directly to A gives βₘ(A) ≤ (m−1)n. Also, prescribing the upper-left (n−1) × (n−1) block and the common sum determines A uniquely. Fill the last column and row by subtraction. The two requirements for the bottom-right entry agree because the total of all row sums equals the total of all column sums. Hence the set of semimagic matrices has m^((n−1)²+1) elements.

## 3. Lower bound by counting single hits

Assume n ≥ m. In the first n−1 columns of row a, for each integer a = 1,…,m−1, put the residue a. In the other rows of the upper-left block put zero. Extend this block to a matrix whose common sum is zero using the construction above. Each of the m−1 specified rows has q = n−1 designated cells equal to its own nonzero residue.

Consider a representation by r weighted permutations. Every designated cell receives at least one hit from a permutation. If it receives exactly one hit, its coefficient must be the prescribed a. In row a let h_j be the number of hits on designated cell j and let s_j indicate h_j = 1. Then h_j+s_j ≥ 2 for each designated cell. A single permutation hits at most one designated cell per row, so ∑ h_j ≤ r. Similarly, ∑ s_j ≤ r_a, where r_a counts terms with coefficient a. Thus 2q ≤ r+r_a. Summing this inequality over the m−1 distinct nonzero coefficients and using ∑ r_a ≤ r gives mr ≥ 2(m−1)q.

When m divides n, use m−1 whole constant rows with values 1,…,m−1. Use one additional constant row with value −∑_{a=1}^{m−1} a and fill any remaining rows with zeros. All column sums are zero and all row sums are zero because m divides n. Here q = n, so the stronger bound follows.

## 4. Upper bound by equitable edge coloring

**Lemma 4 (equitable bipartite coloring [5]).** Given a finite bipartite graph and m ≥ 1, the edges can be colored in m colors so that at a vertex of degree d each color occurs either ⌊d/m⌋ or ⌈d/m⌉ times.

**Proof.** At each vertex, partition the incident edges into blocks of size m and at most one smaller block. Replace the vertex by one clone per block and retain each original edge between its designated clones. Pad the smaller side with isolated vertices to make the sides equal. The cloned graph has maximum degree m. The deficits from degree m on the two sides have equal totals. Lemma 2 completes the graph to an m-regular bipartite multigraph by adding edges and decomposes this multigraph into m perfect matchings. Give each matching a distinct color and remove the added edges. A full clone has every color once, since no edge was added at that clone. A partial clone has each color at most once. Merging the clones proves the assertion. □

**Step 1. Split each entry.** For each s ∈ R, apply Lemma 4 to the bipartite graph whose edges are the cells with entry s, with rows and columns as vertices. Label the colors by R. If (i,j) has entry s and color b, assign it the ordered pair (b,s−b). For each a ∈ R other than zero, let W_a(i,j) count the occurrences of a in that pair. If both entries are a, its count is two. Entrywise over R, A = ∑_{a≠0} aW_a.

**Step 2. Control line sums.** Fix a line v, let d_s be its number of entries of value s, and put Q = ∑_s ⌊d_s/m⌋. Since ∑_s d_s = n and ∑_s (d_s mod m) ≤ m(m−1), division by m gives

> ⌊n/m⌋ − (m−1) ≤ Q ≤ ⌊n/m⌋.

An occurrence of a in a cell of value s comes from color a in the first position or color s−a in the second. By Lemma 4, these two counts together lie between 2⌊d_s/m⌋ and 2⌊d_s/m⌋+2, also when the colors coincide. Thus every line sum of W_a lies between 2⌊n/m⌋−2(m−1) and p = 2⌊n/m⌋+2m. These inequalities are in the integers and a negative lower bound causes no restriction.

**Step 3. Complete and decompose.** For each a ≠ 0, the row and column deficits of W_a from p are nonnegative, have equal totals, and each is at most 4m. Lemma 2 provides a filling matrix Z_a and decomposes W_a+Z_a into p permutation matrices. Put S = ∑_{a≠0} a(W_a+Z_a) over R. Then S has a decomposition of length at most (m−1)p and is semimagic.

**Step 4. Correct the error.** The matrix E = A−S = −∑_{a≠0} aZ_a is semimagic. On each line, a nonzero entry of E must lie in the support of at least one Z_a. The sum of all Z_a on that line is at most 4m(m−1), so there are at most that many nonzero entries of E. Each representative is at most m−1, so the integer representative line sum is at most D = 4m(m−1)². Lemma 3 gives a decomposition of E of length at most D. Combining it with that of S proves the upper bound in Theorem 1. Divide the bounds in Theorem 1 by n and take n to infinity to obtain the stated limit. □

## 5. Further bounds and exact cases

**Sparse rounding variant.** The same coefficient splitting gives the upper bound 2(m−1)n/m + 8(m−1) + 16(m−1)². Use variables x_{ij,b} for the pair (b,Aᵢⱼ−b), initially all 1/m. Preserve the sum 1 in every cell. For each line and nonzero coefficient, initially preserve its weighted count 2n/m. A variable has total weight at most four over the line-count equations, since the two positions contribute to one row and one column each. Freeze variables at 0 or 1. Drop a line-count equation permanently once its remaining weight on fractional variables is at most eight. With F fractional variables, at most F/2 cell equations involve them and fewer than F/2 still-active line equations do. The latter assertion follows by summing their remaining weights, each greater than eight. If F > 0, move in a nonzero nullspace direction until a variable reaches an endpoint. The final counts differ from 2n/m by at most eight. Complete at the maximum line sum for each coefficient and apply Lemma 3 to the error. The largest deficit per line and coefficient is at most 16, giving the claimed bound. This additive constant improves Theorem 1's bound with p replaced by 2n/m+2m when m ≥ 5.

**A bound for growing m.** If m−1 ≤ 2ᵏ with k ≥ 0, then Bₘ(n) ≤ 2⌊n/2⌋(k+1)+1. To prove this, use the fact that a rational matrix with integer line sums can be rounded entrywise to its floors or ceilings while preserving all line sums. After subtracting floors, a row-column flow with integral quotas and unit capacities on the fractional positions gives such a rounding by integral max flow. Subtract dI from A, lift to least nonnegative representatives R, and round R/m preserving the integer line sums. If H is the rounded matrix, R−mH has zero integer line sums and absolute entries at most m−1. For any zero-line-sum integer matrix X bounded by 2ᵏ, round X/2 with zero line sums when k>0. The rounded matrix Y is bounded by 2^(k−1) and X−2Y has entries in {−1,0,1} and zero line sums. At k=0 use X itself. In each signed digit matrix, the positive and negative parts have equal corresponding line sums, at most ⌊n/2⌋. Complete both parts with the same transport matrix to degree ⌊n/2⌋ and subtract their decompositions. This costs at most 2⌊n/2⌋ permutations per digit. Iterate k+1 times and restore dI.

**Exact small orders.** Bₘ(1)=1 and Bₘ(2)=2, since each 2 × 2 semimagic matrix is a combination of the two permutation matrices and the all-ones matrix needs both. Likewise B₂(n)=n by the baseline upper bound and the all-ones matrix. For n=3,

> Bₘ(3) = 6 − ⌈6/m⌉.

Indeed, each cell lies in exactly one even and one odd permutation, and each even–odd pair meets in one cell. The kernel of the coefficient-to-matrix map therefore consists of adding a common t to all three even coefficients and subtracting t from all three odd ones. Its size is m, so its image has size m⁵ and equals the set of semimagic 3 × 3 matrices. In a coset, each of the six coefficients becomes zero for one value of t. The optimal shift zeros the most frequent zero-producing value. Its multiplicity is at least ⌈6/m⌉, and six values distributed as evenly as possible among m residues attain equality.

**Large m at fixed n.** Put d=(n−1)²+1. The identity, the transpositions (i n), and the cycles (i j n) for distinct i,j<n give d permutation matrices that span the semimagic matrices over R. In the upper-left block, subtract the identity from (i n) to obtain −Eᵢᵢ with common sum zero. The cycle gives Eᵢⱼ−Eᵢᵢ−Eⱼⱼ after subtraction of the identity, using the convention P_π(i,π(i))=1. These differences span the entire upper-left block with common sum zero, and the identity sets the common sum independently. If m > C(n!,d−1), where C denotes the binomial coefficient, then at most C(n!,d−1)m^(d−1) matrices have representations with at most d−1 terms, by padding the support and taking the union over all supports. This is fewer than mᵈ, so Bₘ(n)=d in this range.

## 6. Computation and formal verification

For n≤4 and 2≤m≤5, the accompanying exhaustive breadth-first search uses the upper-left block and the common sum as coordinates. Its edges add a nonzero scalar multiple of a permutation matrix. Distances from the zero matrix are therefore exactly βₘ, and their maximum is Bₘ(n). For n=4 the maxima for m=2,3,4,5 are 4,6,6,7 respectively. The mod-3 value at order four was already known [1]. The repository also includes a constructive Python implementation and its recorded 108 certificate checks. These computations are separate from the proof of the limit.

The Lean theorem `SemimagicAsymptotic.main` states the limit for every natural m with 2≤m. It proves both bounds internally. The canonical source was checked in Lean 4.37.0-rc2 with Mathlib. The formal upper estimate is mr ≤ 2(m−1)n+10m⁵, using a more generous modular lift bound than Lemma 3. A compatibility copy was independently rebuilt with the native Windows Lean 4.19.0 executable and Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. That build and a separate theorem-signature check each exited with code zero, with warnings treated as errors. Both axiom reports list propext, Classical.choice and Quot.sound. The formal scope is the general lower bound, a general upper bound sufficient for the limit, and the limit itself. The other results in Section 5 are ordinary mathematical proofs in this manuscript. Source hashes, the compatibility differences and the build log are included in the repository [6].

**Research status and disclosure.** This manuscript is a preprint. The cited literature documents the problem and the constituent results. Priority for the fixed-modulus asymptotic formula has not been established. ChatGPT, Codex and Claude assisted with mathematical exploration, formalization, computation and preparation of the manuscript.

## References

[1] D. B. Leep and G. Myerson, “Marriage, Magic, and Solitaire,” American Mathematical Monthly 106 (1999), no. 5, 419–429, especially §9. https://doi.org/10.2307/2589146

[2] G. Myerson, answer to “Open problems which might benefit from computational experiments,” MathOverflow, 11 August 2025, third question. https://mathoverflow.net/a/499014

[3] R. A. Brualdi and S. A. Meyer, “Combinatorial properties of integer matrices and integer matrices mod k,” Linear and Multilinear Algebra 66 (2018), no. 7, 1380–1402. https://doi.org/10.1080/03081087.2017.1356260

[4] R. A. Brualdi and S. A. Meyer, corrigendum to [3], Linear and Multilinear Algebra 67 (2019), no. 3, 647–648. https://doi.org/10.1080/03081087.2018.1538314

[5] D. de Werra, “Equitable colorations of graphs,” R.I.R.O. Recherche opérationnelle, Série rouge 5 (1971), no. R3, 3–8, Corollary 3. https://www.numdam.org/item/M2AN_1971__5_3_3_0/

[6] M. Öztürk, source code, proof notes and verification artifacts. https://github.com/MstfOztrk/semimagic-permutation-length

[7] P. Hall, “On Representatives of Subsets,” Journal of the London Mathematical Society s1-10 (1935), no. 1, 26–30. https://doi.org/10.1112/jlms/s1-10.37.26
