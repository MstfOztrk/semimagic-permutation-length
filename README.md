# Modular semimagic matrices

**Permutation length over ℤ/mℤ · Mustafa Öztürk · 18 December 2026 · Preprint v2**

How many weighted permutation matrices are needed to represent a square matrix whose rows and columns all have the same sum modulo $m$? Write $B_m(n)$ for the largest minimum length among such matrices of order $n$. Repeated permutations can be combined and zero coefficients removed.

| Manuscript | Read | Source |
| --- | --- | --- |
| Uniform bounds for permutation length of modular semimagic matrices | [English PDF](paper/semimagic-permutation-length-en.pdf) | [Markdown](paper/semimagic-permutation-length-en.md) |
| Modüler yarı sihirli matrislerde permütasyon uzunluğu için genel sınırlar | [Türkçe PDF](paper/semimagic-permutation-length-tr.pdf) | [Markdown](paper/semimagic-permutation-length-tr.md) |

[Lean proofs and replay instructions](uniform/) · [Build log](uniform/Semimagic52-build.log) · [Verification report](reports/uniform-verification.md) · [Changes since v1](CHANGELOG.md)

## Results

For $m\geq 2$, $n\geq 1$ and $u=\min(m,n)$, the following bounds hold.

$$
\left\lceil\frac{(2n-1)(u-1)}{u}\right\rceil
\le B_m(n) \le
\left\lfloor\frac{2(m-1)n}{m}+52m\right\rfloor.
$$

The additive error is linear in the modulus. The theorem applies to composite as well as prime moduli. The constant 52 is sufficient and may admit improvement. For small orders, the older bound $(m-1)n$ can be better.

* **Varying modulus.** If $m=o(n)$ then $B_m(n)/n-(2-2/m)\to 0$. In particular $B_m(n)/n\to 2$ if also $m\to\infty$. When $m^2=o(n)$ the error in $B_m(n)$ is $o(n/m)$ relative to the leading term $(2-2/m)n$.
* **Even moduli.** For $h\ge 2$ and $t\ge 6h+4$ we prove $1\le B_{2h}(ht)-(2h-1)t\le104h$. Thus rounding the leading term up fails for infinitely many orders for each even modulus at least four.
* **Four individual matrices.** The pairs $(m,n)=(4,10),(4,14),(6,9),(6,15)$ have [explicit witnesses](uniform/Examples.lean) of exact lengths 16, 22, 16 and 26 respectively. They give lower bounds on the corresponding maxima.

The [original question](https://mathoverflow.net/a/499014) concerns modulus three. The [earlier proof in this repository](PROOF.md) gives Myerson’s bound in every positive order. [T. Bakhodirkhodzhaev](https://zenodo.org/records/25262539) reports the sharp ternary maximum $\lceil4n/3\rceil$ for $n\geq6$. That external theorem is independent of the formal development here. The general exact maximum remains unresolved in this work.

## Verify the results

Start with [the scripts and module guide](uniform/README.md) for the current theorem. The [recorded replay](uniform/Semimagic52-build.log) used Lean 4.19.0 and Mathlib v4.19.0. The extra [witness checks](uniform/examples/verification.log) have a separate log. The source digests can be checked with `sha256sum -c SHA256SUMS.txt` from the repository root.

The [original fixed-modulus development](reports/asymptotic-verification.md) and the [ternary development](PROOF.md) retain their own build instructions. The two general proofs reuse declaration names and should be built separately. The [computational supplement](reports/general-modulus-computation.md) distinguishes the finite searches from the proofs.

## Türkçe özet

Her satır ve sütunun aynı toplamı verdiği bir matrisi, katsayılı permütasyon matrislerinin toplamı olarak yazıyoruz. En zor örneğin gerektirdiği terim sayısını iki taraftan sınırladık. Yeni hata sınırı sayesinde matris büyürken mod da büyüyebiliyor. Ayrıca 4 ve üzerindeki her çift modda, baş terimi yukarı yuvarlamanın yetmediği sonsuz sayıda boyut olduğunu gösterdik. [Türkçe makale](paper/semimagic-permutation-length-tr.pdf) ispatları, [denetim raporu](reports/uniform-verification.md) doğrulamanın kapsamını içeriyor.

This is an AI-assisted preprint. ChatGPT, Codex and Claude contributed to exploration, formalization, computation and writing. No claim of priority or independent peer review is made.
