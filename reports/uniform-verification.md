# Uniform bounds · verification record

18 December 2026 · [Current preprint](../paper/semimagic-permutation-length-en.md) · [Lean replay](../uniform/README.md)

The [clean run](../uniform/Semimagic52-build.log) built fourteen modules with Lean 4.19.0 on Linux and Mathlib v4.19.0. Each module exited 0 with warnings treated as errors. All twenty printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The build log ends with the SHA-256 digests of the exact files used. [The separate example run](../uniform/examples/verification.log) checks four explicit witnesses and records its own source hashes.

## Correspondence with the paper

* `uniform_rep` produces a representation of every semimagic matrix with $mr\le 2(m-1)n+52m^2$. The companion `uniform_bound` provides a witness for the set of allowed bounds. Thus the infimum defining $B$ is taken over a nonempty set. The theorem `attained` proves that $B$ is itself sufficient.
* `lower_B` gives $(2n-1)k\le(k+1)B_m(n)$ for every natural $k<\min(m,n)$. Substitute $k=\min(m,n)-1$ for Theorem 1. The named theorem `sandwich` combines the bounds for $n\geq m$.
* `even_gap` is Theorem 2. The four `exact_length` declarations in [Examples](../uniform/Examples.lean) concern individual matrices.
* [MovingSM](../uniform/MovingSM.lean) uses eventual inequalities for each natural precision parameter $q$. For example, `tends_two` says that eventually $|qB-2qn|\le n$. Taking $q>0$ gives the usual tolerance $1/q$. The fixed-modulus proof [from the first version](asymptotic-verification.md) separately states a real-valued limit.

The Lean definition allows zero coefficients and repeated permutations. Removing zeros and merging repetitions preserves the minimum. This explains the connection to distinct support. The new results use the recorded Linux build. The Windows and Lean Web logs in the earlier report concern the first version only.

## Türkçe

14 modüllük derlemenin kaynak özetleri ile dört örneğin ayrı denetim kaydı depodaki dosyalarla karşılaştırıldı. Genel sonuçlar için [Lean günlüğü](../uniform/Semimagic52-build.log), tek tek matrisler için [örnek günlüğü](../uniform/examples/verification.log) kullanılmalıdır. Önceki Windows ve çevrimiçi derlemeler sabit mod ispatına aittir. Yeni limit ifadelerinde paydalar temizlenmiştir. Her pozitif tam sayı $q$ için hata yeterince büyük boyutlarda en fazla $1/q$ olur.
