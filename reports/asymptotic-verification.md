# Fixed-modulus theorem (v1) · verification report

`SemimagicAsymptotic.main` proves the fixed-modulus limit with one hypothesis, `2 ≤ m`. The lower bound, a finite upper bound sufficient for the limit, and the limit are proved internally. The first edition uses a sharper additive constant in its written proof. See the [separate v2 report](uniform-verification.md) for the uniform bound and even-modulus obstruction.

| Source | Build environment | SHA-256 |
| --- | --- | --- |
| [Canonical proof](../general/SemimagicAsymptotic.lean) | Lean Web, Lean 4.37.0-rc2 with Mathlib | `c47b5aea3aadaf3338b7a72b2a10d545a1dc2f0670a6e9c75f8b2302d6a243ef` |
| [Compatibility proof](../SemimagicAsymptotic419.lean) | Native Windows Lean 4.19.0, Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` | `a438fb226a5674d8253d36407e31d4c1bc3ed4d37fd1b56750d1de10f146898d` |

Both builds completed with zero errors and warnings. The canonical build reported 17 informational axiom checks. The native Windows build repeated all 17; a separate file also imported the result and checked the full theorem signature and axioms. Both local commands returned exit code zero. The kernel listed `propext`, `Classical.choice` and `Quot.sound` for `main`. The sources have no `sorry`, `admit` or custom axiom.

## Reproduce the local check

The root project pins Lean 4.19.0 and the Mathlib revision above. Run from the repository root.

```sh
lake exe cache get Mathlib.Analysis.SpecificLimits.Basic Mathlib.Combinatorics.Hall.Basic Mathlib.Data.ZMod.Basic Mathlib.Tactic
lake env lean -DwarningAsError=true -o SemimagicAsymptotic419.olean SemimagicAsymptotic419.lean
lake env lean -DwarningAsError=true CheckMain419.lean
```

The [log](SemimagicLocalBuild419.log) records the native rebuild. The [diff](Lean419_compatibility.diff) records changes to imports and tactics. The mathematical statements are identical. The canonical 4.37.0-rc2 source was checked in Lean Web; the native rerun used the compatibility proof.

## Türkçe doğrulama özeti

Özgün dosya Lean Web’de 4.37.0-rc2 ile, uyumluluk kopyası ise Windows’ta yerel Lean 4.19.0 ile sıfır hata ve sıfır uyarıyla derlendi. Ayrı bir Lean dosyası `main` imzasını ve aksiyomlarını yeniden kontrol etti. Teoremin tek koşulu `2 ≤ m`. Tabloda her iki dosyanın SHA-256 değeri, bağlantılarda da derleme günlüğü ile uyumluluk farkı bulunuyor.
