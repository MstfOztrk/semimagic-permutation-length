# Semimagic matrices modulo 3

This package contains a proof of Gerry Myerson's bound $\beta(A)\leq\lceil 3n/2\rceil$ and a piecewise bound of $4n/3+O(1)$. Both theorems were checked in Lean 4 with Mathlib. The [proof note](PROOF.md) states the results, explains the construction, and discusses related work. The exact order-four maximum of six is credited to Leep and Myerson (1999).

The question is the third item in [Myerson's MathOverflow answer](https://mathoverflow.net/a/499014). We would welcome feedback on whether the formulation matches the question and whether an earlier reference gives the stronger general bound.

| File or folder | Contents |
| --- | --- |
| [PROOF.md](PROOF.md) | Theorem statements, mathematical proof, and references |
| `SemimagicAudit.lean` | The general piecewise bound, proved as `SemimagicAudit.draft_verified` |
| `SemimagicFour.lean` | Order-four certificate and the full theorem `SemimagicAudit.Four.myerson_verified` |
| `CheckAxioms.lean` | Commands to print the dependencies of both theorems |
| `reports/` | Verification report, build log, literature notes, and computational logs |
| `certificate/` and `experiments/` | Certificate generator and independent test programs |

## Verify the formal proof

Install Git and Lean via elan, then run the following from the extracted folder. `lean-toolchain` selects Lean 4.19.0 and `lake-manifest.json` pins the dependencies.

```sh
lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Tactic Mathlib.Combinatorics.Hall.Basic
lake build +SemimagicFour:olean
lake env lean CheckAxioms.lean
```

The order-four certificate can take several minutes to check. The expected dependencies of both theorems are `propext`, `Classical.choice`, and `Quot.sound`. The recorded build and axiom output is in [reports/portable-build-log.txt](reports/portable-build-log.txt). If memory is limited, change `"6"` to `"2"` in `moreLeanArgs` in `lakefile.toml`.

The included Python certificate generator and the independent Python and C++ experiments are supplementary. Their output is unnecessary for checking the Lean proof. For regeneration, run `python certificate/generate.py SemimagicFour.regenerated.lean`.
