# Revisions

## 18 December 2026 · v2

- The [English](paper/semimagic-permutation-length-en.pdf) and [Turkish](paper/semimagic-permutation-length-tr.pdf) papers now give an explicit error of at most $52m$ above the leading term. The proof uses joint rounding and two centered digits.
- A last-column argument improves the lower estimate and applies even for $n<m$.
- Added a formal obstruction for every even modulus at least four, four exact individual witnesses and estimates for growing moduli.
- The [uniform project](uniform/) includes Lean sources, replay logs and independent test programs. The PDFs can be regenerated from their Markdown files using `python3 paper/render.py` with Matplotlib and ReportLab.

## 6 December 2026 · v1

The [first edition](https://github.com/MstfOztrk/semimagic-permutation-length/tree/a954850fea6d870bb708b9d26279303ad5613295/paper) includes equitable coloring, an alternative quadratic error estimate, a binary decomposition, exact small orders and the large-modulus result at fixed order. The [formal limit](general/SemimagicAsymptotic.lean) and [compatibility source](SemimagicAsymptotic419.lean) remain available at the original paths.

## Earlier ternary project

The root Lake project retains the [modulo-three proof and order-four certificate](PROOF.md).
