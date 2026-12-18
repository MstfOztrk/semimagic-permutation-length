# Replaying the uniform bounds

Use this directory as a separate Lean project. The older general proof at the repository root shares names with the definitions here. Do not import both into a single module.

## Build

Lean 4.19.0 and Mathlib v4.19.0 are specified by [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). With elan, Git and Bash on Linux, run from the **repository root** in a fresh checkout.

```bash
cd uniform
lake update
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' *.lean | sort -u)
lake env bash replay.sh
lake env bash -c 'export LEAN_PATH="$PWD:$LEAN_PATH" && lean -DwarningAsError=true Examples.lean'
```

The [recorded clean build](Semimagic52-build.log) used `bash replay.sh` with the Lean binary on PATH and prebuilt Mathlib and its dependencies on LEAN_PATH. The Lake bootstrap above is a suggested way to prepare that environment. The 14 modules are built in dependency order. [Examples.lean](Examples.lean) is an additional target with [separate evidence](examples/verification.log).

## Reading the proof

| Question | Lean files and declarations |
| --- | --- |
| What does length mean? | [CoreSM](CoreSM.lean) defines SemiMagic, Representable, UniformBound and B. [AuditSM](AuditSM.lean) prints the definitions and theorem signatures. |
| Why can the label counts be rounded? | [Round](Round.lean) proves Rounding.rounded. [Pairs](Pairs.lean) applies it in pieces and assembles permutations. |
| How are integer errors corrected? | [Signed](Signed.lean), [Weights](Weights.lean), [Carry](Carry.lean) and [Digit](Digit.lean) prove the signed and centered digit bounds. [Radix](Radix.lean) proves the choice of bases and total cost. |
| What is the final upper bound? | [UniformSM](UniformSM.lean) proves uniform_rep, uniform_bound and uniform_B. |
| What prevents rounding to the nearest upper integer? | [AllEven](AllEven.lean) treats odd multipliers. [Multiples](Multiples.lean) proves integral_obstruction. |
| Where are both inequalities combined? | [LowerSM](LowerSM.lean) proves attained, lower_B, sandwich and even_gap. |
| What if the modulus varies? | [MovingSM](MovingSM.lean) proves moving, second_order and tends_two with denominators cleared. |

## Independent computations

```bash
# Run from uniform/ with Python 3 and assertions enabled.
python3 checks.py
python3 examples/check.py
```

The [finite checks](finite-checks.log) include exact breadth-first searches and a separate arithmetic scan. The [four certificates](examples/) are JSON lists of coefficient and zero-based permutation pairs. Only their optional [search program](examples/sixfour.py) needs NumPy and SciPy. Run it in a temporary working directory because it writes JSON files. Infeasibility under a restricted search is never used for a lower bound. The formal proofs have no Python or solver dependency.
