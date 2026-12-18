# General-modulus computational supplement

The exact breadth-first search encodes every semimagic matrix by its upper-left block and its common line sum. Each move adds a nonzero scalar multiple of a permutation matrix. Distance from the zero matrix equals the minimum number of terms.

| n | m = 2 | m = 3 | m = 4 | m = 5 |
| --- | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 | 2 |
| 3 | 3 | 4 | 4 | 4 |
| 4 | 4 | 6 | 6 | 7 |

Each exact run visits all m^((n−1)²+1) states. The value at n=4, m=3 was already established by Leep and Myerson, *Marriage, Magic, and Solitaire*, §9. The constructive Python implementation checks that its weighted permutation lists reconstruct the input matrices. The retained run verified 108 seeded matrices across moduli 2, 3, 4, 5, 7 and 11. The mathematical and Lean proofs establish the limit independently of the experiments.

```sh
c++ -O3 -std=c++17 experiments/exact_bfs.cpp -o exact_bfs
./exact_bfs 4 5
python -m pip install numpy scipy
python experiments/general_equitable.py
```

See [exact histograms](exact_bfs.log), [constructive output](general_equitable.log) and the [recorded environment](general-environment.log).

## Second edition

The independent [Python breadth-first search](../uniform/checks.py) enumerated 72,571 states across 19 pairs of parameters. A separate loop in the same script checked the construction cost for every modulus from 2 through 1,000,000. These runs are recorded in [finite-checks.log](../uniform/finite-checks.log). The earlier C++ search above covers a different parameter range.

The [four JSON certificates](../uniform/examples/) reconstruct individual matrices. Their exact lengths follow from the upper certificates together with the lower proofs in [AllEven.lean](../uniform/AllEven.lean). The [log](../uniform/examples/verification.log) includes the corresponding axiom outputs. See [the replay guide](../uniform/README.md) for both tests.
