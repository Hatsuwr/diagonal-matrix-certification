# Checks for Minimax risk for low-rank matrix certification under a diagonal response requirement

Run in this folder with Python 3.12, NumPy 2.2.6 and SciPy 1.17.0. Use an environment in which the packages are visible to isolated Python. Each script can also be run separately. Keep assertions enabled.

    python -B run.py
    python -I -B interval-covers.py

The first command runs the full local suite in a temporary copy and prints the results. The second runs the focused check described next. [Recorded output](results.txt) gives a reference run. Floating-point diagnostics, numerical search counts and formatting can vary by platform.

The interval check enumerates 504 symmetric systems on a five-point grid and tests the common-rotation estimate on three-vertex paths. A separate comparison solves 240 finite games by linear programming and compares them with the interval formula. These are finite tests, including systems with unreachable points.

The rank-two check makes 2,156 exact comparisons between rational planar overlaps and the cone test. It also tests the transport estimate on weighted paths and the construction on 51 paths with attached leaves. The path checks use floating point.

The small-entry checks compare 5,040 real and complex numerical top sums to chain bounds, test 891 complete-graph equality cases and use rational arithmetic for the block normalization and two failures of rank-capped loading.

The path calculation enumerates integral chain paths, color witnesses and spectral allocations for a known block. The remaining tests cover Example 9, unequal diagonals, the uniform detector and the two-coordinate formulas. The radial example bounds a finite calculation with the parameters printed in the output. These are finite witnesses and consistency tests.

A passing run checks the stated examples. The general results rely on the arguments in the paper.

## Additional checks

[finite-actions.py](finite-actions.py)

Compares arc weights on finite grids by linear programming and checks the support budgets 14, 15 and 39 by rational arithmetic.

[optimal-phases.py](optimal-phases.py)

Tests closed arcs on rational grids and evaluates complex rank-one outputs using exact quadratic arithmetic. These tests exercise both cases for the weight and the tie. The general classification uses the dual equality argument.


## [A sharp interval under correct issuance](window.py)

Check the combinatorics of observing whole columns followed by entries at all orders from two through seven. Test the joint-service clique, the exact inverse cost formula and the conditional probability bound for two different nonzero pairs. The same program accompanies the two statements. It does not establish the trace-norm or measurability arguments.
