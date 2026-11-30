# Check the counterexamples

From the artifact directory, run `python3 verify.py`. It requires only Python's standard library and exits successfully after checking exact rule iteration.

From the repository's `formal` directory, run the following with its pinned Lean toolchain and Mathlib dependencies installed.

```sh
lake env lean ../submissions/solutions/FORM-21168/artifacts/aghilliotti-primitive-tensor-counterexamples/PrimitiveTensor.lean
```

Lean proves the support rules for both examples, the degrees of the complete sparse gap family, the irreducibility and persistent singleton cycle of the dimension-three tensor, and the requirement that at least two singleton starting points fail in any irreducible counterexample.
