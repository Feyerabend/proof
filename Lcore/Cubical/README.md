# The cubical kernel

A kernel written in Lean, where an equality `Path A a b` is a function from an interval, written `<i> e`,
and `p @ r` reads the path at the point `r`. With `transp`, `hcomp` and `Glue`, what was an axiom
becomes a definition:

```
funext = \A B f g h. <i> \x. h x @ i
ua     = \A B e. <i> Glue B [~i → (A, e), i → (B, idEquiv B)]
```

The circle has the point `base` and the loop `loop i`. `Id A x y` is the equality of lcore, and
`J` on `refl` computes to its starting value.

These files are in `tests/`, and `run.sh` checks them:

| File | Contents |
|---|---|
| `equivalence.cub` | 11 definitions that the others build on, such as `isoToEquiv` |
| `demo.cub` | 73 definitions, among them `funext`, `ua`, `ua_beta`, `true_false`, `add_comm`, and `encode`, which counts the turns of a loop |
| `hott.cub` | 78 definitions: the theorems of `../hott/hott.lcore`, without axioms |
| `rules.cub` | The computation rules set against the formulas in the literature, at arbitrary types |
| `false.txt`, `hott-false.txt` | 195 and 13 false theorems, all of which must fail with a type error |

With `--sides`, the kernel also compares every result with its sides and checks its own normal
forms again. For `hott.cub` this takes too long: it has been done for the first 54 definitions,
which do not include the four theorems above.

**Limits:**

- Full univalence, that `ua` is itself an equivalence, is not proved.
- `glue` needs a known type: write `(glue … : T)` where it is not clear from the context.
- `unglue g` is not accepted on a side where the Glue type has already become `T`. Write
  `fst e g` there.
- It is proved that interval expressions (`IExp.eq_iff`) and sides (`Side.le_iff`) are compared
  correctly. The rest of the kernel is an ordinary program: that it accepts only valid proofs is
  tested, not proved. When its rules were changed one at a time, the tests noticed 190 of 205
  changes.

The rules follow Cohen, Coquand, Huber and Mörtberg, *Cubical Type Theory*, and Coquand, Huber
and Mörtberg, *On Higher Inductive Types in Cubical Type Theory*.
