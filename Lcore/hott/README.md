# Univalence and the circle as axioms

`core/` is a copy of lcore, written in C, where `ua` works at every level, `uabeta` says that transport along `ua e` is the
function in `e`, and `S1ind` with `S1indloop` gives the circle a dependent eliminator.
`hott.lcore` proves:

- `typenotset`: `Type` is not a set.
- `loopsAreZ`: `Id S1 base base` is equal to the integers.
- `hom`: composing loops is adding integers.
- `loopne`: `loop` is not equal to `refl`.

The rules for `loop` and `ua` are axioms: equalities to transport along, not computation steps.
That they are not contradictory follows from known models of HoTT, not from any proof here.
`checks.txt` has 13 false theorems that the kernel must reject.
