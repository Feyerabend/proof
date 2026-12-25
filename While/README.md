# While

A While program assigns to integer variables. It is written with a condition on where it starts and
one on where it ends, and each loop has an invariant. A loop may also have a measure, a number that
decreases in every round and never starts one below 0.

- `check_sound`: if the checker accepts a program and it halts, it ends as promised.
- `check_total`: if every loop has a measure, it does halt.
- `answered_sound`, `answered_total`: the same, if the questions that the checker leaves open have been
  answered with yes in some other way.
- `Question.accepted`: a question is true if lcore accepts a proof of the type that is written for it.
- `proved_sound`, `proved_total`: so if every question has such a proof, the program ends as promised.
- `progress`: no program gets stuck.

The checker computes what has to be true, going backwards through the program, and tries each
condition with `entail`. Products are multiplied out first, so that `s = i * (i + 1)` can be an
invariant. `While/Proof/CheckerTests.lean` has a sum, multiplication, division with a remainder, square root,
a loop in a loop and Euclid's algorithm, and faulty variants that are rejected.

The conditions have no quantifiers and no division.

`whilecheck` reads programs from files:

```
requires 0 <= n
ensures 0 <= p

i := 0; p := 1;
while i < n
  invariant 0 <= p
  measure n - i
do
  p := p * (x * x); i := i + 1
end
```

```bash
.lake/build/bin/whilecheck While/tests/right/power.while
.lake/build/bin/whilecheck --run While/tests/right/power.while x=3 n=4
```

`entail` knows nothing about the sign of `x * x`, so it cannot show that this invariant is kept. The
command then writes the question as a theorem `need1` about integers in lcore, and looks for a proof
in `power.prove` beside the program, in the language of `Lcore/Prove/LANGUAGE.md`. Without one the
program is not accepted, and the theorem is printed so that it can be copied and proved. The proof is
checked by the proved checker against the question, whatever the file says that it proves. With
`--lcore` the questions and proofs are written as terms, which the C kernel can check too.

The question is written as text for lcore, but nothing depends on the text being right. `whilecheck`
compares the type that lcore has read with `Question.term`, the type in the theorem above, and says no
if they differ. So when it accepts a program it has a proof in Lean of the promise.

The reader is proved to follow the grammar, which is written as rules in `While/Check/Grammar.lean`:

- `file_iff`: the reader gives a program for a text exactly when the text is a way of writing that program,
  by the rules for characters, tokens and commands. So it turns down only what the rules do not allow.
- `Text.unique`, `Program.unique`: a text is divided into tokens in only one way, and the tokens are a
  way of writing only one program.

The rules themselves have to be read to see that they say what is meant.

## On the stack machine

`Com.compile` translates a While program into code for the machine in `While/Proof/Stack.lean`, which has a
stack of integers and jumps to positions in the code.

- `compile_iff`: the program ends in a store exactly when its code does.
- `compile_progress`: the code never gets stuck, also when the program runs for ever.
- `compiled_sound`, `compiled_total`: what is shown about a program holds for its code.

```bash
.lake/build/bin/whilecheck --code While/tests/right/power.while
.lake/build/bin/whilecheck --machine While/tests/right/power.while x=3 n=4
```

The first writes the code and the second runs it. The proof is about the code as a value in Lean, not
about the text that `--code` writes. `While/run.sh` runs that text with a small interpreter in awk.

## The files

| File | Contents |
|---|---|
| `Proof/Language.lean` | A language with assignment and loops, and its steps |
| `Proof/Checker.lean` | A checker for While programs with conditions at the start and end. What it accepts is proved to keep them |
| `Proof/CheckerTests.lean` | While programs that the checker accepts, and faulty ones that it rejects |
| `Proof/Question.lean` | A question about a While program as a type in lcore. If lcore accepts a proof of it, the question is true |
| `Proof/Stack.lean` | A stack machine, and its steps |
| `Proof/Compile.lean` | A compiler from While to the stack machine, with a proof that the code does what the program does |
| `Proof/CompileTests.lean` | The While programs again, run on the machine, and machines that are stuck |
| `Check/Grammar.lean` | The grammar of While as rules, from characters to programs |
| `Check/Reader.lean` | The reader |
| `Check/GrammarProof.lean` | The reader for While files gives a program exactly when the grammar allows it |
| `Check/Lcore.lean` | Writes the questions that are left for lcore, and lets it judge the proofs |
| `Check/Cli.lean` | The program `whilecheck` |
| `tests/` | Programs that are right, wrong and cannot be read |
| `run.sh` | Runs `whilecheck` on all of them |
