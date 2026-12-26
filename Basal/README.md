# basal/0

basal/0 is the language of [chapter 11](https://github.com/Feyerabend/grow/tree/main/ch11-basal) of *Growing a Machine*, a small Basic with `GOTO` and `GOSUB`.
`Basal/Proof/Language.lean` says what a program does, step by step, without mentioning the machine (`Grow/`), and has
a compiler that gives the same code as the book's `basal.py`. A jump can go anywhere, also into a loop.
`FOR` and `ON` are only other ways to write `WHILE` and `IF`, as in the book.

A program *makes sense* (`Program.Ok`) if the labels it uses exist, its variables have room in memory, and its numbers
have 32 bits. The machine is *full* when it stops because it has no room for more values or calls; the language itself
has no such limit.

- `compile_forward`: whatever a program that makes sense does, its code does too on the machine with checks. It prints the
  same, and stops when the program stops and for the same reason, unless the machine is full first. Then it has printed the
  beginning.
- `compile_backward`: whatever the code does, the program does too, so the code never prints anything else.
- `trap_why`: only two things can stop a program too early, a division by zero and a `RETURN` without a `GOSUB`.

## The rule for the verifier

The verifier wants every instruction to belong to one function, and jumps can break that. A program *fits*
(`Program.Fits`) if

- every place in it belongs either to the main program or to one label that a `GOSUB` calls,
- there is no `RETURN` in the main program, and
- no expression needs more than 256 values on the stack.

So the main program must not run into a subroutine; usually an `END` stands before the first one. The rule is computed.

- `compile_verified`: if a program makes sense and fits, the verifier accepts its code.
- `basal_forward`, `basal_backward`: then the first two theorems hold for the machine without checks too.

The verifier accepts some other programs too. It does not look at code that is never reached, while `Fits` counts the
values of every expression. Of the programs that break the first two rules, the tests have not found any that it accepts.

## Running it

```bash
.lake/build/bin/basalcheck program.bas
.lake/build/bin/basalcheck -c program.bas program.vm
```

The first runs a program as the language says, without the machine. The second writes its code to a file for
`growcheck` or the machine in C, and says whether the program fits. The code of one that does not must be run with the
checks: `growcheck -C program.vm`.

The proof begins with the program as a tree. The reader, `Basal/Check/Reader.lean`, is only tested, and so are `FOR` and
`ON`, which it rewrites. It accepts only the letters a to z in names, in either case, while `basal.py` accepts others
too. `Basal/run.sh grow` compares with `basal.py` and `asm.py`: on the book's programs, 2000 random ones and 2000 with
faults put in, both give the same code or the same message at the same place, and the programs do the same before and
after compiling. The verifier in C accepts exactly those that fit. Programs that do not end within 200000 instructions
are only compared as code.

## The files

| File | Contents |
|---|---|
| `Proof/Language.lean` | basal/0, with jumps and subroutines: what a program does, and its compiler to the machine |
| `Proof/Compile.lean` | The code of a basal/0 program prints what the program prints, and stops for the same reason |
| `Proof/Verifier.lean` | The rule, and that the verifier accepts the code of every program that follows it |
| `Check/Reader.lean` | The reader, which also rewrites `FOR` and `ON` |
| `Check/Cli.lean` | The program `basalcheck` |
| `tests.py` | Small programs, and random ones that are compared with the book's compiler |
| `run.sh` | Runs the tests, and with `grow` also compares with the book's code |
