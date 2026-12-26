# enkel/0

enkel/0 is the language of [chapter 10](https://github.com/Feyerabend/grow/tree/main/ch10-enkel) of *Growing a Machine*, in the family of PL/0 and Pascal. `Enkel/Proof/Language.lean` says
what a program does, step by step, without mentioning the machine
(`Grow/`), and has a compiler that gives the same code as the
book's `enkel.py`.

A program *makes sense* (`Program.Ok`) if it uses only local variables and procedures that exist, with the right number
of arguments. It *fits* (`Program.Fits`) if no call needs more than 256 values on the stack. Both are computed. The
machine is *full* when it stops because it has no room for more values or calls; the language itself has no such limit.

- `compile_verified`: if a program makes sense and fits, the verifier accepts its code.
- `enkel_forward`: whatever such a program does, its code does too without the checks. It prints the same, and stops when
  the program stops and for the same reason, unless the machine is full first. Then it has printed the beginning.
- `enkel_backward`: whatever the code does, the program does too, so the code never prints anything else.
- `compile_forward`, `compile_backward`: the same with the checks, also for programs that do not fit.

As in the book, an index is not checked against the size of its array: `A.i` is what is at the address that comes out.

```bash
.lake/build/bin/enkelcheck program.p
.lake/build/bin/enkelcheck -c program.p program.vm
```

The first runs a program as the language says, without the machine. The second writes its code to a file for
`growcheck` or the machine in C, and says whether the theorems hold for it.

The proof begins with the program as a tree. The reader, `Enkel/Check/Reader.lean`, is only tested. It accepts only
the letters a to z in names, in either case, while `enkel.py` accepts others too. `Enkel/run.sh grow` compares with
`enkel.py` and `asm.py`: on the book's programs, 2000 random ones and 2000 with faults put in, both give the same code or the
same message at the same place, and the programs do the same before and after compiling. Those that do not end within
200000 instructions are only compared as code.

## The files

| File | Contents |
|---|---|
| `Proof/Language.lean` | enkel/0, with procedures, arrays and loops: what a program does, and its compiler to the machine |
| `Proof/Compile.lean` | The code of an enkel/0 program prints what the program prints, and stops for the same reason |
| `Proof/Verifier.lean` | The verifier accepts the code of every program whose calls have room for their values |
| `Check/Reader.lean` | The reader |
| `Check/Cli.lean` | The program `enkelcheck` |
| `tests.py` | Small programs, and random ones that are compared with the book's compiler |
| `run.sh` | Runs the tests, and with `grow` also compares with the book's code |
