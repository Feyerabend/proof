# lambda/0

lambda/0 is the language of [chapter 15](https://github.com/Feyerabend/grow/tree/main/ch15-closures) of *Growing a Machine*, a small functional language where a function is a value
like any other. `Lambda/Proof/Language.lean` says what a program does, step by step, without mentioning the machine
(`Grow/`), and has a compiler that gives the same code as the book's `lambda.py`. Each function that a program makes
becomes a block on the heap, with the address of its code and the values of the names it uses from outside. A call
fetches the address from the block and jumps there with `CALLI`.

A program *makes sense* (`Exp.Ok`) if every name it uses is defined. There are no types: a program may add two functions,
and stops there. The machine is *full* when it stops because it has no room for more values, calls or blocks; the
language itself has no such limit.

- `compile_forward`: whatever a program that makes sense does, its code does too on the machine with checks. It prints the
  same, and stops when the program stops and for the same reason, unless the machine is full first. Then it has printed the
  beginning.
- `compile_backward`: whatever the code does, the program does too, so the code never prints anything else.
- `trap_why`: only three things can stop a program too early, a division by zero, a function where there should be a
  number, and a number where there should be a function.

## What the verifier says, and what is true anyway

The verifier refuses `CALLI`, since where it goes is only known when the program runs. For lambda/0 it is known exactly
what that means:

- `accepted_iff`: if a program makes sense and needs at most 256 values, the verifier accepts its code if and only if there
  is no call in the main expression. Calls in the bodies of functions make no difference, since nothing gets to them.

So it refuses every program that uses a function. But the proof of the compiler already says more than the verifier
could:

- `lambda_safe`: the code never fails one of the checks that the verifier is there to make unnecessary.
- `lambda_same`, `lambda_total`: so the machine goes through the same states without those checks as with them, and it is
  always known what it does.
- `lambda_forward`, `lambda_backward`: the first two theorems hold for the machine without checks too.

The verifier looks at one code at a time and trusts nobody. The proof holds for all the code this compiler writes, but
only for that. A machine that is handed a file cannot tell where the code came from, so it still has to check it.

## Running it

```bash
.lake/build/bin/lambdacheck program.lam
.lake/build/bin/lambdacheck -c program.lam program.vm
```

The first runs a program as the language says, without the machine. The second writes its code to a file for
`growcheck` or the machine in C, and says what the verifier thinks of it. Both run code that it refuses with the checks.

The proof begins with the program as a tree. The reader, `Lambda/Check/Reader.lean`, is only tested. It accepts only the
letters a to z in names, in either case, while `lambda.py` accepts others too. `Lambda/run.sh grow` compares with
`lambda.py` and `asm.py`: on the book's programs, 2000 random ones and 2000 with faults put in, both give the same code or
the same message at the same place, and the programs do the same before and after compiling. The verifier in C accepts
exactly those that `accepted_iff` says.

The machine in C reuses the room of blocks that nothing refers to. The model of it does not, so the theorems say nothing
about that part.

## The files

| File | Contents |
|---|---|
| `Proof/Language.lean` | lambda/0, with functions as values: what a program does, and its compiler to the machine |
| `Proof/Compile.lean` | The code of a lambda/0 program prints what the program prints, and stops for the same reason |
| `Proof/Verifier.lean` | Which programs the verifier accepts, and why the others do not need it |
| `Check/Reader.lean` | The reader |
| `Check/Cli.lean` | The program `lambdacheck` |
| `tests.py` | Small programs, and random ones that are compared with the book's compiler |
| `run.sh` | Runs the tests, and with `grow` also compares with the book's code |
