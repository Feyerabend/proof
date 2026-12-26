# The machine of *Growing a Machine*

`Grow/Proof/Machine.lean` is a model of the machine of [the book](https://github.com/Feyerabend/grow), in version 4 of its specification, instructions 0 to
31: 32-bit numbers, jumps, calls with frames, memory, a heap and traps. The machine comes in two forms. One
makes every check. The other leaves out those that `ch21-verify` leaves out for a program that its verifier has
accepted, and has no next step where the C code would read or write outside its arrays.

`Grow/Proof/Verifier.lean` is that verifier. It follows every path through a program once and counts the
values that a call has on the stack. For a program that it accepts:

- `verified_safe`: with the checks, only the traps that the verifier leaves can occur: a full stack, too
  many nested calls, no room on the heap, and those that depend on a value, such as division by zero, an
  index outside a block, or a number where there should be a reference.
- `verified_same`: after any number of steps, the machine without the checks is in the same state as the
  one with them, and has printed the same.
- `verified_total`: without the checks there is always a next step until the machine stops.

`fits` says that every number stays within 32 bits, and that every reference is to a block that exists, for
any program. The verifier refuses every program that comes to a `CALLI`, as the one in the book does, since
the address is not known beforehand. Such a program runs with the checks.

The specification leaves the size of the heap to each machine. In the model, `room` answers whether there
is room for a block, from the state of the machine, and the theorems hold whatever it answers. Garbage
collection is not modelled: a block that cannot be reached stays where it is. `growcheck` uses the rule of
the copying collector in `vm.c`: a block fits if it does so together with those that can be reached. For the
collector that marks and sweeps, it also matters where the free places are, which the model does not say.

```bash
.lake/build/bin/growcheck program.vm
```

This verifies a program file and runs it, without the checks if it is accepted. `-C` always makes the
checks, `-V` refuses to run a program that is not accepted, and `-n` before many files only says what the
verifier answers.

The proof is about the model, not about `vm.c`. `Grow/run.sh grow` compares them: both forms pass
the book's test suite, and on 2000 random programs the two verifiers give the same answer and the same
reason at the same address, and the machines the same output, except for the few programs that do not end
within a million steps, which are left out.

## Coroutines and threads

`Grow/Proof/Threads.lean` puts instructions 32 to 37 of chapters 16 and 17 on top: `CORO`, `RESUME`, `YIELD`,
`COSTATE`, `SLICE` and `TAS`. A coroutine keeps its stack and frames in blocks on the heap, which the program can
change like any others. So the theorems have to hold for programs that do, and they hold for every program:

- `threads_total`: there is always a next step until the machine stops.
- `threads_fits`: every number stays within 32 bits, and every reference is to a block that exists.
- `resume_returns`: a coroutine does not touch the stack of its caller. When it comes back, that stack is as
  it was, with one value more, and the caller goes on after its `RESUME`.
- `stopped`: when a turn is over, what is saved is exactly what the coroutine had, so it can go on from there.
- `turn`: with a time slice of `n`, a coroutine is stopped after at most `n` instructions, even if it never yields,
  unless it resumes another or changes the slice, which begins a new turn.
- `verified_plain`: a program that the verifier accepts does the same as on the machine without coroutines.

That a set of threads together do what was meant, such as never being in the same critical section, is not
proved here; it depends on the program. The verifier refuses the new instructions, as the book's does.

A program can change the block that a coroutine is saved in. When it is resumed, the locals of each saved
call must begin no higher than those of the call it has made, or the model traps with *not a coroutine*, as
`vm.c` does. Without that check the stack could end below the locals after `RET`, and `DROP` go on past its end.
The printed book lacks it; see `ERRATA.md` in the book's repository.

```bash
.lake/build/bin/growcheck -T program.vm
```

This runs a program on the machine with threads. `Grow/run.sh threads` passes the test suite of
chapter 17, and compares 2000 random programs with the C code.

## The files

| File | Contents |
|---|---|
| `Proof/Machine.lean` | The machine of *Growing a Machine*: calls, 32-bit numbers, a heap and traps, with its checks and without them |
| `Proof/Verifier.lean` | The verifier for its programs. What it accepts is proved to do the same without the checks |
| `Proof/Threads.lean` | Coroutines and threads for the same machine: a coroutine leaves the stack of its caller alone, and goes on where it was |
| `Check/File.lean` | Reads program files, and writes them |
| `Check/Cli.lean` | The program `growcheck` |
| `tests.py` | Small programs, and random ones that are compared with the machine in C |
| `run.sh` | Runs the tests, and with `grow` or `threads` also compares with the book's code |
