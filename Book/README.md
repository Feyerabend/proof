# Book: a book about the proofs

The book, as [book.pdf](book.pdf) and [book.epub](book.epub), explains why the proofs look as they
do, for readers who can program but have not used Lean. It holds twenty-two chapters:
what tests can and cannot say, a compiler for sums with its whole proof, what all the languages have
in common, what a loop keeps, a checker that is proved right when it says yes, a compiler for loops, a
reader that follows its grammar, a machine with limits, a verifier that lets it leave out its
checks, a language with procedures, whose programs may need more room than the machine has, a
language where a program may jump anywhere, one where functions are values, whose code the verifier
refuses although it is right, threads that take turns, types that promise
something, a machine that runs Lark programs in another way, sorts, where the type does not say
enough, the way from a Lark file to a verdict, theorems written in the Lark file, proofs
that are programs, where a contradiction has no proof, a checker that gives a proof with every
yes, an equality that one can walk along, and what is still trusted when all this is proved. Each has exercises with answers.
Three appendices give the Lean that is needed, all the main theorems in words, and how to run everything.
Last is an index, with page numbers in the PDF and links to the sections in the ePub.

| File | Contents |
|---|---|
| `Names.lean` | Two ways to enter a function, of chapter 1 |
| `Sums.lean` | The language, the machine, the compiler and the proof of chapter 2, with the attempts that fail |
| `SumsAnswers.lean` | Answers to its exercises |
| `Steps.lean` | The language of numbers and the sums in steps, of chapter 3 |
| `StepsAnswers.lean` | Answers to its exercises |
| `Loops.lean` | The rules for loops, and division with a remainder, of chapter 4 |
| `LoopsAnswers.lean` | Answers to its exercises |
| `Follows.lean` | What the checker asks about a program, and how it answers, of chapter 5 |
| `FollowsAnswers.lean` | Answers to its exercises |
| `Jumps.lean` | The code of loops, why step by step fails, and a wrong jump, of chapter 6 |
| `JumpsAnswers.lean` | Answers to its exercises |
| `Reads.lean` | Two grammars for sums, a reader and its proof, and the way from a text to its code, of chapter 7 |
| `ReadsAnswers.lean` | Answers to its exercises |
| `Traps.lean` | Programs as rows of numbers, sums in 32 bits, and the limit of the stack, of chapter 8 |
| `TrapsAnswers.lean` | Answers to its exercises |
| `Trusts.lean` | The machine without its checks, what the verifier says, and why it accepts every sum, of chapter 9 |
| `TrustsAnswers.lean` | Answers to its exercises |
| `Calls.lean` | Programs with procedures, one that ends by the rules but not on the machine, and what the code is good for, of chapter 10 |
| `CallsAnswers.lean` | Answers to its exercises |
| `Leaps.lean` | Programs with `GOTO`, a jump into a loop, a number that is half written, and whose the code is, of chapter 11 |
| `LeapsAnswers.lean` | Answers to its exercises |
| `Closures.lean` | Functions as values and as blocks, and code that is refused although it is right, of chapter 12 |
| `ClosuresAnswers.lean` | Answers to its exercises |
| `Turns.lean` | Coroutines, one that is stopped in the middle, two threads that lose what they count, and a lock, of chapter 13 |
| `TurnsAnswers.lean` | Answers to its exercises |
| `Stuck.lean` | A small language with a check, and the promises in Lark's types, of chapter 14 |
| `StuckAnswers.lean` | Answers to its exercises |
| `Waiting.lean` | The code of chapter 15: Lark's CEK machine, step by step, and what a run costs |
| `WaitingAnswers.lean` | Answers to its exercises |
| `Sorted.lean` | A type for sorted lists, programs that have it and do not sort, and what has to be said besides, of chapter 16 |
| `SortedAnswers.lean` | Answers to its exercises |
| `Verdicts.lean` | What an accepted Lark file is worth, a plan for the patterns of a `match`, and a translation from names to places, of chapter 17 |
| `VerdictsAnswers.lean` | Answers to its exercises |
| `Rewrites.lean` | Chapter 18: a small checker for theorems about lists, the proof that what it accepts is true, and what `larkcheck` says about theorems in Lark files |
| `RewritesAnswers.lean` | Answers to its exercises |
| `Proofs.lean` | A small language of proofs with its checker, why a contradiction has no proof there, and what the checker for lcore says, of chapter 19 |
| `ProofsAnswers.lean` | Answers to its exercises |
| `Receipts.lean` | A checker and a comparison that give a proof with every yes, a searcher that need not be trusted, and what lcore says about the theorems of chapter 18, of chapter 20 |
| `ReceiptsAnswers.lean` | Answers to its exercises |
| `Same.lean` | A theorem moved from one type to another, by hand and by the cubical kernel, which also counts the turns of a walk round the circle, of chapter 21 |
| `SameAnswers.lean` | Answers to its exercises |
| `Counters.lean` | An eighth language, with counters and two instructions, and examples of what a proof can rest on, of chapter 22 |
| `CountersAnswers.lean` | Answers to its exercises, with a compiler to the machine of While |
| `Phrases.lean` | Small examples of definitions, claims and proofs in Lean, of appendix A |
| `programs/` | The While programs of chapters 4 and 5, and the Lark programs of chapters 14, 16, 17 and 18, the files for lcore of chapter 19, those for `lcoreprove` of chapter 20, those for the cubical kernel of chapter 21, and the programs that print squares in appendix C |
| `chapters/` | The text, in LaTeX |
| `book.tex` | The page, the fonts and the commands; the colours, the title page, the table of contents and the five parts (`\inpart`) |
| `build.py` | Puts code from the Lean files into the text, gives it colours, and makes the index. The commands for it are at its top |
| `epub.py`, `epub.*` | Makes the ePub from the same text |
| `run.sh` | Builds both; needs Python 3, tectonic, pandoc and pdftocairo, which comes with poppler |

## The code in the book

The text names a definition or a theorem, and `build.py` fetches it from the Lean file where it stands. The answers from
Lean come from the tests in the same files, which Lean checks at each build. So the book cannot show code that does not go
through, or an answer that Lean does not give. The list of theorems in appendix B must have the same names as `Audit.lean`, and the
output in appendix C comes from running the programs while the book is built. That the text around the code is right is not checked: it has to be read.
