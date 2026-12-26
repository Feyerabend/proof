import Lcore.Proof.Kernel
import Lcore.Proof.Identity
import Common.Language
import Lark.Proof.Descend
import Lark.Proof.CEK
import Lark.Proof.Lists
import Lark.Proof.Quicksort
import Lark.Proof.Theorems
import Lark.Proof.CheckerTests
import Lcore.Proof.Checker
import While.Proof.CheckerTests
import While.Proof.Question
import Lark.Proof.Calls
import Lark.Proof.Question
import While.Proof.CompileTests
import Grow.Proof.Verifier
import Grow.Proof.Threads
import Enkel.Proof.Verifier
import Basal.Proof.Verifier
import Lambda.Proof.Verifier
import Lcore.Cubical.Interval

/-!
# Axiom audit

The build fails if any of the theorems starts to depend on `sorry`, or on axioms other than
those stated here. The three that occur are Lean's usual ones.
-/

/-- info: 'Proof.Kernel.fix_inconsistent' does not depend on any axioms -/
#guard_msgs in #print axioms Proof.Kernel.fix_inconsistent

/-- info: 'Proof.Kernel.trunc_inconsistent' does not depend on any axioms -/
#guard_msgs in #print axioms Proof.Kernel.trunc_inconsistent

/-- info: 'Proof.Kernel.smallV_inconsistent' does not depend on any axioms -/
#guard_msgs in #print axioms Proof.Kernel.smallV_inconsistent

/-- info: 'Proof.Identity.no_univalence' does not depend on any axioms -/
#guard_msgs in #print axioms Proof.Identity.no_univalence

/-- info: 'Proof.Ev.unique' does not depend on any axioms -/
#guard_msgs in #print axioms Proof.Ev.unique

/-- info: 'Proof.Reach.keeps' does not depend on any axioms -/
#guard_msgs in #print axioms Proof.Reach.keeps

/-- info: 'Proof.SemE.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.SemE.inside

/-- info: 'Proof.Simulation.sound' does not depend on any axioms -/
#guard_msgs in #print axioms Proof.Simulation.sound

/-- info: 'Proof.Simulation.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Simulation.complete

/-- info: 'Proof.Predicate.entail_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Predicate.entail_sound

/-- info: 'Proof.Lark.Step.det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Step.det

/-- info: 'Proof.Lark.exists_form_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.exists_form_fails

/-- info: 'Proof.Lark.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.progress

/-- info: 'Proof.Lark.fund' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.fund

/-- info: 'Proof.Lark.safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.safety

/-- info: 'Proof.Lark.int_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.int_sound

/-- info: 'Proof.Lark.State.stuck_iff_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.State.stuck_iff_done

/-- info: 'Proof.Lark.simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.simulation

/-- info: 'Proof.Lark.cek_iff_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.cek_iff_step

/-- info: 'Proof.Lark.cek_int_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.cek_int_sound

/-- info: 'Proof.Lark.loop_never_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.loop_never_halts

/-- info: 'Proof.Lark.Lists.sort_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.sort_sound

/-- info: 'Proof.Lark.Lists.sum_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.sum_sound

/-- info: 'Proof.Lark.Lists.badInsert_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.badInsert_refused

/-- info: 'Proof.Lark.Lists.total_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.total_ok

/-- info: 'Proof.Lark.Lists.strengthen_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.strengthen_refused

/-- info: 'Proof.Lark.Lists.unsorted_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.unsorted_refused

/-- info: 'Proof.Lark.Lists.join_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.join_sound

/-- info: 'Proof.Lark.Lists.forall_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.forall_empty

/-- info: 'Proof.Lark.Lists.join_needs_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.join_needs_upper

/-- info: 'Proof.Lark.Lists.sort_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.sort_perm

/-- info: 'Proof.Lark.Lists.sort_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.sort_halts

/-- info: 'Proof.Lark.Lists.sort_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.sort_correct

/-- info: 'Proof.Lark.Lists.type_not_enough' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Proof.Lark.Lists.type_not_enough

/-- info: 'Proof.Lark.Lists.sum_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.sum_correct

/-- info: 'Proof.Lark.Lists.join_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Lists.join_run

/-- info: 'Proof.Lark.Quicksort.quick_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Quicksort.quick_ok

/-- info: 'Proof.Lark.Quicksort.quick_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Quicksort.quick_correct

/-- info: 'Proof.Lark.Quicksort.quick_eq_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Quicksort.quick_eq_sort

/-- info: 'Proof.Lark.Checker.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Checker.check_sound

/-- info: 'Proof.Lark.Checker.check_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Checker.check_int

/-- info: 'Proof.Lark.CheckerTests.sort_ok'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.CheckerTests.sort_ok'

/-- info: 'Proof.Lark.CheckerTests.quick_ok'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.CheckerTests.quick_ok'

/-- info: 'Proof.Lcore.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.sound

/-- info: 'Proof.Lcore.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.consistent

/-- info: 'Proof.Lcore.nat_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.nat_canonical

/-- info: 'Proof.Lcore.sum_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.sum_canonical

/-- info: 'Proof.Lcore.tt_ne_ff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.tt_ne_ff

/-- info: 'Proof.Lcore.no_type_in_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.no_type_in_type

/-- info: 'Proof.Lcore.no_univalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.no_univalence

/-- info: 'Cubical.IExp.val_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cubical.IExp.val_nf

/-- info: 'Cubical.IExp.eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cubical.IExp.eq_iff

/-- info: 'Cubical.Side.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cubical.Side.le_iff

/-- info: 'Proof.Lark.Checker.checkThms_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Checker.checkThms_ok

/-- info: 'Proof.Lcore.Accepts.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.Accepts.sound

/-- info: 'Proof.Lcore.Accepts.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.Accepts.consistent

/-- info: 'Proof.Lcore.Accepts.consistent'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.Accepts.consistent'

/-- info: 'Proof.Lcore.Accepts.nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.Accepts.nat

/-- info: 'Proof.Lcore.Accepts.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lcore.Accepts.id

/-- info: 'Proof.While.progress' does not depend on any axioms -/
#guard_msgs in #print axioms Proof.While.progress

/-- info: 'Proof.While.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.check_sound

/-- info: 'Proof.While.check_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.check_total

/-- info: 'Proof.While.answered_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.answered_total

/-- info: 'Proof.While.proved_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.proved_total

/-- info: 'Proof.While.Question.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.Question.accepted

/-- info: 'Proof.While.Tests.divide_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.Tests.divide_ok

/-- info: 'Proof.While.compile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.compile_iff

/-- info: 'Proof.While.compile_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.compile_answer

/-- info: 'Proof.While.compile_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.compile_progress

/-- info: 'Proof.While.compiled_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.compiled_sound

/-- info: 'Proof.While.compiled_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.While.compiled_total

/-- info: 'Proof.Lark.Book.theorems_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lark.Book.theorems_true

/-- info: 'Proof.Grow.next_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.next_total

/-- info: 'Proof.Grow.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.fits

/-- info: 'Proof.Grow.verified_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.verified_safe

/-- info: 'Proof.Grow.verified_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.verified_same

/-- info: 'Proof.Grow.verified_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.verified_total

/-- info: 'Proof.Grow.Threads.threads_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.Threads.threads_fits

/-- info: 'Proof.Grow.Threads.threads_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.Threads.threads_total

/-- info: 'Proof.Grow.Threads.resume_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.Threads.resume_returns

/-- info: 'Proof.Grow.Threads.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.Threads.stopped

/-- info: 'Proof.Grow.Threads.turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.Threads.turn

/-- info: 'Proof.Grow.Threads.verified_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Grow.Threads.verified_plain

/-- info: 'Proof.Enkel.compile_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Enkel.compile_forward

/-- info: 'Proof.Enkel.compile_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Enkel.compile_backward

/-- info: 'Proof.Enkel.compile_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Enkel.compile_verified

/-- info: 'Proof.Enkel.enkel_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Enkel.enkel_forward

/-- info: 'Proof.Enkel.enkel_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Enkel.enkel_backward

/-- info: 'Proof.Basal.compile_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Basal.compile_forward

/-- info: 'Proof.Basal.compile_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Basal.compile_backward

/-- info: 'Proof.Basal.trap_why' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Basal.trap_why

/-- info: 'Proof.Basal.compile_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Basal.compile_verified

/-- info: 'Proof.Basal.basal_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Basal.basal_forward

/-- info: 'Proof.Basal.basal_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Basal.basal_backward

/-- info: 'Proof.Lambda.compile_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lambda.compile_forward

/-- info: 'Proof.Lambda.compile_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lambda.compile_backward

/-- info: 'Proof.Lambda.trap_why' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lambda.trap_why

/-- info: 'Proof.Lambda.lambda_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lambda.lambda_safe

/-- info: 'Proof.Lambda.lambda_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lambda.lambda_same

/-- info: 'Proof.Lambda.lambda_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lambda.lambda_total

/-- info: 'Proof.Lambda.lambda_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lambda.lambda_forward

/-- info: 'Proof.Lambda.lambda_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lambda.lambda_backward

/-- info: 'Proof.Lambda.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proof.Lambda.accepted_iff
