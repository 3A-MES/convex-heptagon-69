import ES7.GUnsat
import ES7.Terminal
import ES7.EncodeF3
import ES7.EncodeF4
import ES7.EncodeF5
import ES7.EncodeF6
import ES7.EncodeF7
import ES7.EncodeF8
import ES7.EncodeF9
import ES7.EncodeF10
import ES7.EncodeF11
import ES7.F6
import ES7.F7
import ES7.F8
import ES7.F9
import ES7.F10
import ES7.F11
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! `ES7.EncodeF6` to `ES7.EncodeF11` import only `F6.Input` to `F11.Input`. The refutations
`F6.unsat` to `F11.unsat` are at the end of each chain of shards, in `ES7.F6` to `ES7.F11`. -/

/-! Optional binding to the original large proof plans. Only the positive-k
refutations remain parameters. There is no dependency on EncodeJ. -/
namespace ES7

theorem Frame.Witnesses.contactG_of_24 {S : Finset Point} {F : Frame S} {K R : Finset ℝ}
    (w : F.Witnesses K R) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (sz : R.card = 24) :
    ∃ k h : ℕ, 0 ≤ k ∧ k ≤ 18 ∧ max 1 (23 - k - 20) ≤ h ∧ h ≤ min 11 (23 - k - 4) ∧
      ∃ D : ContactG k h, D.S = S ∧ HEq D.F F ∧ D.K = K ∧ D.R = R :=
  w.contactG gp avoid (terminal_bound F gp avoid) sz

theorem convex_seven_of_G (refs : RefutationsG) (S : Finset (ℝ × ℝ))
    (size : 71 ≤ S.card) (gp : GeneralPosition S) : HasHeptagon S :=
  seven_of_G_reduction terminal_bound
    (excludeF_of_nine
      (fun D => F3.unsat (F3.meaning D) (F3.satisfies D))
      (fun D => F4.unsat (F4.meaning D) (F4.satisfies D))
      (fun D => F5.unsat (F5.meaning D) (F5.satisfies D))
      (fun D => F6.unsat (F6.meaning D) (F6.satisfies D))
      (fun D => F7.unsat (F7.meaning D) (F7.satisfies D))
      (fun D => F8.unsat (F8.meaning D) (F8.satisfies D))
      (fun D => F9.unsat (F9.meaning D) (F9.satisfies D))
      (fun D => F10.unsat (F10.meaning D) (F10.satisfies D))
      (fun D => F11.unsat (F11.meaning D) (F11.satisfies D)))
    refs S size gp

theorem convex_seven_of_G_unsat (u : CasesG GenG.Unsat) (S : Finset (ℝ × ℝ))
    (size : 71 ≤ S.card) (gp : GeneralPosition S) : HasHeptagon S :=
  convex_seven_of_G (refutationsG_of_unsat u) S size gp

end ES7

#check @ES7.convex_seven_of_G_unsat
#print axioms ES7.convex_seven_of_G_unsat
#check @ES7.convex_seven_of_G
#print axioms ES7.Frame.Witnesses.contactG_of_24
#print axioms ES7.convex_seven_of_G

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ES7.Frame.Witnesses.contactG_of_24, ``ES7.convex_seven_of_G,
      ``ES7.convex_seven_of_G_unsat] do
    let uses ← collectAxioms name
    unless uses.all (allowed.contains ·) do
      throwError "Unexpected dependency for {name} {uses}"
