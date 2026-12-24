import ES7.ContactG

/-! The 142 positive-k obligations. Both directions of CasesG.iff_forall
are proved, so no additional case (or missing case) is silently accepted. -/

namespace ES7

/-- Each field is a separate proof obligation. P may refer to a real contact
or to the inputs of a concrete proof plan. The zero case belongs to Uyar. -/
structure CasesG (P : ℕ → ℕ → Prop) : Prop where
  g01_02 : P 1 2
  g01_03 : P 1 3
  g01_04 : P 1 4
  g01_05 : P 1 5
  g01_06 : P 1 6
  g01_07 : P 1 7
  g01_08 : P 1 8
  g01_09 : P 1 9
  g01_10 : P 1 10
  g01_11 : P 1 11
  g02_01 : P 2 1
  g02_02 : P 2 2
  g02_03 : P 2 3
  g02_04 : P 2 4
  g02_05 : P 2 5
  g02_06 : P 2 6
  g02_07 : P 2 7
  g02_08 : P 2 8
  g02_09 : P 2 9
  g02_10 : P 2 10
  g02_11 : P 2 11
  g03_01 : P 3 1
  g03_02 : P 3 2
  g03_03 : P 3 3
  g03_04 : P 3 4
  g03_05 : P 3 5
  g03_06 : P 3 6
  g03_07 : P 3 7
  g03_08 : P 3 8
  g03_09 : P 3 9
  g03_10 : P 3 10
  g03_11 : P 3 11
  g04_01 : P 4 1
  g04_02 : P 4 2
  g04_03 : P 4 3
  g04_04 : P 4 4
  g04_05 : P 4 5
  g04_06 : P 4 6
  g04_07 : P 4 7
  g04_08 : P 4 8
  g04_09 : P 4 9
  g04_10 : P 4 10
  g04_11 : P 4 11
  g05_01 : P 5 1
  g05_02 : P 5 2
  g05_03 : P 5 3
  g05_04 : P 5 4
  g05_05 : P 5 5
  g05_06 : P 5 6
  g05_07 : P 5 7
  g05_08 : P 5 8
  g05_09 : P 5 9
  g05_10 : P 5 10
  g05_11 : P 5 11
  g06_01 : P 6 1
  g06_02 : P 6 2
  g06_03 : P 6 3
  g06_04 : P 6 4
  g06_05 : P 6 5
  g06_06 : P 6 6
  g06_07 : P 6 7
  g06_08 : P 6 8
  g06_09 : P 6 9
  g06_10 : P 6 10
  g06_11 : P 6 11
  g07_01 : P 7 1
  g07_02 : P 7 2
  g07_03 : P 7 3
  g07_04 : P 7 4
  g07_05 : P 7 5
  g07_06 : P 7 6
  g07_07 : P 7 7
  g07_08 : P 7 8
  g07_09 : P 7 9
  g07_10 : P 7 10
  g07_11 : P 7 11
  g08_01 : P 8 1
  g08_02 : P 8 2
  g08_03 : P 8 3
  g08_04 : P 8 4
  g08_05 : P 8 5
  g08_06 : P 8 6
  g08_07 : P 8 7
  g08_08 : P 8 8
  g08_09 : P 8 9
  g08_10 : P 8 10
  g08_11 : P 8 11
  g09_01 : P 9 1
  g09_02 : P 9 2
  g09_03 : P 9 3
  g09_04 : P 9 4
  g09_05 : P 9 5
  g09_06 : P 9 6
  g09_07 : P 9 7
  g09_08 : P 9 8
  g09_09 : P 9 9
  g09_10 : P 9 10
  g10_01 : P 10 1
  g10_02 : P 10 2
  g10_03 : P 10 3
  g10_04 : P 10 4
  g10_05 : P 10 5
  g10_06 : P 10 6
  g10_07 : P 10 7
  g10_08 : P 10 8
  g10_09 : P 10 9
  g11_01 : P 11 1
  g11_02 : P 11 2
  g11_03 : P 11 3
  g11_04 : P 11 4
  g11_05 : P 11 5
  g11_06 : P 11 6
  g11_07 : P 11 7
  g11_08 : P 11 8
  g12_01 : P 12 1
  g12_02 : P 12 2
  g12_03 : P 12 3
  g12_04 : P 12 4
  g12_05 : P 12 5
  g12_06 : P 12 6
  g12_07 : P 12 7
  g13_01 : P 13 1
  g13_02 : P 13 2
  g13_03 : P 13 3
  g13_04 : P 13 4
  g13_05 : P 13 5
  g13_06 : P 13 6
  g14_01 : P 14 1
  g14_02 : P 14 2
  g14_03 : P 14 3
  g14_04 : P 14 4
  g14_05 : P 14 5
  g15_01 : P 15 1
  g15_02 : P 15 2
  g15_03 : P 15 3
  g15_04 : P 15 4
  g16_01 : P 16 1
  g16_02 : P 16 2
  g16_03 : P 16 3
  g17_01 : P 17 1
  g17_02 : P 17 2
  g18_01 : P 18 1

namespace CasesG
variable {P : ℕ → ℕ → Prop}

set_option maxHeartbeats 2400000 in
theorem get (C : CasesG P) (k h : ℕ) (pos : 0 < k) (valid : AdmissibleG k h) :
    P k h := by
  unfold AdmissibleG at valid
  have choices : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have choices : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g01_02
    · exact C.g01_03
    · exact C.g01_04
    · exact C.g01_05
    · exact C.g01_06
    · exact C.g01_07
    · exact C.g01_08
    · exact C.g01_09
    · exact C.g01_10
    · exact C.g01_11
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g02_01
    · exact C.g02_02
    · exact C.g02_03
    · exact C.g02_04
    · exact C.g02_05
    · exact C.g02_06
    · exact C.g02_07
    · exact C.g02_08
    · exact C.g02_09
    · exact C.g02_10
    · exact C.g02_11
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g03_01
    · exact C.g03_02
    · exact C.g03_03
    · exact C.g03_04
    · exact C.g03_05
    · exact C.g03_06
    · exact C.g03_07
    · exact C.g03_08
    · exact C.g03_09
    · exact C.g03_10
    · exact C.g03_11
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g04_01
    · exact C.g04_02
    · exact C.g04_03
    · exact C.g04_04
    · exact C.g04_05
    · exact C.g04_06
    · exact C.g04_07
    · exact C.g04_08
    · exact C.g04_09
    · exact C.g04_10
    · exact C.g04_11
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g05_01
    · exact C.g05_02
    · exact C.g05_03
    · exact C.g05_04
    · exact C.g05_05
    · exact C.g05_06
    · exact C.g05_07
    · exact C.g05_08
    · exact C.g05_09
    · exact C.g05_10
    · exact C.g05_11
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g06_01
    · exact C.g06_02
    · exact C.g06_03
    · exact C.g06_04
    · exact C.g06_05
    · exact C.g06_06
    · exact C.g06_07
    · exact C.g06_08
    · exact C.g06_09
    · exact C.g06_10
    · exact C.g06_11
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g07_01
    · exact C.g07_02
    · exact C.g07_03
    · exact C.g07_04
    · exact C.g07_05
    · exact C.g07_06
    · exact C.g07_07
    · exact C.g07_08
    · exact C.g07_09
    · exact C.g07_10
    · exact C.g07_11
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g08_01
    · exact C.g08_02
    · exact C.g08_03
    · exact C.g08_04
    · exact C.g08_05
    · exact C.g08_06
    · exact C.g08_07
    · exact C.g08_08
    · exact C.g08_09
    · exact C.g08_10
    · exact C.g08_11
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g09_01
    · exact C.g09_02
    · exact C.g09_03
    · exact C.g09_04
    · exact C.g09_05
    · exact C.g09_06
    · exact C.g09_07
    · exact C.g09_08
    · exact C.g09_09
    · exact C.g09_10
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g10_01
    · exact C.g10_02
    · exact C.g10_03
    · exact C.g10_04
    · exact C.g10_05
    · exact C.g10_06
    · exact C.g10_07
    · exact C.g10_08
    · exact C.g10_09
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g11_01
    · exact C.g11_02
    · exact C.g11_03
    · exact C.g11_04
    · exact C.g11_05
    · exact C.g11_06
    · exact C.g11_07
    · exact C.g11_08
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g12_01
    · exact C.g12_02
    · exact C.g12_03
    · exact C.g12_04
    · exact C.g12_05
    · exact C.g12_06
    · exact C.g12_07
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.g13_01
    · exact C.g13_02
    · exact C.g13_03
    · exact C.g13_04
    · exact C.g13_05
    · exact C.g13_06
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl
    · exact C.g14_01
    · exact C.g14_02
    · exact C.g14_03
    · exact C.g14_04
    · exact C.g14_05
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases choices with rfl | rfl | rfl | rfl
    · exact C.g15_01
    · exact C.g15_02
    · exact C.g15_03
    · exact C.g15_04
  · have choices : h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases choices with rfl | rfl | rfl
    · exact C.g16_01
    · exact C.g16_02
    · exact C.g16_03
  · have choices : h = 1 ∨ h = 2 := by omega
    rcases choices with rfl | rfl
    · exact C.g17_01
    · exact C.g17_02
  · have choices : h = 1 := by omega
    rcases choices with rfl
    · exact C.g18_01

set_option maxHeartbeats 1600000 in
theorem iff_forall : CasesG P ↔ ∀ k h, 0 < k → AdmissibleG k h → P k h := by
  refine ⟨fun C => C.get,fun f => ?_⟩
  constructor
  all_goals exact f _ _ (by decide) (by unfold AdmissibleG; decide)

/-- Count the closed intervals by their inclusive endpoints. -/
theorem count :
    ((List.range 18).map fun i =>
      let c := 23 - (i+1)
      min 11 (c-4) + 1 - max 1 (c-20)).sum = 142 := by decide

end CasesG

/-- A semantic refutation for every allowed contact with k positive. -/
abbrev RefutationsG : Prop := CasesG (fun k h => ContactG k h → False)

/-- To use actual UNSAT proofs one must also prove that each contact supplies
a valuation of those same inputs. Neither fact is postulated here. -/
theorem refutationsG_of_inputs {α : Type} (input : ℕ → ℕ → (α → Prop) → Prop)
    (realise : ∀ k h, 0 < k → AdmissibleG k h → ContactG k h → ∃ v, input k h v)
    (unsat : CasesG (fun k h => ∀ v, ¬ input k h v)) : RefutationsG := by
  apply CasesG.iff_forall.mpr
  intro k h pos valid D
  obtain ⟨v,hv⟩ := realise k h pos valid D
  exact unsat.get k h pos valid v hv

/-- With the positive cases discharged, the original contact in the range
3 through 11 is the sole remaining alternative for any 24 rejections. -/
theorem Frame.Witnesses.reduceToF {S : Finset Point} {F : Frame S} {K R : Finset ℝ}
    (w : F.Witnesses K R) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (term : F.Terminal) (sz : R.card = 24) (refs : RefutationsG) :
    ∃ h, 3 ≤ h ∧ h ≤ 11 ∧ Nonempty (Contact false h) := by
  obtain ⟨k,h,_,_,_,_,D,_,_,_,_⟩ := w.contactG gp avoid term sz
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · have bounds := D.highRange
    unfold AdmissibleG at bounds
    exact ⟨h,by omega,by omega,⟨D.toF⟩⟩
  exact (refs.get k h pos D.highRange D).elim

end ES7
