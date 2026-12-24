import ES7.CasesG

/-! Composition with the two results already proved upstream. Keeping these
as named arguments here makes the geometric reduction independently testable
without the large T24 and F proof plans. See FullG for the instantiation. -/

namespace ES7
open Finset Frame

/-- If all positive cases are excluded, the only external exclusions needed
are the original terminal bound and the nine original F contacts. -/
theorem Frame.Witnesses.atMost23G {S : Finset Point} {F : Frame S} {K R : Finset ℝ}
    (w : F.Witnesses K R) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (term : F.Terminal) (excludeF : ∀ h, 3 ≤ h → h ≤ 11 → Contact false h → False)
    (refs : RefutationsG) : R.card ≤ 23 := by
  by_contra! h
  obtain ⟨X,_,xr,sz⟩ := exists_subsuperset_card_eq (Finset.empty_subset R)
    (by simp : (∅ : Finset ℝ).card ≤ 24) (show 24 ≤ R.card by omega)
  obtain ⟨n,lo,hi,⟨D⟩⟩ := (w.subset xr).reduceToF gp avoid term sz refs
  exact excludeF n lo hi D

/-- Eliminate exactly Uyar's F cases using the original contact type. -/
theorem excludeF_of_nine
    (f3 : Contact false 3 → False)
    (f4 : Contact false 4 → False)
    (f5 : Contact false 5 → False)
    (f6 : Contact false 6 → False)
    (f7 : Contact false 7 → False)
    (f8 : Contact false 8 → False)
    (f9 : Contact false 9 → False)
    (f10 : Contact false 10 → False)
    (f11 : Contact false 11 → False)
    (h : ℕ) (lo : 3 ≤ h) (hi : h ≤ 11) (D : Contact false h) : False := by
  have cases' : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact f3 D
  · exact f4 D
  · exact f5 D
  · exact f6 D
  · exact f7 D
  · exact f8 D
  · exact f9 D
  · exact f10 D
  · exact f11 D

/-- The extra point in Frame.size is the root. -/
theorem seven_of_G_reduction
    (terminal : ∀ {S : Finset Point} (F : Frame S),
      GeneralPosition S → ¬ HasHeptagon S → F.Terminal)
    (excludeF : ∀ h, 3 ≤ h → h ≤ 11 → Contact false h → False)
    (refs : RefutationsG) (S : Finset (ℝ × ℝ)) (size : 71 ≤ S.card)
    (gp : GeneralPosition S) : HasHeptagon S := by
  by_contra no
  obtain ⟨F⟩ := makeFrame gp (Finset.card_pos.mp (by omega))
  obtain ⟨K,R,w,hkr⟩ := greedy F no F.Q Subset.rfl
  have term := terminal F gp no
  have kept := balanced_bound gp term w.bal
  have rejected := w.atMost23G gp no term excludeF refs
  have eq := F.size
  rw [← hkr,card_union_of_disjoint w.disj] at eq
  omega

end ES7
