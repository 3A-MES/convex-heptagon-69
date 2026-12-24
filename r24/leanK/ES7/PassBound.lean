import ES7.PassD
import ES7.Ordered

/-! # No caben doce puntos de paso de cada color

Si las dos fórmulas D con doce y doce son insatisfacibles, ningún conjunto equilibrado tiene doce
puntos de paso de cada color. No se supone nada sobre su tamaño. -/
noncomputable section
namespace ES7
open Finset Frame
variable {S : Finset Point} {F : Frame S} {K H M : Finset ℝ} {c : Bool}

private theorem first_in (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (u : ∀ b, Sym.Unsat (GenD.blocks ⟨12,12,b⟩)) (hk : H ⊆ K) (mk : M ⊆ K)
    (hp : ∀ i ∈ H, F.Ends c K 5 i ∧ F.Starts c K 5 i)
    (mp : ∀ i ∈ M, F.Ends (!c) K 5 i ∧ F.Starts (!c) K 5 i)
    (h12 : 12 ≤ H.card) (m12 : 12 ≤ M.card) {f : ℝ} (fH : f ∈ H)
    (fh : ∀ i ∈ H, f ≤ i) (fm : ∀ i ∈ M, f < i) : False := by
  have dis : ∀ i ∈ H, i ∉ M := fun i hi hm =>
    bal.disjoint gp (c := c) (mp i hm).1 (hp i hi).2
  obtain ⟨x,hx,mx⟩ := exists_max_image H id ⟨f,fH⟩
  obtain ⟨y,hy,my⟩ := exists_max_image M id (card_pos.mp (by omega))
  obtain ⟨H',sh,hh,ch⟩ := exists_subsuperset_card_eq (n := 12)
    (show ({f,x} : Finset ℝ) ⊆ H from insert_subset fH (singleton_subset_iff.mpr hx))
    ((card_insert_le _ _).trans (by simp)) h12
  obtain ⟨M',sm,mm,cm⟩ := exists_subsuperset_card_eq (n := 12)
    (show ({y} : Finset ℝ) ⊆ M from singleton_subset_iff.mpr hy) (by simp) m12
  obtain ⟨z,hz,mz⟩ := exists_min_image M' id (card_pos.mp (by omega))
  obtain ⟨T,ts,tl,tc,fT,tm⟩ := (hp f fH).1
  obtain ⟨t,ht,mt⟩ := exists_min_image T id ⟨f,fT⟩
  obtain ⟨pT,rT,_,eT⟩ := Run.make (l := 0) (r := 4) (by omega) (by omega)
    (show Between T t f from ⟨ht,fT,fun i hi => ⟨mt i hi,tm i hi⟩⟩)
  obtain ⟨pH,rH,eH,eH'⟩ := Run.make (l := 4) (r := 15) (by omega) (by omega)
    (show Between H' f x from ⟨sh (by simp),sh (by simp),fun i hi => ⟨fh i (hh hi),mx i (hh hi)⟩⟩)
  obtain ⟨pM,rM,_,eM⟩ := Run.make (l := 16) (r := 27) (by omega) (by omega)
    (show Between M' z y from ⟨hz,sm (by simp),fun i hi => ⟨mz i hi,my i (mm hi)⟩⟩)
  have main : ∀ (b : Bool) (e : ℝ), (b = true → y < x ∧ e = x) → (b = false → x < y ∧ e = y) →
      F.Starts (b == c) K 5 e → False := by
    intro b e hb hb' st
    obtain ⟨U,us,ul,uc,eU,um⟩ := st
    obtain ⟨v,hv,mv⟩ := exists_max_image U id ⟨e,eU⟩
    obtain ⟨pU,rU,eU',_⟩ := Run.make (l := 27) (r := 31) (by omega) (by omega)
      (show Between U e v from ⟨eU,hv,fun i hi => ⟨um i hi,mv i hi⟩⟩)
    have xe : x ≤ e := by
      cases b
      · exact (hb' rfl).2 ▸ (hb' rfl).1.le
      · exact (hb rfl).2.ge
    have ye : y ≤ e := by
      cases b
      · exact (hb' rfl).2.ge
      · exact (hb rfl).2 ▸ (hb rfl).1.le
    let q : ℕ → ℝ := fun i => if i ≤ 3 then pT i else if i ≤ 15 then pH i else if i ≤ 27 then pM i else pU i
    have q1 : ∀ i, i ≤ 3 → q i = pT i := fun i h => by simp only [q,h,ite_true]
    have q2 : ∀ i, 4 ≤ i → i ≤ 15 → q i = pH i := fun i h h' => by
      simp only [q,show ¬ i ≤ 3 by omega,h',ite_true,ite_false]
    have q3 : ∀ i, 16 ≤ i → i ≤ 27 → q i = pM i := fun i h h' => by
      simp only [q,show ¬ i ≤ 3 by omega,show ¬ i ≤ 15 by omega,h',ite_true,ite_false]
    have q4 : ∀ i, 28 ≤ i → q i = pU i := fun i h => by
      simp only [q,show ¬ i ≤ 3 by omega,show ¬ i ≤ 15 by omega,show ¬ i ≤ 27 by omega,ite_false]
    have b1 : ∀ i, i ≤ 3 → q i < f := fun i h => by
      rw [q1 i h,← eT]; exact rT.lt i 4 (by omega) (by omega) le_rfl
    have b2 : ∀ i, 4 ≤ i → i ≤ 15 → q i ∈ H := fun i h h' => by rw [q2 i h h']; exact hh (rH.mem i h h')
    have b3 : ∀ i, 16 ≤ i → i ≤ 27 → q i ∈ M := fun i h h' => by rw [q3 i h h']; exact mm (rM.mem i h h')
    have b4 : ∀ i, 28 ≤ i → i ≤ 31 → e < q i := fun i h h' => by
      rw [q4 i h,← eU']; exact rU.lt 27 i le_rfl (by omega) h'
    have cf : q 4 = f := by rw [q2 4 (by omega) (by omega),eH]
    have isP : ∀ {i}, GenD.isP ⟨12,12,b⟩ i = true ↔ 4 ≤ i ∧ i ≤ 15 := by
      intro i; simp only [GenD.isP,Bool.and_eq_true,decide_eq_true_eq]; omega
    have isQ : ∀ {i}, GenD.isQ ⟨12,12,b⟩ i = true ↔ 16 ≤ i ∧ i ≤ 27 := by
      intro i; simp only [GenD.isQ,Bool.and_eq_true,decide_eq_true_eq]; omega
    have up : ∀ i j, i < j → j < 32 → ¬ ((4 ≤ i ∧ i ≤ 15) ∧ 16 ≤ j ∧ j ≤ 27) → q i < q j := by
      intro i j ij hj no
      by_cases i1 : i ≤ 3
      · by_cases j1 : j ≤ 3
        · rw [q1 i i1,q1 j j1]; exact rT.lt i j (by omega) ij (by omega)
        by_cases j2 : j ≤ 15
        · exact (b1 i i1).trans_le (fh _ (b2 j (by omega) j2))
        by_cases j3 : j ≤ 27
        · exact (b1 i i1).trans (fm _ (b3 j (by omega) j3))
        exact ((b1 i i1).trans_le (fh x hx)).trans_le (xe.trans (b4 j (by omega) (by omega)).le)
      by_cases i2 : i ≤ 15
      · by_cases j2 : j ≤ 15
        · rw [q2 i (by omega) i2,q2 j (by omega) j2]; exact rH.lt i j (by omega) ij j2
        exact ((mx _ (b2 i (by omega) i2)).trans xe).trans_lt (b4 j (by omega) (by omega))
      by_cases i3 : i ≤ 27
      · by_cases j3 : j ≤ 27
        · rw [q3 i (by omega) i3,q3 j (by omega) j3]; exact rM.lt i j (by omega) ij j3
        exact ((my _ (b3 i (by omega) i3)).trans ye).trans_lt (b4 j (by omega) (by omega))
      rw [q4 i (by omega),q4 j (by omega)]; exact rU.lt i j (by omega) ij (by omega)
    have ne : ∀ i j, i < j → j < 32 → q i ≠ q j := by
      intro i j ij hj eq
      by_cases h : (4 ≤ i ∧ i ≤ 15) ∧ 16 ≤ j ∧ j ≤ 27
      · exact dis _ (b2 i h.1.1 h.1.2) (eq ▸ b3 j h.2.1 h.2.2)
      exact (up i j ij hj h).ne eq
    have mem : ∀ i, i < 32 → q i ∈ K := by
      intro i hi
      by_cases i1 : i ≤ 3
      · rw [q1 i i1]; exact ts (rT.mem i (by omega) (by omega))
      by_cases i2 : i ≤ 15
      · exact hk (b2 i (by omega) i2)
      by_cases i3 : i ≤ 27
      · exact mk (b3 i (by omega) i3)
      rw [q4 i (by omega)]; exact us (rU.mem i (by omega) (by omega))
    let D : PassD ⟨12,12,b⟩ := {
      S := S, gp := gp, avoid := avoid, F := F, K := K, bal := bal, c := c, q := q
      mem := mem
      inj := fun i hi j hj eq => by
        rcases lt_trichotomy i j with h | h | h
        · exact (ne i j h hj eq).elim
        · exact h
        · exact (ne j i h hi eq.symm).elim
      up := fun i j ij hj no => up i j ij hj fun h => no ⟨isP.mpr h.1,isQ.mpr h.2⟩
      first := fun j hj => cf ▸ fm _ (b3 j (isQ.mp hj).1 (isQ.mp hj).2)
      lastP := fun h j hj => by
        have hh := hb h
        show q j < q 15
        rw [q2 15 (by omega) le_rfl,eH']
        exact (my _ (b3 j (isQ.mp hj).1 (isQ.mp hj).2)).trans_lt hh.1
      lastQ := fun h i hi => by
        have hh := hb' h
        show q i < q 27
        rw [q3 27 (by omega) le_rfl,eM]
        exact (mx _ (b2 i (isP.mp hi).1 (isP.mp hi).2)).trans_lt hh.1
      passP := fun i hi => hp _ (b2 i (isP.mp hi).1 (isP.mp hi).2)
      passQ := fun i hi => mp _ (b3 i (isQ.mp hi).1 (isQ.mp hi).2)
      early := fun i j k ij jk k5 => by
        have e : ∀ a, a < 5 → q a = pT a := fun a ha => by
          by_cases h : a ≤ 3
          · exact q1 a h
          rw [show a = 4 by omega,cf,eT]
        rw [e i (by omega),e j (by omega),e k k5]
        exact tc _ (rT.mem i (by omega) (by omega)) _ (rT.mem j (by omega) (by omega))
          _ (rT.mem k (by omega) (by omega)) (rT.lt i j (by omega) ij (by omega))
          (rT.lt j k (by omega) jk (by omega))
      late := fun i j k ij jk hk' hi hj => by
        have hk' : k < 32 := hk'
        have hj : 28 ≤ j := hj
        have hl : q (GenD.last ⟨12,12,b⟩) = pU 27 := by
          rw [eU']
          cases b
          · show q 27 = e
            rw [q3 27 (by omega) le_rfl,eM,(hb' rfl).2]
          · show q 15 = e
            rw [q2 15 (by omega) le_rfl,eH',(hb rfl).2]
        obtain ⟨a,a1,a2,a3⟩ : ∃ a, 27 ≤ a ∧ a < j ∧ q i = pU a := by
          rcases hi with rfl | hi
          · exact ⟨27,le_rfl,by omega,hl⟩
          have hi : 28 ≤ i := hi
          exact ⟨i,by omega,ij,q4 i hi⟩
        rw [a3,q4 j hj,q4 k (by omega)]
        exact uc _ (rU.mem a a1 (by omega)) _ (rU.mem j (by omega) (by omega))
          _ (rU.mem k (by omega) (by omega)) (rU.lt a j a1 a2 (by omega))
          (rU.lt j k (by omega) jk (by omega))
      posX := Nat.succ_pos 11
      posY := Nat.succ_pos 11 }
    obtain ⟨w,hw⟩ := D.realise
    exact u b w hw
  rcases lt_trichotomy y x with h | h | h
  · exact main true x (fun _ => ⟨h,rfl⟩) (fun h => by simp at h) (by simpa using (hp x hx).2)
  · exact dis x hx (h ▸ hy)
  · exact main false y (fun h => by simp at h) (fun _ => ⟨h,rfl⟩) (by simpa using (mp y hy).2)

/-- **Ningún conjunto equilibrado tiene doce puntos de paso de cada color.** -/
theorem pass_bound (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (u : ∀ b, Sym.Unsat (GenD.blocks ⟨12,12,b⟩)) (hk : H ⊆ K) (mk : M ⊆ K)
    (hp : ∀ i ∈ H, F.Ends c K 5 i ∧ F.Starts c K 5 i)
    (mp : ∀ i ∈ M, F.Ends (!c) K 5 i ∧ F.Starts (!c) K 5 i) : H.card < 12 ∨ M.card < 12 := by
  by_contra! h
  obtain ⟨h12,m12⟩ := h
  obtain ⟨f,fH,fh⟩ := exists_min_image H id (card_pos.mp (by omega))
  obtain ⟨g,gM,gm⟩ := exists_min_image M id (card_pos.mp (by omega))
  rcases lt_trichotomy f g with lt | eq | lt
  · exact first_in gp avoid bal u hk mk hp mp h12 m12 fH fh fun i hi => lt.trans_le (gm i hi)
  · exact bal.disjoint gp (c := c) (mp g gM).1 (eq ▸ (hp f fH).2)
  · exact first_in gp avoid bal u mk hk mp (fun i hi => by simpa using hp i hi) m12 h12 gM gm
      fun i hi => lt.trans_le (fh i hi)

end ES7

#print axioms ES7.pass_bound
