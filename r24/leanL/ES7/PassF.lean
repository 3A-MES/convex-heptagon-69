import GenDF
import ES7.PassD
import ES7.Ordered

/-! Caso F con once puntos de paso exteriores y doce interiores.
    La prueba geométrica recibe la insatisfacibilidad como hipótesis explícita.
    Especializa PassBound.first_in sin modificar los módulos compilados para 70. -/
noncomputable section
open scoped Classical
namespace ES7
open Finset Frame

namespace PassD
open GenD Sym
/-- La valoración concreta de PassD.realise es la que cumple también las dos unidades.
    Se repite el ensamblaje de los bloques de PassD para conservar la interfaz de leanK. -/
theorem realise_val_F {p : GenD.Par} (D : PassD p) : Sym.Input (blocks p) D.val := by
  refine Input.of_blocks _ fun b hb => ?_
  unfold blocks at hb
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,List.mem_map] at hb
  rcases hb with ((((rfl | rfl | rfl | rfl) | ⟨i,hi,j,hj,rfl⟩) | ⟨t,ht,rfl⟩) | ⟨t,ht,rfl⟩)
  · intro c hc
    simp only [List.mem_cons,reduceCtorEq,Ev.clause.injEq,List.not_mem_nil,or_false,false_or] at hc
    subst hc
    exact ⟨T,by simp,D.rT⟩
  · exact D.orderBlock
  · exact D.turnsBlock
  · exact D.chainsBlock
  · exact D.pairBlock (List.mem_range.mp hi) (List.mem_range.mp hj)
  · simp only [Good.flat]
    intro o ho
    obtain ⟨sub,nd,-,-⟩ := mem_orders ho
    obtain ⟨-,sl⟩ := combo ht
    have nn := nd (List.nodup_range.sublist sl)
    have bd : ∀ i ∈ o, i < 8 + p.x + p.y := fun i hi => List.mem_range.mp (sl.subset (sub i hi))
    split
    next i j k =>
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nn
      exact D.growBlock (bd i (by simp)) (bd j (by simp)) (bd k (by simp)) nn.1.1 nn.2.1
    · exact Good.empty _
  · simp only [Good.flat]
    intro o ho
    obtain ⟨sub,nd,-,-⟩ := mem_orders ho
    obtain ⟨-,sl⟩ := combo ht
    have nn := nd (List.nodup_range.sublist sl)
    have bd : ∀ i ∈ o, i < 8 + p.x + p.y := fun i hi => List.mem_range.mp (sl.subset (sub i hi))
    split
    next i j k l =>
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nn
      exact D.packetBlock (bd i (by simp)) (bd j (by simp)) (bd k (by simp)) (bd l (by simp))
        nn.1.1 nn.2.1.1 nn.2.2.1
    · exact Good.empty _

end PassD

namespace PassF
open GenDF
theorem order_units (D : ES7.PassD param) (P : Finset ℝ) (z y : ℝ)
    (pMem : ∀ i, 4 ≤ i → i ≤ 14 → D.q i ∈ P)
    (lo : z ≤ D.q 15) (hi : D.q 26 ≤ y)
    (left : (P.filter (· < y)).card ≤ 6) (right : (P.filter (z < ·)).card ≤ 6) :
    D.q 8 < D.q 15 ∧ D.q 26 < D.q 10 := by
  have mono : ∀ i j, 4 ≤ i → i < j → j ≤ 14 → D.q i < D.q j := by
    intro i j _ ij hj
    refine D.up i j ij (show j < 31 by omega) ?_
    intro h
    have hq := h.2
    -- `param` se deja sin desplegar: si no, `decide_eq_true_eq` no reconoce la instancia
    simp only [GenD.isQ, Bool.and_eq_true, decide_eq_true_eq] at hq
    have hx : param.x = 11 := rfl
    omega
  have count : ∀ (A : Finset ℕ) (T : Finset ℝ), A.card = 7 →
      (∀ i ∈ A, i < 31) → (∀ i ∈ A, D.q i ∈ T) → 7 ≤ T.card := by
    intro A T a7 bd included
    have inj : Set.InjOn D.q (↑A : Set ℕ) :=
      fun i hi j hj eq => D.inj i (bd i hi) j (bd j hj) eq
    have sub : A.image D.q ⊆ T := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact included i hi
    have h := card_le_card sub
    rw [card_image_of_injOn inj, a7] at h
    exact h
  constructor
  · by_contra hn
    have ne : D.q 15 ≠ D.q 8 :=
      fun e => (by decide : (15 : ℕ) ≠ 8) (D.inj 15 (by decide) 8 (by decide) e)
    have h8 : z < D.q 8 := lo.trans_lt (lt_of_le_of_ne (le_of_not_gt hn) ne)
    have bad : 7 ≤ (P.filter (z < ·)).card := by
      refine count (Icc 8 14) _ (by decide) ?_ ?_
      · intro i h
        obtain ⟨_, hb⟩ := mem_Icc.mp h
        omega
      intro i h
      obtain ⟨a,b⟩ := mem_Icc.mp h
      refine mem_filter.mpr ⟨pMem i (by omega) b, ?_⟩
      rcases eq_or_lt_of_le a with e | lt
      · subst i
        exact h8
      exact h8.trans (mono 8 i (by decide) lt b)
    omega
  · by_contra hn
    have ne : D.q 10 ≠ D.q 26 :=
      fun e => (by decide : (10 : ℕ) ≠ 26) (D.inj 10 (by decide) 26 (by decide) e)
    have h10 : D.q 10 < y := (lt_of_le_of_ne (le_of_not_gt hn) ne).trans_le hi
    have bad : 7 ≤ (P.filter (· < y)).card := by
      refine count (Icc 4 10) _ (by decide) ?_ ?_
      · intro i h
        obtain ⟨_, hb⟩ := mem_Icc.mp h
        omega
      intro i h
      obtain ⟨a,b⟩ := mem_Icc.mp h
      refine mem_filter.mpr ⟨pMem i a (by omega), ?_⟩
      rcases eq_or_lt_of_le b with e | lt
      · subst i
        exact h10
      exact (mono i 10 a lt (by decide)).trans h10
    omega

end PassF

/-- El orden O(11,12) queda excluido mediante los dos límites de seis marcas. -/
theorem pass_F {S : Finset Point} {F : Frame S} {K H M : Finset ℝ} {c : Bool}
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (u : Sym.Unsat GenDF.formula) (hk : H ⊆ K) (mk : M ⊆ K)
    (hp : ∀ i ∈ H, F.Ends c K 5 i ∧ F.Starts c K 5 i)
    (mp : ∀ i ∈ M, F.Ends (!c) K 5 i ∧ F.Starts (!c) K 5 i)
    (hc : H.card = 11) (mc : M.card = 12) {lo hi : ℝ}
    (lM : ∀ i ∈ M, lo ≤ i) (hM : ∀ i ∈ M, i ≤ hi)
    (left : (H.filter (· < hi)).card ≤ 6) (right : (H.filter (lo < ·)).card ≤ 6) : False := by
  have dis : ∀ i ∈ H, i ∉ M := fun i h m =>
    bal.disjoint gp (c := c) (mp i m).1 (hp i h).2
  obtain ⟨f,fH,fh⟩ := exists_min_image H id (card_pos.mp (by omega))
  obtain ⟨x,hx,mx⟩ := exists_max_image H id ⟨f,fH⟩
  obtain ⟨y,hy,my⟩ := exists_max_image M id (card_pos.mp (by omega))
  obtain ⟨z,hz,mz⟩ := exists_min_image M id ⟨y,hy⟩
  have fm : ∀ i ∈ M, f < i := by
    intro i h
    by_contra hn
    have fi : i < f := lt_of_le_of_ne (le_of_not_gt hn) (fun e => dis f fH (e ▸ h))
    have sub : H ⊆ H.filter (lo < ·) := fun j hj =>
      mem_filter.mpr ⟨hj, ((lM i h).trans_lt fi).trans_le (fh j hj)⟩
    have := card_le_card sub
    omega
  have mxQ : ∀ i ∈ M, i < x := by
    intro i h
    by_contra hn
    have xi : x < i := lt_of_le_of_ne (le_of_not_gt hn) (fun e => dis x hx (e.symm ▸ h))
    have sub : H ⊆ H.filter (· < hi) := fun j hj =>
      mem_filter.mpr ⟨hj, ((mx j hj).trans_lt xi).trans_le (hM i h)⟩
    have := card_le_card sub
    omega
  obtain ⟨T,ts,tl,tc,fT,tm⟩ := (hp f fH).1
  obtain ⟨t,ht,mt⟩ := exists_min_image T id ⟨f,fT⟩
  obtain ⟨pT,rT,_,eT⟩ := Run.make (l := 0) (r := 4) (by omega) (by omega)
    (show Between T t f from ⟨ht,fT,fun i h => ⟨mt i h,tm i h⟩⟩)
  obtain ⟨pH,rH,eH,eH'⟩ := Run.make (l := 4) (r := 14) (by omega) (by omega)
    (show Between H f x from ⟨fH,hx,fun i h => ⟨fh i h,mx i h⟩⟩)
  obtain ⟨pM,rM,_,_⟩ := Run.make (l := 15) (r := 26) (by omega) (by omega)
    (show Between M z y from ⟨hz,hy,fun i h => ⟨mz i h,my i h⟩⟩)
  have st : F.Starts (true == c) K 5 x := by simpa using (hp x hx).2
  obtain ⟨U,us,ul,uc,eU,um⟩ := st
  obtain ⟨v,hv,mv⟩ := exists_max_image U id ⟨x,eU⟩
  obtain ⟨pU,rU,eU',_⟩ := Run.make (l := 26) (r := 30) (by omega) (by omega)
    (show Between U x v from ⟨eU,hv,fun i h => ⟨um i h,mv i h⟩⟩)
  let q : ℕ → ℝ := fun i => if i ≤ 3 then pT i else if i ≤ 14 then pH i else if i ≤ 26 then pM i else pU i
  have q1 : ∀ i, i ≤ 3 → q i = pT i := fun i h => by simp only [q,h,ite_true]
  have q2 : ∀ i, 4 ≤ i → i ≤ 14 → q i = pH i := fun i h h' => by
    simp only [q,show ¬ i ≤ 3 by omega,h',ite_true,ite_false]
  have q3 : ∀ i, 15 ≤ i → i ≤ 26 → q i = pM i := fun i h h' => by
    simp only [q,show ¬ i ≤ 3 by omega,show ¬ i ≤ 14 by omega,h',ite_true,ite_false]
  have q4 : ∀ i, 27 ≤ i → q i = pU i := fun i h => by
    simp only [q,show ¬ i ≤ 3 by omega,show ¬ i ≤ 14 by omega,show ¬ i ≤ 26 by omega,ite_false]
  have b1 : ∀ i, i ≤ 3 → q i < f := fun i h => by
    rw [q1 i h,← eT]; exact rT.lt i 4 (by omega) (by omega) le_rfl
  have b2 : ∀ i, 4 ≤ i → i ≤ 14 → q i ∈ H := fun i h h' => by rw [q2 i h h']; exact rH.mem i h h'
  have b3 : ∀ i, 15 ≤ i → i ≤ 26 → q i ∈ M := fun i h h' => by rw [q3 i h h']; exact rM.mem i h h'
  have b4 : ∀ i, 27 ≤ i → i ≤ 30 → x < q i := fun i h h' => by
    rw [q4 i h,← eU']; exact rU.lt 26 i le_rfl (by omega) h'
  have cf : q 4 = f := by rw [q2 4 (by omega) (by omega),eH]
  have isP : ∀ {i}, GenD.isP ⟨11,12,true⟩ i = true ↔ 4 ≤ i ∧ i ≤ 14 := by
    intro i; simp only [GenD.isP,Bool.and_eq_true,decide_eq_true_eq]; omega
  have isQ : ∀ {i}, GenD.isQ ⟨11,12,true⟩ i = true ↔ 15 ≤ i ∧ i ≤ 26 := by
    intro i; simp only [GenD.isQ,Bool.and_eq_true,decide_eq_true_eq]; omega
  have up : ∀ i j, i < j → j < 31 → ¬ ((4 ≤ i ∧ i ≤ 14) ∧ 15 ≤ j ∧ j ≤ 26) → q i < q j := by
    intro i j ij hj no
    by_cases i1 : i ≤ 3
    · by_cases j1 : j ≤ 3
      · rw [q1 i i1,q1 j j1]; exact rT.lt i j (by omega) ij (by omega)
      by_cases j2 : j ≤ 14
      · exact (b1 i i1).trans_le (fh _ (b2 j (by omega) j2))
      by_cases j3 : j ≤ 26
      · exact (b1 i i1).trans (fm _ (b3 j (by omega) j3))
      exact ((b1 i i1).trans_le (fh x hx)).trans_le (b4 j (by omega) (by omega)).le
    by_cases i2 : i ≤ 14
    · by_cases j2 : j ≤ 14
      · rw [q2 i (by omega) i2,q2 j (by omega) j2]; exact rH.lt i j (by omega) ij j2
      exact (mx _ (b2 i (by omega) i2)).trans_lt (b4 j (by omega) (by omega))
    by_cases i3 : i ≤ 26
    · by_cases j3 : j ≤ 26
      · rw [q3 i (by omega) i3,q3 j (by omega) j3]; exact rM.lt i j (by omega) ij j3
      exact (mxQ _ (b3 i (by omega) i3)).trans (b4 j (by omega) (by omega))
    rw [q4 i (by omega),q4 j (by omega)]; exact rU.lt i j (by omega) ij (by omega)
  have ne : ∀ i j, i < j → j < 31 → q i ≠ q j := by
    intro i j ij hj eq
    by_cases h : (4 ≤ i ∧ i ≤ 14) ∧ 15 ≤ j ∧ j ≤ 26
    · exact dis _ (b2 i h.1.1 h.1.2) (eq ▸ b3 j h.2.1 h.2.2)
    exact (up i j ij hj h).ne eq
  have mem : ∀ i, i < 31 → q i ∈ K := by
    intro i hi
    by_cases i1 : i ≤ 3
    · rw [q1 i i1]; exact ts (rT.mem i (by omega) (by omega))
    by_cases i2 : i ≤ 14
    · exact hk (b2 i (by omega) i2)
    by_cases i3 : i ≤ 26
    · exact mk (b3 i (by omega) i3)
    rw [q4 i (by omega)]; exact us (rU.mem i (by omega) (by omega))
  let D : PassD ⟨11,12,true⟩ := {
    S := S, gp := gp, avoid := avoid, F := F, K := K, bal := bal, c := c, q := q
    mem := mem
    inj := fun i hi j hj eq => by
      rcases lt_trichotomy i j with h | h | h
      · exact (ne i j h hj eq).elim
      · exact h
      · exact (ne j i h hi eq.symm).elim
    up := fun i j ij hj no => up i j ij hj fun h => no ⟨isP.mpr h.1,isQ.mpr h.2⟩
    first := fun j hj => cf ▸ fm _ (b3 j (isQ.mp hj).1 (isQ.mp hj).2)
    lastP := fun _ j hj => by
      show q j < q 14
      rw [q2 14 (by omega) le_rfl,eH']
      exact mxQ _ (b3 j (isQ.mp hj).1 (isQ.mp hj).2)
    lastQ := fun h => by cases h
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
      have hk' : k < 31 := hk'
      have hj : 27 ≤ j := hj
      have hl : q (GenD.last ⟨11,12,true⟩) = pU 26 := by
        rw [eU']
        show q 14 = x
        rw [q2 14 (by omega) le_rfl,eH']
      obtain ⟨a,a1,a2,a3⟩ : ∃ a, 26 ≤ a ∧ a < j ∧ q i = pU a := by
        rcases hi with rfl | hi
        · exact ⟨26,le_rfl,by omega,hl⟩
        have hi : 27 ≤ i := hi
        exact ⟨i,by omega,ij,q4 i hi⟩
      rw [a3,q4 j hj,q4 k (by omega)]
      exact uc _ (rU.mem a a1 (by omega)) _ (rU.mem j (by omega) (by omega))
        _ (rU.mem k (by omega) (by omega)) (rU.lt a j a1 a2 (by omega))
        (rU.lt j k (by omega) jk (by omega))
    posX := Nat.succ_pos 10
    posY := Nat.succ_pos 11 }
  obtain ⟨l,r⟩ := PassF.order_units D H lo hi b2
    (lM _ (b3 15 le_rfl (by decide))) (hM _ (b3 26 (by decide) le_rfl)) left right
  exact GenDF.excluded u D.val D.realise_val_F l (not_lt_of_ge r.le)

end ES7
#print axioms ES7.pass_F
