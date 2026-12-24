import ES7.Count

/-! # Un conjunto equilibrado de 46 puntos (R2_REPORT de Uyar, secciones 2.2 y 2.3)

Con la cota terminal en su versión para los dos tipos de cadena, `TerminalAny`, un conjunto
equilibrado de 46 puntos tiene una estructura rígida. `equality46` la extrae: un núcleo de 23
puntos que acaba en el último comienzo de cinco-cadena, `x` puntos de paso de cada color y los
testigos de cada uno. Es la configuración de la familia C (`../genM/GenM.lean`).

La prueba no usa B26 (en el informe solo hace falta para que haya puntos de paso de los dos
colores). Los conjuntos son U (no terminan ninguna cinco-cadena), V (no empiezan ninguna),
W = U ∩ V y P d (terminan y empiezan una del color d). -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K : Finset ℝ}

/-- Cota terminal para los dos tipos: el último punto empieza una cinco-cadena de cualquier color
(o, leído al revés, el primero termina una) y falta alguno de los dos colores. -/
def TerminalAny (F : Frame S) : Prop :=
  ∀ K, F.Balanced K → ∀ T ⊆ K, ∀ c : Bool, ¬ F.Has c T 5 →
    ∀ x ∈ T, ((∀ y ∈ T, y ≤ x) ∧ ∃ d, F.Starts d K 5 x) ∨
      ((∀ y ∈ T, x ≤ y) ∧ ∃ d, F.Ends d K 5 x) → T.card ≤ 23

theorem TerminalAny.terminal (t : F.TerminalAny) : F.Terminal := by
  intro K bal T sub c no x hx h
  exact t K bal T sub (!c) no x hx (h.imp (fun h => ⟨h.1,c,h.2⟩) (fun h => ⟨h.1,c,h.2⟩))

/-- La configuración que sale de 46 retenidos. `c` es el color del último comienzo `a`. -/
structure Contact46 (F : Frame S) (K : Finset ℝ) (c : Bool) (x : ℕ) : Prop where
  data : ∃ (L H M : Finset ℝ) (a : ℝ), L ⊆ K ∧ H ⊆ K ∧ M ⊆ K ∧
    Disjoint L H ∧ L.card = 23 - x ∧ H.card = x ∧ M.card = x ∧ 3 ≤ x ∧ x ≤ 23 ∧
    -- el núcleo L ∪ H acaba en a, que empieza una cinco-cadena de color c
    a ∈ L ∪ H ∧ (∀ i ∈ L ∪ H, i ≤ a) ∧ F.Starts c K 5 a ∧
    -- las marcas son anteriores a a
    (∀ i ∈ M, i < a) ∧
    -- los puntos de L no terminan ninguna cinco-cadena
    (∀ i ∈ L, ∀ d, ¬ F.Ends d K 5 i) ∧
    -- los de H y M son de paso, con testigos dentro de la selección
    (∀ i ∈ H, F.Starts c K 5 i ∧ F.Ends c (insert i (L ∪ M)) 5 i) ∧
    (∀ i ∈ M, F.Starts (!c) K 5 i ∧ F.Ends (!c) (insert i (L ∪ H)) 5 i)

/-- Con tres puntos de paso, el último de L empieza alguna cinco-cadena. Caso x = 3. -/
def Contact46.Tight (F : Frame S) (K : Finset ℝ) : Prop :=
  ∃ L ⊆ K, L.card = 20 ∧ (∀ i ∈ L, ∀ d, ¬ F.Ends d K 5 i) ∧ ∀ i ∈ L, ∃ d, F.Starts d K 5 i

theorem equality46 (gp : GeneralPosition S) (any : F.TerminalAny) (bal : F.Balanced K)
    (sz : K.card = 46) : ∃ c x, F.Contact46 K c x ∧ (x = 3 → Contact46.Tight F K) := by
  classical
  have clash : ∀ d i, F.Ends d K 5 i → F.Starts (!d) K 5 i → False := fun d i e s =>
    bal.disjoint gp (c := !d) (by simpa using e) s
  let U := K.filter fun i => ∀ d, ¬ F.Ends d K 5 i
  let V := K.filter fun i => ∀ d, ¬ F.Starts d K 5 i
  let W := K.filter fun i => (∀ d, ¬ F.Ends d K 5 i) ∧ ∀ d, ¬ F.Starts d K 5 i
  let P := fun d => K.filter fun i => F.Ends d K 5 i ∧ F.Starts d K 5 i
  have uk : U ⊆ K := filter_subset _ _
  have vk : V ⊆ K := filter_subset _ _
  have wk : W ⊆ K := filter_subset _ _
  have pk : ∀ d, P d ⊆ K := fun d => filter_subset _ _
  have mu : ∀ {i}, i ∈ U ↔ i ∈ K ∧ ∀ d, ¬ F.Ends d K 5 i := mem_filter
  have mv : ∀ {i}, i ∈ V ↔ i ∈ K ∧ ∀ d, ¬ F.Starts d K 5 i := mem_filter
  have mw : ∀ {i}, i ∈ W ↔ i ∈ K ∧ (∀ d, ¬ F.Ends d K 5 i) ∧ ∀ d, ¬ F.Starts d K 5 i := mem_filter
  have mp : ∀ {d i}, i ∈ P d ↔ i ∈ K ∧ F.Ends d K 5 i ∧ F.Starts d K 5 i := mem_filter
  have wuv : W = U ∩ V := by
    ext i; rw [mem_inter,mu,mv,mw]; tauto
  have noEnd : ∀ T ⊆ K, ∀ d, (∀ i ∈ T, ¬ F.Ends d K 5 i) → ¬ F.Has d T 5 := by
    intro T tk d h hh
    obtain ⟨i,hi,e⟩ := hh.ends (by decide)
    exact h i hi (e.mono tk)
  have noStart : ∀ T ⊆ K, ∀ d, (∀ i ∈ T, ¬ F.Starts d K 5 i) → ¬ F.Has d T 5 := by
    intro T tk d h hh
    obtain ⟨i,hi,e⟩ := hh.starts (by decide)
    exact h i hi (e.mono tk)
  have u20 : U.card ≤ 20 := cup_cap gp (Subset.trans uk bal.1) 3 3
    (noEnd U uk true fun i hi => (mu.mp hi).2 true) (noEnd U uk false fun i hi => (mu.mp hi).2 false)
  have v20 : V.card ≤ 20 := cup_cap gp (Subset.trans vk bal.1) 3 3
    (noStart V vk true fun i hi => (mv.mp hi).2 true)
    (noStart V vk false fun i hi => (mv.mp hi).2 false)
  -- recuento de K
  have pp : Disjoint (P true) (P false) := disjoint_left.mpr fun i h h' =>
    clash true i (mp.mp h).2.1 (mp.mp h').2.2
  have pu : ∀ d, Disjoint U (P d) := fun d => disjoint_left.mpr fun i h h' =>
    (mu.mp h).2 d (mp.mp h').2.1
  have pv : ∀ d, Disjoint V (P d) := fun d => disjoint_left.mpr fun i h h' =>
    (mv.mp h).2 d (mp.mp h').2.2
  have cover : K = (U ∪ V) ∪ (P true ∪ P false) := by
    ext i
    simp only [mem_union,mu,mv,mp]
    constructor
    · intro hi
      by_cases hu : ∀ d, ¬ F.Ends d K 5 i
      · exact .inl (.inl ⟨hi,hu⟩)
      by_cases hv : ∀ d, ¬ F.Starts d K 5 i
      · exact .inl (.inr ⟨hi,hv⟩)
      obtain ⟨d,hd⟩ := not_forall_not.mp hu
      obtain ⟨e,he⟩ := not_forall_not.mp hv
      have de : e = d := by
        by_contra ne
        have : e = !d := Bool.eq_not.mpr ne
        exact clash d i hd (this ▸ he)
      subst de
      cases e
      · exact .inr (.inr ⟨hi,hd,he⟩)
      · exact .inr (.inl ⟨hi,hd,he⟩)
    · rintro ((h | h) | (h | h)) <;> exact h.1
  have count : U.card + V.card + (P true).card + (P false).card = 46 + W.card := by
    have h1 := card_union_add_card_inter U V
    rw [← wuv] at h1
    have h2 : Disjoint (U ∪ V) (P true ∪ P false) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨pu true,pu false⟩,
        disjoint_union_right.mpr ⟨pv true,pv false⟩⟩
    have h3 := congrArg card cover
    rw [card_union_of_disjoint h2,card_union_of_disjoint pp,sz] at h3
    omega
  -- los dos conjuntos terminales de cada color
  have low : ∀ d, ¬ (U ∪ P d) ⊆ W → ∃ y ∈ (U ∪ P d), y ∉ W ∧ (∀ i ∈ U ∪ P d, i ∉ W → i ≤ y) ∧
      ((U ∪ P d).filter (· ≤ y)).card ≤ 23 ∧
      (U ∪ P d).card ≤ ((U ∪ P d).filter (· ≤ y)).card + (W.filter (y < ·)).card := by
    intro d ne
    obtain ⟨z,hz,zw⟩ := not_subset.mp ne
    obtain ⟨y,hy,my⟩ := exists_max_image ((U ∪ P d) \ W) id ⟨z,mem_sdiff.mpr ⟨hz,zw⟩⟩
    obtain ⟨ya,yw⟩ := mem_sdiff.mp hy
    have ak : U ∪ P d ⊆ K := union_subset uk (pk d)
    have mx : ∀ i ∈ U ∪ P d, i ∉ W → i ≤ y := fun i hi iw => my i (mem_sdiff.mpr ⟨hi,iw⟩)
    refine ⟨y,ya,yw,mx,?_,?_⟩
    · have st : ∃ e, F.Starts e K 5 y := by
        rcases mem_union.mp ya with h | h
        · by_contra! no
          exact yw (mw.mpr ⟨uk h,(mu.mp h).2,no⟩)
        exact ⟨d,(mp.mp h).2.2⟩
      refine any K bal _ (Subset.trans (filter_subset _ _) ak) (!d) ?_ y
        (mem_filter.mpr ⟨ya,le_rfl⟩) (.inl ⟨fun i hi => (mem_filter.mp hi).2,st⟩)
      refine noEnd _ (Subset.trans (filter_subset _ _) ak) _ fun i hi e => ?_
      rcases mem_union.mp (mem_filter.mp hi).1 with h | h
      · exact (mu.mp h).2 _ e
      exact clash (!d) i e (by simpa using (mp.mp h).2.2)
    · have sub : U ∪ P d ⊆ (U ∪ P d).filter (· ≤ y) ∪ W.filter (y < ·) := by
        intro i hi
        by_cases iy : i ≤ y
        · exact mem_union_left _ (mem_filter.mpr ⟨hi,iy⟩)
        have iw : i ∈ W := by
          by_contra h
          exact iy (mx i hi h)
        exact mem_union_right _ (mem_filter.mpr ⟨iw,not_le.mp iy⟩)
      exact (card_le_card sub).trans (card_union_le _ _)
  have high : ∀ d, ¬ (V ∪ P d) ⊆ W → ∃ z ∈ (V ∪ P d), (∀ i ∈ V ∪ P d, i ∉ W → z ≤ i) ∧
      (V ∪ P d).card ≤ 23 + (W.filter (· < z)).card := by
    intro d ne
    obtain ⟨t,ht,tw⟩ := not_subset.mp ne
    obtain ⟨z,hz,mz⟩ := exists_min_image ((V ∪ P d) \ W) id ⟨t,mem_sdiff.mpr ⟨ht,tw⟩⟩
    obtain ⟨za,zw⟩ := mem_sdiff.mp hz
    have ak : V ∪ P d ⊆ K := union_subset vk (pk d)
    have mn : ∀ i ∈ V ∪ P d, i ∉ W → z ≤ i := fun i hi iw => mz i (mem_sdiff.mpr ⟨hi,iw⟩)
    refine ⟨z,za,mn,?_⟩
    have ed : ∃ e, F.Ends e K 5 z := by
      rcases mem_union.mp za with h | h
      · by_contra! no
        exact zw (mw.mpr ⟨vk h,no,(mv.mp h).2⟩)
      exact ⟨d,(mp.mp h).2.1⟩
    have b := any K bal ((V ∪ P d).filter (z ≤ ·)) (Subset.trans (filter_subset _ _) ak) (!d)
      (noStart _ (Subset.trans (filter_subset _ _) ak) _ fun i hi e => by
        rcases mem_union.mp (mem_filter.mp hi).1 with h | h
        · exact (mv.mp h).2 _ e
        exact clash d i (mp.mp h).2.1 e) z
      (mem_filter.mpr ⟨za,le_rfl⟩) (.inr ⟨fun i hi => (mem_filter.mp hi).2,ed⟩)
    have sub : V ∪ P d ⊆ (V ∪ P d).filter (z ≤ ·) ∪ W.filter (· < z) := by
      intro i hi
      by_cases iz : z ≤ i
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,iz⟩)
      have iw : i ∈ W := by
        by_contra h
        exact iz (mn i hi h)
      exact mem_union_right _ (mem_filter.mpr ⟨iw,not_le.mp iz⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  have cu : ∀ d, (U ∪ P d).card = U.card + (P d).card := fun d => card_union_of_disjoint (pu d)
  have cv : ∀ d, (V ∪ P d).card = V.card + (P d).card := fun d => card_union_of_disjoint (pv d)
  -- hay puntos de paso de los dos colores
  have pne : ∀ d, (P d).Nonempty := by
    intro d
    by_contra h
    have h0 : (P d).card = 0 := by rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    have both : (P true).card + (P false).card = (P (!d)).card := by
      cases d
      · rw [h0,add_zero]; rfl
      · rw [h0,zero_add]; rfl
    by_cases sub : (U ∪ P (!d)) ⊆ W
    · have h1 := card_le_card sub
      rw [cu] at h1
      omega
    obtain ⟨y,_,_,_,h1,h2⟩ := low (!d) sub
    have h3 : (W.filter (y < ·)).card ≤ W.card := card_le_card (filter_subset _ _)
    rw [cu] at h2
    omega
  have pw : ∀ {d i}, i ∈ P d → i ∉ W := fun h h' => (mw.mp h').2.1 _ (mp.mp h).2.1
  have lowne : ∀ d, ¬ (U ∪ P d) ⊆ W := fun d h =>
    let ⟨i,hi⟩ := pne d; pw hi (h (mem_union_right _ hi))
  have highne : ∀ d, ¬ (V ∪ P d) ⊆ W := fun d h =>
    let ⟨i,hi⟩ := pne d; pw hi (h (mem_union_right _ hi))
  choose y hy hyw ymax y23 ycard using fun d => low d (lowne d)
  choose z hz zmin zcard using fun d => high d (highne d)
  have zp : ∀ d, ∀ i ∈ P d, z d ≤ i := fun d i hi => zmin d i (mem_union_right _ hi) (pw hi)
  have py : ∀ d, ∀ i ∈ P d, i ≤ y d := fun d i hi => ymax d i (mem_union_right _ hi) (pw hi)
  have runs : ∀ d, Disjoint (W.filter (y d < ·)) (W.filter (· < z d)) := by
    intro d
    obtain ⟨i,hi⟩ := pne d
    exact disjoint_left.mpr fun j h h' => (mem_filter.mp h).2.not_ge
      ((mem_filter.mp h').2.le.trans ((zp d i hi).trans (py d i hi)))
  have runsub : ∀ d, W.filter (y d < ·) ∪ W.filter (· < z d) ⊆ W := fun d =>
    union_subset (filter_subset _ _) (filter_subset _ _)
  have runle : ∀ d, (W.filter (y d < ·)).card + (W.filter (· < z d)).card ≤ W.card := fun d => by
    rw [← card_union_of_disjoint (runs d)]; exact card_le_card (runsub d)
  -- igualdad en todas partes
  have t1 := ycard true; have t2 := zcard true; have t3 := y23 true; have t4 := runle true
  have f1 := ycard false; have f2 := zcard false; have f3 := y23 false; have f4 := runle false
  rw [cu] at t1 f1; rw [cv] at t2 f2
  have eqp : (P true).card = (P false).card := by omega
  have eqy : ∀ d, ((U ∪ P d).filter (· ≤ y d)).card = 23 := by
    intro d; cases d <;> omega
  have eqr : ∀ d, (W.filter (y d < ·)).card + (W.filter (· < z d)).card = W.card := by
    intro d; cases d <;> omega
  have split : ∀ d, ∀ i ∈ W, y d < i ∨ i < z d := by
    intro d i hi
    have e : W.filter (y d < ·) ∪ W.filter (· < z d) = W := eq_of_subset_of_card_le (runsub d)
      (by rw [card_union_of_disjoint (runs d)]; exact (eqr d).ge)
    rw [← e] at hi
    rcases mem_union.mp hi with h | h
    · exact .inl (mem_filter.mp h).2
    · exact .inr (mem_filter.mp h).2
  have x3 : 3 ≤ (P true).card := by omega
  have eqpd : ∀ d, (P d).card = (P true).card := by
    intro d
    cases d
    · exact eqp.symm
    · rfl
  -- el último comienzo
  obtain ⟨s,hs,ms⟩ := exists_max_image (K.filter fun i => ∃ d, F.Starts d K 5 i) id (by
    obtain ⟨i,hi⟩ := pne true
    exact ⟨i,mem_filter.mpr ⟨pk _ hi,true,(mp.mp hi).2.2⟩⟩)
  obtain ⟨sk,c,sc⟩ := mem_filter.mp hs
  have starts_le : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ s := fun i hi d h =>
    ms i (mem_filter.mpr ⟨hi,d,h⟩)
  have sA : s ∈ U ∪ P c := by
    by_cases e : F.Ends c K 5 s
    · exact mem_union_right _ (mp.mpr ⟨sk,e,sc⟩)
    refine mem_union_left _ (mu.mpr ⟨sk,fun d h => ?_⟩)
    by_cases dc : d = c
    · exact e (dc ▸ h)
    have : d = !c := Bool.eq_not.mpr dc
    exact clash d s h (by simpa [this] using sc)
  have sW : s ∉ W := fun h => (mw.mp h).2.2 c sc
  have ys : y c = s := by
    refine le_antisymm ?_ (ymax c s sA sW)
    have hy' := hy c
    rcases mem_union.mp hy' with h | h
    · by_contra lt
      have no : ∀ d, ¬ F.Starts d K 5 (y c) := fun d hd => lt (starts_le _ (uk h) d hd)
      exact hyw c (mw.mpr ⟨uk h,(mu.mp h).2,no⟩)
    exact starts_le _ (pk _ h) c (mp.mp h).2.2
  let L := U.filter (· ≤ s)
  have lu : L ⊆ U := filter_subset _ _
  have Pcs : ∀ i ∈ P c, i ≤ s := fun i hi => ys ▸ py c i hi
  have core : (U ∪ P c).filter (· ≤ y c) = L ∪ P c := by
    rw [filter_union,ys,filter_true_of_mem Pcs]
  have dLH : Disjoint L (P c) := (pu c).mono_left lu
  have cL : L.card = 23 - (P true).card := by
    have h := eqy c
    rw [core,card_union_of_disjoint dLH,eqpd c] at h
    omega
  have ck : L ∪ P c ⊆ K := union_subset (Subset.trans lu uk) (pk c)
  have cmax : ∀ i ∈ L ∪ P c, i ≤ s := fun i hi => (mem_union.mp hi).elim
    (fun h => (mem_filter.mp h).2) (Pcs i)
  have sL : s ∈ L ∪ P c := (mem_union.mp sA).elim
    (fun h => mem_union_left _ (mem_filter.mpr ⟨h,le_rfl⟩)) (mem_union_right _)
  have Ms : ∀ i ∈ P (!c), i < s := by
    intro i hi
    refine (starts_le i (pk _ hi) _ (mp.mp hi).2.2).lt_of_ne ?_
    rintro rfl
    exact clash (!c) i (mp.mp hi).2.1 (by simpa using sc)
  have dLM : Disjoint L (P (!c)) := (pu (!c)).mono_left lu
  have dHM : Disjoint (P c) (P (!c)) := by cases c <;> simpa [disjoint_comm] using pp
  have x23 : (P true).card ≤ 23 := by
    have h := t1
    have := eqy true
    have : (P true).card ≤ ((U ∪ P true).filter (· ≤ y true)).card := card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_union_right _ hi,py true i hi⟩
    omega
  refine ⟨c,(P true).card,⟨L,P c,P (!c),s,Subset.trans lu uk,pk c,pk (!c),dLH,cL,eqpd c,eqpd _,x3,x23,
    sL,cmax,sc,Ms,fun i hi => (mu.mp (lu hi)).2,?_,?_⟩,?_⟩
  · -- un alto termina una cinco-cadena con los otros cuatro en L ∪ M
    intro p hp
    refine ⟨(mp.mp hp).2.2,?_⟩
    let Y := insert p (L ∪ P (!c))
    have pn : p ∉ L ∪ P (!c) := fun h => (mem_union.mp h).elim
      (fun h => (disjoint_left.mp dLH h) hp) (fun h => (disjoint_left.mp dHM hp) h)
    have yk : Y ⊆ K := insert_subset (pk _ hp) (union_subset (Subset.trans lu uk) (pk _))
    have y24 : Y.card = 24 := by
      have e1 := eqpd (!c)
      rw [card_insert_of_notMem pn,card_union_of_disjoint dLM,cL]
      omega
    have hasY : F.Has c Y 5 := by
      by_contra no
      obtain ⟨m,hm,mm⟩ := exists_max_image Y id ⟨p,mem_insert_self _ _⟩
      have st : ∃ d, F.Starts d K 5 m := by
        by_contra! none
        have mU : m ∈ L := by
          rcases mem_insert.mp hm with rfl | h
          · exact (none c (mp.mp hp).2.2).elim
          exact (mem_union.mp h).resolve_right fun h => none _ (mp.mp h).2.2
        have mW : m ∈ W := mw.mpr ⟨yk hm,(mu.mp (lu mU)).2,none⟩
        rcases split c m mW with h | h
        · exact (h.trans_le ((mem_filter.mp mU).2.trans_eq ys.symm)).false
        exact ((h.trans_le (zp c p hp)).not_ge (mm p (mem_insert_self _ _)))
      have := any K bal Y yk c no m hm (.inl ⟨mm,st⟩)
      omega
    obtain ⟨i,hi,e⟩ := hasY.ends (by decide)
    rcases mem_insert.mp hi with rfl | h
    · exact e
    rcases mem_union.mp h with h | h
    · exact ((mu.mp (lu h)).2 c (e.mono yk)).elim
    exact (clash c i (e.mono yk) (mp.mp h).2.2).elim
  · -- una marca termina una cinco-cadena del otro color con los otros cuatro en el núcleo
    intro q hq
    refine ⟨(mp.mp hq).2.2,?_⟩
    let Y := insert q (L ∪ P c)
    have qn : q ∉ L ∪ P c := fun h => (mem_union.mp h).elim
      (fun h => (disjoint_left.mp dLM h) hq) (fun h => (disjoint_left.mp dHM h) hq)
    have yk : Y ⊆ K := insert_subset (pk _ hq) ck
    have y24 : Y.card = 24 := by
      have e1 := eqpd c
      rw [card_insert_of_notMem qn,card_union_of_disjoint dLH,cL]
      omega
    have hasY : F.Has (!c) Y 5 := by
      by_contra no
      have := any K bal Y yk (!c) no s (mem_insert_of_mem sL)
        (.inl ⟨fun i hi => (mem_insert.mp hi).elim (fun h => h ▸ (Ms q hq).le) (cmax i),c,sc⟩)
      omega
    obtain ⟨i,hi,e⟩ := hasY.ends (by decide)
    rcases mem_insert.mp hi with rfl | h
    · exact e
    rcases mem_union.mp h with h | h
    · exact ((mu.mp (lu h)).2 _ (e.mono yk)).elim
    exact (clash (!c) i (e.mono yk) (by simpa using (mp.mp h).2.2)).elim
  · -- x = 3: |U| = |V| = 20 y W es vacío
    intro x3'
    have w0 : W.card = 0 := by omega
    have hw := card_eq_zero.mp w0
    refine ⟨U,uk,by omega,fun i hi => (mu.mp hi).2,fun i hi => ?_⟩
    by_contra! no
    have : i ∈ W := mw.mpr ⟨uk hi,(mu.mp hi).2,no⟩
    simp [hw] at this

end ES7.Frame

#print axioms ES7.Frame.equality46
