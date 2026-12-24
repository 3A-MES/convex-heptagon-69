import ES7.SelR
import ES7.Main45
import ES7.PassXY

/-! # Las refutaciones de los 45 puntos a partir de sus fórmulas (camino a 69)

`Formulas69` reúne las fórmulas que hay que certificar. De ellas sale `Refs45`, y con el contexto
`Ctx`, que un conjunto tiene como mucho 44 puntos (`Main45.lean`). Faltan fórmulas por calcular y
todos los certificados. No es un resultado. -/
noncomputable section
open scoped Classical
namespace ES7
open Finset Frame
variable {S : Finset Point} {F : Frame S} {K : Finset ℝ}

/-- Marcas que van antes que todos los altos: las b primeras y, con seis marcas, al menos tres (`tres_antes`). -/
def antesF (h a : ℕ) : ℕ :=
  if a = 6 then max (h - 1 - a) 3 else max (h - 1 - a) 1

structure Formulas69 : Prop where
  /-- Fórmulas de marcas: (3..5, 4), (3..6, 5) y (3..7, 6). -/
  marks : ∀ h m, 4 ≤ m → m ≤ 6 → 3 ≤ h → h ≤ m + 1 →
    Sym.Unsat (GenR.blocks ⟨h,m,0,0,0,false,false,false,23,4,false,0⟩)
  /-- Cuatro marcas genéricas, con 3 y 4 altos. -/
  vm : ∀ h, 3 ≤ h → h ≤ 4 → Sym.Unsat (GenF.blocks ⟨h,0,4,0,0,false,false,false,23,4,false,0⟩)
  /-- Caso F: F(h; a, b) con b = max(h-1-a, 1), salvo donde basta la fórmula de marcas. Con seis marcas se
  garantizan al menos tres antes de todos los altos. -/
  f : ∀ h a, 1 ≤ a → a ≤ 6 → 3 ≤ h → h ≤ 11 → h ≤ 2 * a + 1 → (a ≤ 3 ∨ a + 2 ≤ h) →
    Sym.Unsat (GenR.blocks ⟨h,a,0,max (h - 1 - a) 1,4,true,true,false,23,4,false,antesF h a⟩)
  /-- M23_h, 3 ≤ h ≤ 11, y S20 sin altos. -/
  m23 : ∀ h, 3 ≤ h → h ≤ 11 → Sym.Unsat (GenM.blocks ⟨.M,23,h⟩)
  s20 : Sym.Unsat (GenM.blocks ⟨.S,20,0⟩)
  /-- Bloques AB(19, 10). -/
  ab : Sym.Unsat (GenF.blocks ⟨0,0,0,0,0,false,false,false,19,10,true,0⟩)
  /-- Once puntos de paso de un color y doce del otro; el primero de todos, de cualquiera de los dos. -/
  d11 : ∀ b, Sym.Unsat (GenD.blocks ⟨11,12,b⟩)
  d12 : ∀ b, Sym.Unsat (GenD.blocks ⟨12,11,b⟩)

/-- Una configuración de marcas da los datos de `Build` sin posteriores. -/
theorem MarksCfg.build {c : Bool} {p m : ℕ} (X : Ctx F K) (h : MarksCfg F K c p m) (m6 : m ≤ 6) :
    ∃ C M Ty a, Build F K c C M ∅ ∅ Ty ∅ a false false 0 ∧ M.card = m ∧
      (C.filter (F.Ends c K 5)).card ≤ p ∧ F.Starts c K 5 a := by
  obtain ⟨C,M,a,ck,mk,cc,mc,aC,mx,st,no,ps,hi,mh⟩ := h
  obtain ⟨Ty,yk,yc,ya,y2,y3⟩ := st.tail
  refine ⟨C,M,Ty,a,?_,mc,hi,st⟩
  exact {
    gp := X.gp, avoid := X.avoid, bal := X.bal, ck := ck, mkK := mk, gk := empty_subset _
    pk := empty_subset _, yk := yk, tk := empty_subset _, cc := cc, aC := aC, mx := mx, no := no
    pass := ps, mh := mh, gh := by simp, mg := disjoint_empty_right _, ph := by simp, yc := yc
    ya := ya, y2 := y2, y3 := y3, plain := fun _ => ⟨rfl,rfl⟩, s2 := by simp, s3 := by simp
    fst := by simp, ant := fun i hi => absurd hi (Nat.not_lt_zero i), size := by simp; omega }

theorem VMarksCfg.build {c : Bool} {p m : ℕ} (X : Ctx F K) (h : VMarksCfg F K c p m) (m6 : m ≤ 6) :
    ∃ C G Ty a, Build F K c C ∅ G ∅ Ty ∅ a false false 0 ∧ G.card = m ∧
      (C.filter (F.Ends c K 5)).card ≤ p := by
  obtain ⟨C,M,a,ck,mk,cc,mc,aC,mx,st,no,ps,hi,mh⟩ := h
  obtain ⟨Ty,yk,yc,ya,y2,y3⟩ := st.tail
  refine ⟨C,M,Ty,a,?_,mc,hi⟩
  exact {
    gp := X.gp, avoid := X.avoid, bal := X.bal, ck := ck, mkK := empty_subset _, gk := mk
    pk := empty_subset _, yk := yk, tk := empty_subset _, cc := cc, aC := aC, mx := mx, no := no
    pass := ps, mh := by simp, gh := mh, mg := disjoint_empty_left _, ph := by simp, yc := yc
    ya := ya, y2 := y2, y3 := y3, plain := fun _ => ⟨rfl,rfl⟩, s2 := by simp, s3 := by simp
    fst := by simp, ant := fun i hi => absurd hi (Nat.not_lt_zero i), size := by simp; omega }

/-- Si hay una cuatro-cadena entre marcas, se eligen directamente esas cuatro.
    La cota de siete solo se usaba para encontrar la cadena. -/
theorem MarksCfg.fromChain {c : Bool} {p : ℕ} (X : Ctx F K)
    (u3 : Sym.Unsat (GenM.blocks ⟨.S,20,0⟩)) {C M : Finset ℝ} {a : ℝ}
    (ck : C ⊆ K) (mk : M ⊆ K) (cc : C.card = 23) (ac : a ∈ C)
    (amax : ∀ i ∈ C, i ≤ a) (ast : F.Starts c K 5 a)
    (no : ∀ i ∈ C, ¬ F.Ends (!c) K 5 i)
    (ps : ∀ i ∈ C, F.Ends c K 5 i → F.Starts c K 5 i)
    (hi : (C.filter (F.Ends c K 5)).card ≤ p)
    (mh : ∀ i ∈ M, i < a ∧ F.Ends (!c) (insert i C) 5 i ∧ F.Starts (!c) K 5 i)
    (has4 : F.Has (!c) M 4) : ∃ h ≤ p, Nonempty (SelM ⟨.M,23,h⟩) := by
  have gp := X.gp; have avoid := X.avoid; have bal := X.bal
  obtain ⟨T,tk,tcard,ta,t2,t3⟩ := ast.tail
  have clash : ∀ d i, F.Ends d K 5 i → F.Starts (!d) K 5 i → False := fun d i e s =>
    bal.disjoint gp (c := !d) (by simpa using e) s
  have me : ∀ i ∈ M, F.Ends (!c) K 5 i := fun i hi => (mh i hi).2.1.mono (insert_subset (mk hi) ck)
  have ms : ∀ i ∈ M, F.Starts (!c) K 5 i := fun i hi => (mh i hi).2.2
  have qcore : ∀ y ∈ M, y ∉ C := fun y hy h => no y h (me y hy)
  obtain ⟨Q,qs,qc,qch⟩ := has4
  have q4 : ∀ {i}, i < 4 → listed Q i ∈ Q := fun h => listed_mem (qc ▸ h)
  have qlt : ∀ {i j}, i < j → j < 4 → listed Q i < listed Q j := fun ij h => listed_lt ij (qc ▸ h)
  have t4 : ∀ {i}, i < 4 → listed T i ∈ T := fun h => listed_mem (tcard ▸ h)
  have tlt : ∀ {i j}, i < j → j < 4 → listed T i < listed T j := fun ij h => listed_lt ij (tcard ▸ h)
  let V := C ∪ (Q ∪ T)
  have vk : V ⊆ K := union_subset ck (union_subset (Subset.trans qs mk) tk)
  have cV : C ⊆ V := subset_union_left
  have qV : Q ⊆ V := fun i h => mem_union_right _ (mem_union_left _ h)
  have tV : T ⊆ V := fun i h => mem_union_right _ (mem_union_right _ h)
  let Hs := C.filter fun i => F.Ends c V 5 i
  have hsc : Hs ⊆ C := filter_subset _ _
  have hsH : ∀ i ∈ Hs, F.Ends c K 5 i := fun i hi => (mem_filter.mp hi).2.mono vk
  have hle : Hs.card ≤ p := (card_le_card fun i h => mem_filter.mpr ⟨hsc h,hsH i h⟩).trans hi
  have l'c : C \ Hs ⊆ C := sdiff_subset
  have h23 : Hs.card ≤ 23 := cc ▸ card_le_card hsc
  have lowNo : ∀ y ∈ C \ Hs, ∀ d, ¬ F.Ends d V 5 y := by
    intro y hy d e
    obtain ⟨yc,yh⟩ := mem_sdiff.mp hy
    by_cases dc : d = c
    · subst dc; exact yh (mem_filter.mpr ⟨yc,e⟩)
    exact no y yc ((Bool.eq_not.mpr dc) ▸ e.mono vk)
  have nm : GenM.nMark ⟨.M,23,Hs.card⟩ = 4 := rfl
  refine ⟨Hs.card,hle,⟨{
    S := S, gp := gp, avoid := avoid, F := F, c := c, V := V
    bal := bal.sub vk
    L := C \ Hs, hi := listed Hs, mr := listed Q, tl := listed T, a := a
    task := .inr (.inr rfl)
    small := by
      show 20 + Hs.card + 4 + 4 ≤ 64
      omega
    LV := fun i h => cV (l'c h)
    hiV := fun i h => cV (hsc (listed_mem h))
    mkV := fun i h => qV (q4 h)
    tlV := fun i h => tV (t4 h)
    cover := by
      intro y hy
      rcases mem_union.mp hy with h | h
      · by_cases yh : y ∈ Hs
        · exact .inr (.inl (listed_onto yh))
        exact .inl (mem_sdiff.mpr ⟨h,yh⟩)
      rcases mem_union.mp h with h | h
      · obtain ⟨i,hi,e⟩ := listed_onto h
        exact .inr (.inr (.inl ⟨i,by omega,e⟩))
      obtain ⟨i,hi,e⟩ := listed_onto h
      exact .inr (.inr (.inr ⟨i,tcard ▸ hi,e⟩))
    hiL := fun i hi h => (mem_sdiff.mp h).2 (listed_mem hi)
    mkL := fun i hi h => qcore _ (qs (q4 hi)) (l'c h)
    himk := fun i hi j hj e => qcore _ (qs (q4 hj)) (e ▸ hsc (listed_mem hi))
    hiLt := fun i j ij hj => listed_lt ij hj
    mkLt := fun i j ij hj => qlt ij hj
    tlLt := fun i j ij hj => tlt ij hj
    Lcard := by rw [card_sdiff_of_subset hsc,cc]
    hsize := h23
    big := by show 4 ≤ 23; omega
    aCore := by
      by_cases xh : a ∈ Hs
      · exact .inr (listed_onto xh)
      exact .inl (mem_sdiff.mpr ⟨ac,xh⟩)
    aL := fun y hy => amax y (l'c hy)
    aH := fun i hi => amax _ (hsc (listed_mem hi))
    aM := fun i hi => (mh _ (qs (q4 hi))).1
    aT := fun i hi => ta _ (t4 hi)
    lowNo := lowNo
    hiNo := fun i hi e => no _ (hsc (listed_mem hi)) (e.mono vk)
    mkNo := fun i hi e => clash c _ (e.mono vk) (ms _ (qs (q4 hi)))
    hiWit := by
      intro i hi
      have e := (mem_filter.mp (listed_mem (T := Hs) hi)).2
      obtain ⟨y,yv,lt,r⟩ := e.rank (Subset.trans vk bal.1)
      exact ⟨y,yv,lt,r,fun h => by cases h⟩
    mkWit := by
      intro i hi
      have m : listed Q i ∈ M := qs (q4 hi)
      have sub : insert (listed Q i) C ⊆ V := insert_subset (qV (q4 hi)) cV
      obtain ⟨y,yw,lt,r⟩ := (mh _ m).2.1.rank (Subset.trans sub (Subset.trans vk bal.1))
      refine ⟨y,?_,lt,r.widen sub⟩
      rcases mem_insert.mp yw with h | h
      · exact (lt.ne h).elim
      by_cases yh : y ∈ Hs
      · exact .inr (listed_onto yh)
      exact .inl (mem_sdiff.mpr ⟨h,yh⟩)
    tailA := fun i j ij hj => by
      rw [ite_eq_right (fun h => by cases h)]
      exact t2 _ (t4 (by omega)) _ (t4 hj) (tlt ij hj)
    tailT := fun i j k ij jk hk => by
      rw [ite_eq_right (fun h => by cases h)]
      exact t3 _ (t4 (by omega)) _ (t4 (by omega)) _ (t4 hk) (tlt ij (by omega)) (tlt jk hk)
    hi4 := fun h => by cases h
    mk4 := fun i j k l ij jk kl hl h => h.1.flip (qch _ (q4 (by omega)) _ (q4 (by omega)) _
      (q4 (by omega)) (qlt ij (by omega)) (qlt jk (by omega)))
    mkCap := fun _ i j k ij jk hk => qch _ (q4 (by omega)) _ (q4 (by omega)) _ (q4 hk)
      (qlt ij (by omega)) (qlt jk hk)
    msize := fun _ => rfl
    mFull := by
      intro _ e ha'
      have l20 : (C \ Hs).card = 20 := by
        rw [card_sdiff_of_subset hsc,cc]
        change Hs.card + 20 = 23 at e
        omega
      have none : ∀ d, ¬ F.Has d (C \ Hs) 5 := fun d hh => by
        obtain ⟨y,hy,ey⟩ := hh.ends (by decide)
        exact lowNo y hy d (ey.mono (fun i h => cV (l'c h)))
      obtain ⟨D⟩ := selS20 gp avoid bal (Subset.trans l'c ck) l20 ha'
        (fun y hy => amax y (l'c hy)) none ⟨c,ast⟩
      obtain ⟨v,hv⟩ := D.realise
      exact u3 v hv }⟩⟩

/-- **Familia M con siete marcas o más**: cuatro están en tapa. -/
theorem MarksCfg.selM {c : Bool} {p m : ℕ} (X : Ctx F K) (u3 : Sym.Unsat (GenM.blocks ⟨.S,20,0⟩))
    (cfg : MarksCfg F K c p m) (m7 : 7 ≤ m) : ∃ h ≤ p, Nonempty (SelM ⟨.M,23,h⟩) := by
  obtain ⟨C,M,a,ck,mk,cc,mc,ac,amax,ast,no,ps,hi,mh⟩ := cfg
  have gp := X.gp; have bal := X.bal
  have me : ∀ i ∈ M, F.Ends (!c) K 5 i := fun i hi => (mh i hi).2.1.mono (insert_subset (mk hi) ck)
  have ms : ∀ i ∈ M, F.Starts (!c) K 5 i := fun i hi => (mh i hi).2.2
  have no4 : ¬ F.Has c M 4 := by
    rintro ⟨Y,xs,sz,ch⟩
    have m : ∀ i < 4, listed Y i ∈ Y := fun i h => listed_mem (sz ▸ h)
    have l : ∀ i j, i < j → j < 4 → listed Y i < listed Y j := fun i j ij h => listed_lt ij (sz ▸ h)
    have mm : ∀ i < 4, listed Y i ∈ K := fun i h => mk (xs (m i h))
    have u1 := ch _ (m 0 (by decide)) _ (m 1 (by decide)) _ (m 2 (by decide))
      (l 0 1 (by decide) (by decide)) (l 1 2 (by decide) (by decide))
    have u2 := ch _ (m 1 (by decide)) _ (m 2 (by decide)) _ (m 3 (by decide))
      (l 1 2 (by decide) (by decide)) (l 2 3 (by decide) (by decide))
    exact PassD.no_four gp bal (c := !c) (me _ (xs (m 0 (by decide)))) (ms _ (xs (m 3 (by decide))))
      (mm 0 (by decide)) (mm 1 (by decide)) (mm 2 (by decide)) (mm 3 (by decide))
      (l 0 1 (by decide) (by decide)) (l 1 2 (by decide) (by decide)) (l 2 3 (by decide) (by decide))
      (by simpa using u1) (by simpa using u2)
  have has4 : F.Has (!c) M 4 := by
    by_contra n
    have := cup_cap gp (Subset.trans mk bal.1) 2 2 no4 n
    have h6 : Nat.choose (2+2) 2 = 6 := by decide
    omega
  exact MarksCfg.fromChain X u3 ck mk cc ac amax ast no ps hi mh has4

/-- **Bloques.** Diecinueve puntos que no terminan ninguna cinco-cadena y después diez que no
empiezan ninguna. -/
theorem ABCfg.sel (X : Ctx F K) (h : ABCfg F K) :
    Nonempty (SelF ⟨0,0,0,0,0,false,false,false,19,10,true,0⟩) := by
  obtain ⟨A₀,B₀,ak₀,bk₀,lt₀,ae₀,bs₀,ac₀,bc₀⟩ := h
  obtain ⟨A,as,ac⟩ := exists_subset_card_eq ac₀
  obtain ⟨B,bs,bc⟩ := exists_subset_card_eq bc₀
  have ak := Subset.trans as ak₀; have bk := Subset.trans bs bk₀
  obtain ⟨a,ha,mx⟩ := exists_max_image A id (card_pos.mp (by omega))
  have vk : A ∪ B ⊆ K := union_subset ak bk
  have n0 : ∀ {P : Prop} {i : ℕ}, i < 0 → P := fun h => absurd h (Nat.not_lt_zero _)
  have hm : ∀ {i}, i < 10 → listed B i ∈ B := fun h => listed_mem (bc ▸ h)
  have ab : ∀ i ∈ B, a < i := fun i hi => lt₀ a (as ha) i (bs hi)
  have on : ∀ {x}, x ∈ B → ∃ i < 10, listed B i = x := fun h => by
    obtain ⟨i,hi,e⟩ := listed_onto h; exact ⟨i,bc ▸ hi,e⟩
  exact ⟨{
    S := S, gp := X.gp, avoid := X.avoid, F := F, c := true, V := A ∪ B, bal := X.bal.sub vk
    L := A, hi := fun _ => 0, mr := fun _ => 0, vk := fun _ => 0, ps := fun _ => 0
    ex := listed B, ne := 10, t2 := fun _ => 0, Ty := B, a := a
    small := by decide, neLe := le_rfl, neMz := fun _ => rfl
    LV := subset_union_left, hiV := fun _ h => n0 h, mkV := fun _ h => n0 h, vkV := fun _ h => n0 h
    psV := fun _ h => n0 h, exV := fun i h => mem_union_right _ (hm h), t2V := fun _ h => n0 h
    cover := fun x hx => (mem_union.mp hx).imp id fun h =>
      .inr (.inr (.inr (.inr (.inl (on h)))))
    hiL := fun _ h => n0 h, mkL := fun _ h => n0 h, vkL := fun _ h => n0 h
    himk := fun _ h => n0 h, hivk := fun _ h => n0 h, mkvk := fun _ h => n0 h
    psex := fun _ h => n0 h, ext2 := fun _ _ _ h => n0 h
    hiLt := fun _ _ _ h => n0 h, mkLt := fun _ _ _ h => n0 h, vkLt := fun _ _ _ h => n0 h
    psLt := fun _ _ _ h => n0 h, exLt := fun i j ij h => listed_lt ij (bc ▸ h)
    t2Lt := fun _ _ _ h => n0 h, pst2 := fun _ h => n0 h
    Lcard := ac, hsize := by show 0 ≤ 19; omega, big := by show 4 ≤ 19; omega
    aCore := .inl ha, aL := mx, aH := fun _ h => n0 h, aM := fun _ h => n0 h
    aK := fun _ h => n0 h, aP := fun _ h => n0 h, aE := fun i h => ab _ (hm h)
    aT2 := fun _ h => n0 h, lowNo := fun x hx d e => ae₀ x (as hx) d (e.mono vk)
    hiNo := fun _ h => n0 h, mkNo := fun _ h => n0 h, psNo := fun _ h => n0 h
    hiWit := fun _ h => n0 h, mkWit := fun _ h => n0 h, vkWit := fun _ h => n0 h
    psWit := fun _ h => n0 h, TyV := subset_union_right, TyNe := card_pos.mp (by omega)
    nadaMz := fun _ => rfl, TyCard := fun h => by cases h
    tailNo := fun _ d h => by
      obtain ⟨i,hi,e⟩ := h.starts (by decide)
      exact bs₀ i (bs hi) d (e.mono bk)
    TyA := ab, tailA := fun h => (by cases h), tailT := fun h => (by cases h)
    TyEx := fun i h => hm h, TyIn := fun x hx => .inr (.inl (on hx)), t2Post := fun h => n0 h
    t2Cap := fun _ _ _ h => n0 h, t2T := fun _ _ _ _ _ h => n0 h
    hi4 := fun _ _ _ _ _ _ _ h => n0 h
    mp4 := fun x _ _ _ hx => by rcases hx with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> exact n0 h
    first := fun h => by cases h
    early := fun _ h => n0 h }⟩

/-- Siete triples de siete puntos ordenados. Los enlaces 3456 y 2456
    viven en el sufijo, los otros cinco en el prefijo (índices desde cero). -/
private theorem ciclo7 {A B C D E G H : Prop}
    (ab : A ↔ ¬ B) (bc : B ↔ ¬ C) (cd : C ↔ ¬ D) (de : D ↔ ¬ E)
    (ge : G ↔ ¬ E) (hg : H ↔ ¬ G) (ah : A ↔ ¬ H) : False := by
  have dg : D ↔ G := de.trans ge.symm
  have ch : C ↔ H := cd.trans ((not_congr dg).trans hg.symm)
  have ba : B ↔ A := bc.trans ((not_congr ch).trans ah.symm)
  have aa : A ↔ ¬ A := ab.trans (not_congr ba)
  have n : ¬ A := fun h => (aa.mp h) h
  exact n (aa.mpr n)

/-- Con seis marcas y un posterior, la tercera marca es anterior a todos los altos.
    Para las dos aristas que usan el posterior basta que la tercera no sea anterior.
    No se cuenta ningún alto como si fuese obligatoriamente el primero de PP. -/
theorem tres_antes {c : Bool} {T M Ps : Finset ℝ} {y s : ℝ} (X : Ctx F K)
    (tk : T ⊆ K) (mk : M ⊆ K) (m6 : M.card = 6)
    (mh : ∀ i ∈ M, i < y ∧ F.Ends c (insert i T) 5 i ∧ F.Starts c K 5 i)
    (sP : s ∈ Ps) (sk : s ∈ K) (ys : y < s) (st : F.Starts c K 5 s)
    (cut : MarkRule F K (!c) T (M ∪ Ps) y) :
    ∀ i < 3, ∀ w ∈ T, F.Ends (!c) K 5 w → listed M i < w := by
  let u : ℕ → ℝ := fun i => if i < 6 then listed M i else s
  have early : ∀ i, i < 6 → u i = listed M i := fun i h => if_pos h
  have mem : ∀ i, i < 6 → u i ∈ M := by
    intro i hi
    rw [early i hi]
    exact listed_mem (by omega)
  have tail : ∀ i, i ≤ 6 → u i ∈ insert s M := by
    intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · show s ∈ insert s M
      exact mem_insert_self _ _
    exact mem_insert.mpr (.inr (mem i lt))
  have mono : ∀ i j, i < j → j ≤ 6 → u i < u j := by
    intro i j ij hj
    rcases hj.eq_or_lt with rfl | h
    · exact (mh _ (mem i ij)).1.trans ys
    rw [early i (by omega),early j h]
    exact listed_lt ij (by omega)
  intro r hr w hw ew
  rw [← early r (by omega)]
  by_contra hn
  let col := fun i j k => F.turn (!c) (u i) (u j) (u k)
  have link : ∀ i j k l, i < j → j < k → k < l → l ≤ 6 → (l < 6 ∨ 2 ≤ i) →
      (col i j k ↔ ¬ col j k l) := by
    intro i j k l ij jk kl hl a
    have mi := mem i (by omega)
    have mj := mem j (by omega)
    have mk' := mem k (by omega)
    have ml := tail l hl
    have sl : u l ∈ K ∧ F.Starts c K 5 (u l) := by
      rcases mem_insert.mp ml with eq | inside
      · rw [eq]; exact ⟨sk,st⟩
      exact ⟨mk inside,(mh _ inside).2.2⟩
    have ij' := mono i j ij (by omega)
    have jk' := mono j k jk (by omega)
    have kl' := mono k l kl hl
    constructor
    · exact fun t v => PassD.no_four X.gp X.bal
        ((mh _ mi).2.1.mono (insert_subset (mk mi) tk)) sl.2
        (mk mi) (mk mj) (mk mk') sl.1 ij' jk' kl' t v
    intro n
    have up : insert s M ⊆ M ∪ Ps := insert_subset (mem_union_right _ sP) subset_union_left
    refine Or.resolve_right (cut _ (mem_union_left _ mi) _ (mem_union_left _ mj) _ (mem_union_left _ mk')
      _ (up ml) ij' jk' kl' ?_) n
    rcases a with a | a
    · exact .inl (mh _ (mem l a)).1
    refine .inr fun h => hn (lt_of_le_of_lt ?_ (h w hw ew))
    rcases (show r ≤ i by omega).eq_or_lt with eq | lt
    · exact le_of_eq (congrArg u eq)
    exact (mono _ _ lt (by omega)).le
  exact ciclo7 (link 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (link 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (link 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide))
    (link 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide))
    (link 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide))
    (link 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide))
    (link 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))

namespace Formulas69
variable (U : Formulas69)
include U

/-- M23 excluye cuatro marcas en cadena, aun cuando la familia de marcas tenga menos de siete. -/
theorem noMarkChain (X : Ctx F K) (c : Bool) (ne : (PP F K (!c)).Nonempty)
    (tt : (TT F K (!c)).card = 23) (q : (PP F K (!c)).card ≤ 11) :
    ¬ F.Has c ((PP F K c).filter (· < yy F K (!c))) 4 := by
  intro ch
  have yT := X.yy_TT (!c) ne
  have mx : ∀ i ∈ TT F K (!c), i ≤ yy F K (!c) := fun i h => (mem_TT.mp h).2
  have st : F.Starts (!c) K 5 (yy F K (!c)) := by
    obtain ⟨d,h⟩ := X.LS_starts (X.yy_mem (!c) ne)
    by_cases dc : d = c
    · rw [dc] at h
      have := X.TT_same (!c) ne (by simpa using h)
      omega
    rwa [Bool.eq_not.mpr dc] at h
  have no : ∀ i ∈ TT F K (!c), ¬ F.Ends (!(!c)) K 5 i := fun _ h => X.TT_ends (!c) h
  have ps : ∀ i ∈ TT F K (!c), F.Ends (!c) K 5 i → F.Starts (!c) K 5 i :=
    fun i h e => (mem_PP.mp (X.TT_pass (!c) h e)).2.2
  have hi : ((TT F K (!c)).filter (F.Ends (!c) K 5)).card ≤ 11 :=
    (card_le_card fun i h => X.TT_pass (!c) (mem_filter.mp h).1 (mem_filter.mp h).2).trans q
  have mh : ∀ i ∈ (PP F K c).filter (· < yy F K (!c)), i < yy F K (!c) ∧
      F.Ends (!(!c)) (insert i (TT F K (!c))) 5 i ∧ F.Starts (!(!c)) K 5 i := by
    intro i hi
    obtain ⟨hp,lt⟩ := mem_filter.mp hi
    have out : i ∉ TT F K (!c) := fun t => no i t (by simpa using (mem_PP.mp hp).2.1)
    exact ⟨lt,X.mark_end (X.TT_sub (!c)) tt yT mx st no (PP_sub c hp) out lt,
      by simpa using (mem_PP.mp hp).2.2⟩
  obtain ⟨h,h11,⟨D⟩⟩ := MarksCfg.fromChain X U.s20 (X.TT_sub (!c))
    (Subset.trans (filter_subset _ _) (PP_sub c)) tt yT mx st no ps hi mh (by simpa using ch)
  have names : 23 - h ≤ 20 := D.names_le
  obtain ⟨v,hv⟩ := D.realise
  exact U.m23 h (by omega) h11 v hv

theorem noMarks (X : Ctx F K) (c : Bool) (p m : ℕ) (m4 : 4 ≤ m) (p11 : p ≤ 11)
    (h : 7 ≤ m ∨ p ≤ m + 1) : ¬ MarksCfg F K c p m := by
  intro cfg
  rcases Nat.lt_or_ge m 7 with s | b
  · obtain ⟨C,M,Ty,a,B,mc,hi,st⟩ := MarksCfg.build X cfg (by omega)
    have g3 := B.highs_ge; have le := B.highs_le
    by_cases ch : F.Has (!c) M 4
    · obtain ⟨h,hp,⟨D⟩⟩ := MarksCfg.fromChain X U.s20 B.ck B.mkK B.cc B.aC B.mx st B.no B.pass hi B.mh ch
      have lo : 23 - h ≤ 20 := D.names_le
      obtain ⟨v,hv⟩ := D.realise
      exact U.m23 h (by omega) (by omega) v hv
    obtain ⟨v,hv⟩ := B.realiseR (by
      rw [union_empty]; exact markRule_of_no4 X.gp (Subset.trans B.mkK X.bal.1) ch) false
    refine U.marks _ m m4 (by omega) g3 (by omega) v ?_
    simpa [mc] using hv
  obtain ⟨h,hp,⟨D⟩⟩ := MarksCfg.selM X U.s20 cfg b
  have lo : 23 - h ≤ 20 := D.names_le
  obtain ⟨v,hv⟩ := D.realise
  exact U.m23 h (by omega) (by omega) v hv

theorem noVMarks (X : Ctx F K) (c : Bool) (p : ℕ) (p4 : p ≤ 4) : ¬ VMarksCfg F K c p 4 := by
  intro cfg
  obtain ⟨C,G,Ty,a,B,gc,hi⟩ := VMarksCfg.build X cfg (by omega)
  have g3 := B.highs_ge; have le := B.highs_le
  obtain ⟨D⟩ := B.sel false
  obtain ⟨v,hv⟩ := D.realise
  refine U.vm _ g3 (by omega) v ?_
  simpa [gc] using hv

theorem noCaseF (X : Ctx F K) (c : Bool) (a b k : ℕ) (a1 : 1 ≤ a) (a6 : a ≤ 6) (b1 : 1 ≤ b)
    (bk : b ≤ k) (ab : a + b ≤ 10) : ¬ FCfg F K c a b k := by
  rintro ⟨T,Mk,Ps,y,f,s,tk,mk,pk,tc,mc,pc,yT,mx,yst,no,ps,hi,mh,fm,fmin,fhi,ph,sP,smax,ke,cut⟩
  have ba : b ≤ a := (bk.trans ke).trans ((card_filter_le _ _).trans mc.le)
  obtain ⟨Ty,yk,yc,ya,y2,y3⟩ := yst.tail
  obtain ⟨T2,t2k,t2c,t2a,t22,t23⟩ := (ph s sP).2.2.tail
  -- los altos no dependen de los posteriores
  set h := (Build.highs F (!c) T Mk ∅).card with hh
  have hle : h ≤ a + b + 1 := by
    refine (card_le_card fun i hi => ?_).trans hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.mono
      (union_subset (union_subset tk mk) (empty_subset _))⟩
  obtain ⟨P',sP',pP,pc'⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr sP)
    (show ({s} : Finset ℝ).card ≤ max (h - 1 - a) 1 by rw [card_singleton]; omega)
    (show max (h - 1 - a) 1 ≤ Ps.card by omega)
  have sp := singleton_subset_iff.mp sP'
  -- las primeras marcas, antes que todos los altos
  have first' : ∀ i < max (h - 1 - a) 1, i < Mk.card → ∀ x ∈ T, F.Ends (!c) K 5 x → listed Mk i < x := by
    intro i hi _ x hx e
    have down : ∀ u ∈ Mk, ∀ v ∈ Mk.filter (fun i => ∀ j ∈ T, F.Ends (!c) K 5 j → i < j), u ≤ v →
        u ∈ Mk.filter (fun i => ∀ j ∈ T, F.Ends (!c) K 5 j → i < j) := fun u hu v hv le =>
      mem_filter.mpr ⟨hu,fun j hj ej => le.trans_lt ((mem_filter.mp hv).2 j hj ej)⟩
    have bound : max (h - 1 - a) 1 ≤ b := by omega
    exact (mem_filter.mp (listed_low down (filter_subset _ _)
      ((hi.trans_le bound).trans_le (bk.trans ke)))).2 x hx e
  have earlier : ∀ i < antesF h a, i < Mk.card → ∀ x ∈ T, F.Ends (!c) K 5 x → listed Mk i < x := by
    intro i lt im
    by_cases small : i < max (h - 1 - a) 1
    · exact first' i small im
    have e : a = 6 := by
      by_contra n
      simp only [antesF,if_neg n] at lt
      exact small lt
    simp only [antesF,if_pos e] at lt
    exact tres_antes X tk mk (mc.trans e) mh sP (pk sP) (ph s sP).1 (ph s sP).2.2 cut i (by omega)
  have B : Build F K (!c) T Mk ∅ P' Ty T2 y true true (antesF h a) := {
    gp := X.gp, avoid := X.avoid, bal := X.bal, ck := tk, mkK := mk, gk := empty_subset _
    pk := Subset.trans pP pk, yk := yk, tk := t2k, cc := tc, aC := yT, mx := mx
    no := fun i hi => by simpa using no i hi
    pass := ps, mh := fun i hi => by simpa using mh i hi, gh := by simp
    mg := disjoint_empty_right _, ph := fun i hi => by simpa using ph i (pP hi), yc := yc
    ya := ya, y2 := y2, y3 := y3, plain := by simp
    s2 := fun _ => ⟨s,sp,fun i hi => smax i (pP hi),t2a,by simpa using t22⟩
    s3 := by simpa using t23
    fst := fun _ => ⟨f,fm,fmin,by simp,fhi⟩
    ant := earlier
    size := by simp only [card_empty]; omega }
  have g3 : 3 ≤ h := B.highs_ge
  by_cases small : a ≤ 3 ∨ a + 2 ≤ h
  · obtain ⟨v,hv⟩ := B.realiseR (cut.mono (union_subset_union_right pP)) false
    refine U.f h a a1 a6 g3 (by omega) (by omega) small v ?_
    simpa [mc,pc',t2c,← hh] using hv
  have B' : Build F K (!c) T Mk ∅ ∅ Ty ∅ y false false 0 := {
    B with
    pk := empty_subset _, tk := empty_subset _, ph := by simp, plain := fun _ => ⟨rfl,rfl⟩
    s2 := by simp, s3 := by simp, fst := by simp
    ant := fun i hi => absurd hi (Nat.not_lt_zero i), size := by simp; omega }
  obtain ⟨v,hv⟩ := B'.realiseR (by rw [union_empty]; exact cut.mono subset_union_left) false
  refine U.marks h a (by omega) a6 g3 (by omega) v ?_
  simpa [mc,← hh] using hv

theorem noPass (X : Ctx F K) (c : Bool) : (PP F K c).card < 11 ∨ (PP F K (!c)).card < 12 :=
  pass_bound_xy (by decide) (by decide) X.gp X.avoid X.bal (c := c) U.d11 U.d12 (PP_sub c)
    (PP_sub (!c)) (fun _ h => (mem_PP.mp h).2) (fun _ h => (mem_PP.mp h).2)

theorem noBlocks (X : Ctx F K) : ¬ ABCfg F K := fun h => by
  obtain ⟨D⟩ := ABCfg.sel X h
  obtain ⟨v,hv⟩ := D.realise
  exact U.ab v hv

/-- **`Refs45` a partir de las fórmulas.** -/
theorem refs : Refs45 where
  clean := fun _ _ _ X => U.noMarkChain X
  marks := fun _ _ _ X => U.noMarks X
  vmarks := fun _ _ _ X => U.noVMarks X
  blocks := fun _ _ _ X => U.noBlocks X
  caseF := fun _ _ _ X => U.noCaseF X
  pass := fun _ _ _ X => U.noPass X

end Formulas69
end ES7
#print axioms ES7.Formulas69.refs
