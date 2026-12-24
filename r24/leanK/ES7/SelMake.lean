import ES7.SelRealise
import ES7.Equality

/-! # De las configuraciones de `Equality.lean` a las selecciones `SelM`

`selS`: un conjunto sin cinco-cadenas de un color, cuyo último punto empieza una de ese color,
cumple la fórmula S. `Contact46.sel`: la configuración de 46 retenidos cumple la fórmula C. -/
noncomputable section
namespace ES7
open Finset Frame
variable {S : Finset Point} {F : Frame S} {K W : Finset ℝ} {c : Bool} {a : ℝ}

/-- Los puntos de un conjunto finito, en orden. -/
def listed (T : Finset ℝ) (i : ℕ) : ℝ := if h : i < T.card then T.orderEmbOfFin rfl ⟨i,h⟩ else 0

theorem listed_mem {T : Finset ℝ} {i : ℕ} (h : i < T.card) : listed T i ∈ T := by
  rw [listed,dite_eq_left h]; exact orderEmbOfFin_mem _ _ _
theorem listed_lt {T : Finset ℝ} {i j : ℕ} (ij : i < j) (h : j < T.card) :
    listed T i < listed T j := by
  rw [listed,listed,dite_eq_left (ij.trans h),dite_eq_left h]
  exact (T.orderEmbOfFin rfl).strictMono ij
theorem listed_onto {T : Finset ℝ} {x : ℝ} (h : x ∈ T) : ∃ i < T.card, listed T i = x := by
  have e : Set.range (T.orderEmbOfFin rfl) = ↑T := range_orderEmbOfFin T rfl
  obtain ⟨k,hk⟩ := (show x ∈ Set.range (T.orderEmbOfFin rfl) from e.symm ▸ (show x ∈ (↑T : Set ℝ) from h))
  exact ⟨k.val,k.isLt,by rw [listed,dite_eq_left k.isLt]; exact hk⟩

/-- El penúltimo punto de una cinco-cadena llega al último con rango 3. -/
theorem Frame.Ends.rank {T : Finset ℝ} {y : ℝ} (sub : T ⊆ F.Q) (h : F.Ends c T 5 y) :
    ∃ x ∈ T, x < y ∧ F.inc T c 3 x y := by
  obtain ⟨U,us,sz,ch,yu,mx⟩ := h
  obtain ⟨x,a,b,d,e,P,rfl⟩ := unpack5 (Subset.trans us sub) sz ch
  have eq := (P.span.2.2 _ yu).2.antisymm (mx _ P.span.2.1)
  subst e
  have mem : ∀ t ∈ ({x,a,b,d,y} : Finset ℝ), t ∈ T := fun _ h => us h
  exact ⟨d,mem d (by simp),P.lef,((inc.zero.next (mem x (by simp)) P.lab P.tabd).next
    (mem a (by simp)) P.lbd P.tbde).next (mem b (by simp)) P.lde P.tdef⟩

theorem Frame.Balanced.sub {V : Finset ℝ} (bal : F.Balanced K) (h : V ⊆ K) : F.Balanced V :=
  ⟨Subset.trans h bal.1,fun d hh => bal.2 d (hh.mono h)⟩

/-- Los cuatro puntos que siguen al primero de una cinco-cadena. -/
theorem Frame.Starts.tail (st : F.Starts c K 5 a) : ∃ T ⊆ K, T.card = 4 ∧ (∀ i ∈ T, a < i) ∧
    (∀ i ∈ T, ∀ j ∈ T, i < j → F.turn c a i j) ∧
    ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → F.turn c i j k := by
  obtain ⟨U,us,sz,ch,au,mn⟩ := st
  have er : ∀ {i}, i ∈ U.erase a → i ∈ U := fun h => (mem_erase.mp h).2
  have lt : ∀ i ∈ U.erase a, a < i := fun i h =>
    (mn i (er h)).lt_of_ne (mem_erase.mp h).1.symm
  exact ⟨U.erase a,fun i h => us (er h),by rw [card_erase_of_mem au,sz],lt,
    fun i hi j hj ij => ch a au i (er hi) j (er hj) (lt i hi) ij,
    fun i hi j hj k hk ij jk => ch i (er hi) j (er hj) k (er hk) ij jk⟩

/-- **Familia S.** `c` es el color de las cinco-cadenas que sí puede haber en `W`. -/
theorem selS (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K) (wk : W ⊆ K)
    (ha : a ∈ W) (mx : ∀ i ∈ W, i ≤ a) (st : F.Starts (!c) K 5 a) (no : ¬ F.Has (!c) W 5)
    {s h : ℕ} (hs : W.card = s) (hh : ∃ H ⊆ W, H.card = h ∧ ∀ i ∈ W, i ∈ H ↔ F.Ends c W 5 i)
    (big : 4 ≤ s) (le : h ≤ 40) : Nonempty (SelM ⟨.S,s,h⟩) := by
  obtain ⟨H,hw,hcard,hmem⟩ := hh
  obtain ⟨T,tk,tcard,ta,t2,t3⟩ := st.tail
  have wq := Subset.trans wk bal.1
  have back : ∀ d, ∀ y ∈ W, F.Ends d (W ∪ T) 5 y → F.Ends d W 5 y := by
    rintro d y hy ⟨U,us,sz,ch,yu,mm⟩
    refine ⟨U,fun i hi => ?_,sz,ch,yu,mm⟩
    exact (mem_union.mp (us hi)).resolve_right fun h =>
      ((ta i h).trans_le (mm i hi)).not_ge (mx y hy)
  have hle : h ≤ s := hs ▸ hcard ▸ card_le_card hw
  exact ⟨{
    S := S, gp := gp, avoid := avoid, F := F, c := c, V := W ∪ T
    bal := bal.sub (union_subset wk tk)
    L := W \ H, hi := listed H, mr := fun _ => 0, tl := listed T, a := a
    task := .inl rfl
    small := by
      show 20 + h + 0 + 4 ≤ 64
      omega
    LV := fun i hi => mem_union_left _ (mem_sdiff.mp hi).1
    hiV := fun i hi => mem_union_left _ (hw (listed_mem (hcard ▸ hi)))
    mkV := fun i hi => absurd hi (Nat.not_lt_zero i)
    tlV := fun i hi => mem_union_right _ (listed_mem (tcard ▸ hi))
    cover := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · by_cases xh : x ∈ H
        · obtain ⟨i,hi,e⟩ := listed_onto xh
          exact .inr (.inl ⟨i,hcard ▸ hi,e⟩)
        exact .inl (mem_sdiff.mpr ⟨h,xh⟩)
      obtain ⟨i,hi,e⟩ := listed_onto h
      exact .inr (.inr (.inr ⟨i,tcard ▸ hi,e⟩))
    hiL := fun i hi h => (mem_sdiff.mp h).2 (listed_mem (hcard ▸ hi))
    mkL := fun i hi => absurd hi (Nat.not_lt_zero i)
    himk := fun i _ j hj => absurd hj (Nat.not_lt_zero j)
    hiLt := fun i j ij hj => listed_lt ij (hcard ▸ hj)
    mkLt := fun i j _ hj => absurd hj (Nat.not_lt_zero j)
    tlLt := fun i j ij hj => listed_lt ij (tcard ▸ hj)
    Lcard := by rw [card_sdiff_of_subset hw,hs,hcard]
    hsize := hle
    big := big
    aCore := by
      by_cases xh : a ∈ H
      · obtain ⟨i,hi,e⟩ := listed_onto xh
        exact .inr ⟨i,hcard ▸ hi,e⟩
      exact .inl (mem_sdiff.mpr ⟨ha,xh⟩)
    aL := fun x hx => mx x (mem_sdiff.mp hx).1
    aH := fun i hi => mx _ (hw (listed_mem (hcard ▸ hi)))
    aM := fun i hi => absurd hi (Nat.not_lt_zero i)
    aT := fun i hi => ta _ (listed_mem (tcard ▸ hi))
    lowNo := by
      intro x hx d e
      obtain ⟨xw,xh⟩ := mem_sdiff.mp hx
      have e := back d x xw e
      by_cases dc : d = c
      · exact xh ((hmem x xw).mpr (dc ▸ e))
      exact no ((Bool.eq_not.mpr dc) ▸ e.has)
    hiNo := fun i hi e => no (back _ _ (hw (listed_mem (hcard ▸ hi))) e).has
    mkNo := fun i hi => absurd hi (Nat.not_lt_zero i)
    hiWit := by
      intro i hi
      have m := listed_mem (T := H) (hcard ▸ hi)
      obtain ⟨x,xw,lt,r⟩ := ((hmem _ (hw m)).mp m).rank wq
      exact ⟨x,mem_union_left _ xw,lt,r.widen subset_union_left,fun h => by cases h⟩
    mkWit := fun i hi => absurd hi (Nat.not_lt_zero i)
    tailA := fun i j ij hj => by
      rw [ite_eq_left rfl]
      exact t2 _ (listed_mem (by omega)) _ (listed_mem (by omega)) (listed_lt ij (by omega))
    tailT := fun i j k ij jk hk => by
      rw [ite_eq_left rfl]
      exact t3 _ (listed_mem (by omega)) _ (listed_mem (by omega)) _ (listed_mem (by omega))
        (listed_lt ij (by omega)) (listed_lt jk (by omega))
    hi4 := fun h => by cases h
    mk4 := fun i j k l _ _ _ hl => absurd hl (Nat.not_lt_zero l)
    mkCap := fun h => by cases h
    msize := fun h => by cases h
    mFull := fun h => by cases h }⟩

/-- **Familia C.** -/
theorem Frame.Contact46.sel (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    {x : ℕ} (ct : F.Contact46 K c x) (le : x ≤ 20) : Nonempty (SelM ⟨.C,23,x⟩) := by
  obtain ⟨L,H,M,a,lk,hk,mk,dis,lc,hc,mc,_,x23,ac,amax,ast,am,lno,hp,mp⟩ := ct
  obtain ⟨T,tk,tcard,ta,t2,t3⟩ := ast.tail
  have clash : ∀ d i, F.Ends d K 5 i → F.Starts (!d) K 5 i → False := fun d i e s =>
    bal.disjoint gp (c := !d) (by simpa using e) s
  have core : L ∪ H ⊆ K := union_subset lk hk
  have he : ∀ i ∈ H, F.Ends c K 5 i := fun i hi =>
    (hp i hi).2.mono (insert_subset (hk hi) (union_subset lk mk))
  have me : ∀ i ∈ M, F.Ends (!c) K 5 i := fun i hi =>
    (mp i hi).2.mono (insert_subset (mk hi) core)
  have ms : ∀ i ∈ M, F.Starts (!c) K 5 i := fun i hi => (mp i hi).1
  have lm : ∀ i ∈ M, i ∉ L := fun i hi h => lno i h _ (me i hi)
  have hm : ∀ i ∈ H, i ∉ M := fun i hi h => clash c i (he i hi) (ms i h)
  let V := (L ∪ H) ∪ (M ∪ T)
  have vk : V ⊆ K := union_subset core (union_subset mk tk)
  have lV : L ⊆ V := fun i h => mem_union_left _ (mem_union_left _ h)
  have hV : H ⊆ V := fun i h => mem_union_left _ (mem_union_right _ h)
  have mV : M ⊆ V := fun i h => mem_union_right _ (mem_union_left _ h)
  have tV : T ⊆ V := fun i h => mem_union_right _ (mem_union_right _ h)
  have hl : ∀ {i}, i < x → listed H i ∈ H := fun h => listed_mem (hc ▸ h)
  have ml : ∀ {i}, i < x → listed M i ∈ M := fun h => listed_mem (mc ▸ h)
  have tl' : ∀ {i}, i < 4 → listed T i ∈ T := fun h => listed_mem (tcard ▸ h)
  have hlt : ∀ {i j}, i < j → j < x → listed H i < listed H j := fun ij h => listed_lt ij (hc ▸ h)
  have mlt : ∀ {i j}, i < j → j < x → listed M i < listed M j := fun ij h => listed_lt ij (mc ▸ h)
  have tlt : ∀ {i j}, i < j → j < 4 → listed T i < listed T j := fun ij h => listed_lt ij (tcard ▸ h)
  have onH : ∀ {y}, y ∈ H → ∃ i < x, listed H i = y := fun h => by
    obtain ⟨i,hi,e⟩ := listed_onto h; exact ⟨i,hc ▸ hi,e⟩
  exact ⟨{
    S := S, gp := gp, avoid := avoid, F := F, c := c, V := V
    bal := bal.sub vk
    L := L, hi := listed H, mr := listed M, tl := listed T, a := a
    task := .inr (.inl rfl)
    small := by
      show 20 + x + x + 4 ≤ 64
      omega
    LV := lV
    hiV := fun i hi => hV (hl hi)
    mkV := fun i hi => mV (ml hi)
    tlV := fun i hi => tV (tl' hi)
    cover := by
      intro y hy
      rcases mem_union.mp hy with h | h <;> rcases mem_union.mp h with h | h
      · exact .inl h
      · exact .inr (.inl (onH h))
      · obtain ⟨i,hi,e⟩ := listed_onto h
        exact .inr (.inr (.inl ⟨i,mc ▸ hi,e⟩))
      obtain ⟨i,hi,e⟩ := listed_onto h
      exact .inr (.inr (.inr ⟨i,tcard ▸ hi,e⟩))
    hiL := fun i hi h => disjoint_left.mp dis h (hl hi)
    mkL := fun i hi => lm _ (ml hi)
    himk := fun i hi j hj e => hm _ (hl hi) (e ▸ ml hj)
    hiLt := fun i j ij hj => hlt ij hj
    mkLt := fun i j ij hj => mlt ij hj
    tlLt := fun i j ij hj => tlt ij hj
    Lcard := lc
    hsize := x23
    big := by show 4 ≤ 23; omega
    aCore := (mem_union.mp ac).imp id onH
    aL := fun y hy => amax y (mem_union_left _ hy)
    aH := fun i hi => amax _ (mem_union_right _ (hl hi))
    aM := fun i hi => am _ (ml hi)
    aT := fun i hi => ta _ (tl' hi)
    lowNo := fun y hy d e => lno y hy d (e.mono vk)
    hiNo := fun i hi e => bal.disjoint gp (e.mono vk) (hp _ (hl hi)).1
    mkNo := fun i hi e => clash c _ (e.mono vk) (ms _ (ml hi))
    hiWit := by
      intro i hi
      have m : listed H i ∈ H := hl hi
      have sub : insert (listed H i) (L ∪ M) ⊆ V := insert_subset (hV m) (union_subset lV mV)
      obtain ⟨y,yw,lt,r⟩ := (hp _ m).2.rank (Subset.trans sub (Subset.trans vk bal.1))
      refine ⟨y,sub yw,lt,r.widen sub,fun _ j hj e => ?_⟩
      have yH : y ∈ H := e ▸ hl hj
      rcases mem_insert.mp yw with h | h
      · exact lt.ne h
      rcases mem_union.mp h with h | h
      · exact disjoint_left.mp dis h yH
      exact hm y yH h
    mkWit := by
      intro i hi
      have m : listed M i ∈ M := ml hi
      have sub : insert (listed M i) (L ∪ H) ⊆ V := insert_subset (mV m) (union_subset lV hV)
      obtain ⟨y,yw,lt,r⟩ := (mp _ m).2.rank (Subset.trans sub (Subset.trans vk bal.1))
      refine ⟨y,?_,lt,r.widen sub⟩
      rcases mem_insert.mp yw with h | h
      · exact (lt.ne h).elim
      exact (mem_union.mp h).imp id onH
    tailA := fun i j ij hj => by
      rw [ite_eq_right (fun h => by cases h)]
      exact t2 _ (tl' (by omega)) _ (tl' hj) (tlt ij hj)
    tailT := fun i j k ij jk hk => by
      rw [ite_eq_right (fun h => by cases h)]
      exact t3 _ (tl' (by omega)) _ (tl' (by omega)) _ (tl' hk) (tlt ij (by omega)) (tlt jk hk)
    hi4 := fun _ i j k l ij jk kl hl' h => by
      have hl' : l < x := hl'
      have mi := hl (show i < x by omega); have mj := hl (show j < x by omega)
      have mk' := hl (show k < x by omega); have ml' := hl hl'
      exact PassD.no_four gp bal (he _ mi) (hp _ ml').1 (hk mi) (hk mj) (hk mk') (hk ml')
        (hlt ij (by omega)) (hlt jk (by omega)) (hlt kl hl') h.1 h.2
    mk4 := fun i j k l ij jk kl hl' h => by
      have hl' : l < x := hl'
      have mi := ml (show i < x by omega); have mj := ml (show j < x by omega)
      have mk' := ml (show k < x by omega); have ml' := ml hl'
      exact PassD.no_four gp bal (c := !c) (me _ mi) (ms _ ml') (mk mi) (mk mj) (mk mk') (mk ml')
        (mlt ij (by omega)) (mlt jk (by omega)) (mlt kl hl') (by simpa using h.1)
        (by simpa using h.2)
    mkCap := fun h => by cases h
    msize := fun h => by cases h
    mFull := fun h => by cases h }⟩

/-- Veinte puntos sin cinco-cadenas cuyo último empieza una: fórmula S sin altos. -/
theorem selS20 (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K) (wk : W ⊆ K)
    (sz : W.card = 20) (ha : a ∈ W) (mx : ∀ i ∈ W, i ≤ a) (none : ∀ e, ¬ F.Has e W 5)
    (st : ∃ d, F.Starts d K 5 a) : Nonempty (SelM ⟨.S,20,0⟩) := by
  obtain ⟨d,sd⟩ := st
  exact selS gp avoid bal (c := !d) wk ha mx (by simpa using sd) (none _) sz
    ⟨∅,empty_subset _,card_empty,fun i _ => iff_of_false (notMem_empty i) fun e => none _ e.has⟩
    (by decide) (by decide)

/-- Tres puntos de paso: veinte puntos que no terminan ninguna cinco-cadena, el último empieza
alguna. -/
theorem Frame.Contact46.Tight.sel (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (bal : F.Balanced K) (t : Contact46.Tight F K) : Nonempty (SelM ⟨.S,20,0⟩) := by
  obtain ⟨L,lk,lc,no,st⟩ := t
  obtain ⟨a,ha,mx⟩ := exists_max_image L id (card_pos.mp (by omega))
  refine selS20 gp avoid bal lk lc ha mx (fun e h => ?_) (st a ha)
  obtain ⟨i,hi,e'⟩ := h.ends (by decide)
  exact no i hi e (e'.mono lk)

/-- **Familia M**: el núcleo, cuatro puntos de paso del otro color en tapa como marcas y los cuatro
puntos finales. Los altos son los puntos del núcleo que terminan una cinco-copa dentro de la
selección. Hace falta x ≥ 7 para encontrar las cuatro marcas, y S20 sin altos para la cláusula
que excluye un último punto bajo. -/
theorem Frame.Contact46.selM (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K)
    (u3 : Sym.Unsat (GenM.blocks ⟨.S,20,0⟩)) {x : ℕ} (ct : F.Contact46 K c x) (x7 : 7 ≤ x) :
    ∃ h ≤ x, Nonempty (SelM ⟨.M,23,h⟩) := by
  classical
  obtain ⟨L,H,M,a,lk,hk,mk,dis,lc,hc,mc,_,x23,ac,amax,ast,am,lno,hp,mp⟩ := ct
  obtain ⟨T,tk,tcard,ta,t2,t3⟩ := ast.tail
  have clash : ∀ d i, F.Ends d K 5 i → F.Starts (!d) K 5 i → False := fun d i e s =>
    bal.disjoint gp (c := !d) (by simpa using e) s
  have core : L ∪ H ⊆ K := union_subset lk hk
  have me : ∀ i ∈ M, F.Ends (!c) K 5 i := fun i hi =>
    (mp i hi).2.mono (insert_subset (mk hi) core)
  have ms : ∀ i ∈ M, F.Starts (!c) K 5 i := fun i hi => (mp i hi).1
  have hs : ∀ i ∈ H, F.Starts c K 5 i := fun i hi => (hp i hi).1
  have he : ∀ i ∈ H, F.Ends c K 5 i := fun i hi =>
    (hp i hi).2.mono (insert_subset (hk hi) (union_subset lk mk))
  have qcore : ∀ y ∈ M, y ∉ L ∪ H := fun y hy h => (mem_union.mp h).elim
    (fun h => lno y h _ (me y hy)) (fun h => clash c y (he y h) (ms y hy))
  -- cuatro marcas en tapa
  have no4 : ¬ F.Has c M 4 := by
    rintro ⟨X,xs,sz,ch⟩
    have m : ∀ i < 4, listed X i ∈ X := fun i h => listed_mem (sz ▸ h)
    have l : ∀ i j, i < j → j < 4 → listed X i < listed X j := fun i j ij h => listed_lt ij (sz ▸ h)
    have mm : ∀ i < 4, listed X i ∈ K := fun i h => mk (xs (m i h))
    have u1 := ch _ (m 0 (by decide)) _ (m 1 (by decide)) _ (m 2 (by decide))
      (l 0 1 (by decide) (by decide)) (l 1 2 (by decide) (by decide))
    have u2 := ch _ (m 1 (by decide)) _ (m 2 (by decide)) _ (m 3 (by decide))
      (l 1 2 (by decide) (by decide)) (l 2 3 (by decide) (by decide))
    exact PassD.no_four gp bal (c := !c) (me _ (xs (m 0 (by decide)))) (ms _ (xs (m 3 (by decide))))
      (mm 0 (by decide)) (mm 1 (by decide)) (mm 2 (by decide)) (mm 3 (by decide))
      (l 0 1 (by decide) (by decide)) (l 1 2 (by decide) (by decide)) (l 2 3 (by decide) (by decide))
      (by simpa using u1) (by simpa using u2)
  have has4 : F.Has (!c) M 4 := by
    by_contra no
    have := cup_cap gp (Subset.trans mk bal.1) 2 2 no4 no
    have h6 : Nat.choose (2+2) 2 = 6 := by decide
    omega
  obtain ⟨Q,qs,qc,qch⟩ := has4
  have q4 : ∀ {i}, i < 4 → listed Q i ∈ Q := fun h => listed_mem (qc ▸ h)
  have qlt : ∀ {i j}, i < j → j < 4 → listed Q i < listed Q j := fun ij h => listed_lt ij (qc ▸ h)
  have t4 : ∀ {i}, i < 4 → listed T i ∈ T := fun h => listed_mem (tcard ▸ h)
  have tlt : ∀ {i j}, i < j → j < 4 → listed T i < listed T j := fun ij h => listed_lt ij (tcard ▸ h)
  let V := (L ∪ H) ∪ (Q ∪ T)
  have vk : V ⊆ K := union_subset core (union_subset (Subset.trans qs mk) tk)
  have cV : L ∪ H ⊆ V := subset_union_left
  have qV : Q ⊆ V := fun i h => mem_union_right _ (mem_union_left _ h)
  have tV : T ⊆ V := fun i h => mem_union_right _ (mem_union_right _ h)
  let Hs := (L ∪ H).filter fun i => F.Ends c V 5 i
  have hsc : Hs ⊆ L ∪ H := filter_subset _ _
  have hsH : Hs ⊆ H := fun i hi => by
    obtain ⟨ic,e⟩ := mem_filter.mp hi
    rcases mem_union.mp ic with h | h
    · exact (lno i h c (e.mono vk)).elim
    · exact h
  let L' := (L ∪ H) \ Hs
  have l'c : L' ⊆ L ∪ H := sdiff_subset
  have ccard : (L ∪ H).card = 23 := by rw [card_union_of_disjoint dis,lc,hc]; omega
  have hle : Hs.card ≤ x := hc ▸ card_le_card hsH
  have nm : GenM.nMark ⟨.M,23,Hs.card⟩ = 4 := rfl
  have lowNo : ∀ y ∈ L', ∀ d, ¬ F.Ends d V 5 y := by
    intro y hy d e
    obtain ⟨yc,yh⟩ := mem_sdiff.mp hy
    by_cases dc : d = c
    · subst dc; exact yh (mem_filter.mpr ⟨yc,e⟩)
    have dn : d = !c := Bool.eq_not.mpr dc
    rcases mem_union.mp yc with h | h
    · exact lno y h d (e.mono vk)
    · exact clash d y (e.mono vk) (by rw [dn]; simpa using hs y h)
  refine ⟨Hs.card,hle,⟨{
    S := S, gp := gp, avoid := avoid, F := F, c := c, V := V
    bal := bal.sub vk
    L := L', hi := listed Hs, mr := listed Q, tl := listed T, a := a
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
        · obtain ⟨i,hi,e⟩ := listed_onto yh
          exact .inr (.inl ⟨i,hi,e⟩)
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
    Lcard := by rw [card_sdiff_of_subset hsc,ccard]
    hsize := by show Hs.card ≤ 23; omega
    big := by show 4 ≤ 23; omega
    aCore := by
      by_cases xh : a ∈ Hs
      · obtain ⟨i,hi,e⟩ := listed_onto xh
        exact .inr ⟨i,hi,e⟩
      exact .inl (mem_sdiff.mpr ⟨ac,xh⟩)
    aL := fun y hy => amax y (l'c hy)
    aH := fun i hi => amax _ (hsc (listed_mem hi))
    aM := fun i hi => am _ (qs (q4 hi))
    aT := fun i hi => ta _ (t4 hi)
    lowNo := lowNo
    hiNo := fun i hi e => clash (!c) _ (e.mono vk) (by simpa using hs _ (hsH (listed_mem hi)))
    mkNo := fun i hi e => clash c _ (e.mono vk) (ms _ (qs (q4 hi)))
    hiWit := by
      intro i hi
      have e := (mem_filter.mp (listed_mem (T := Hs) hi)).2
      obtain ⟨y,yv,lt,r⟩ := e.rank (Subset.trans vk bal.1)
      exact ⟨y,yv,lt,r,fun h => by cases h⟩
    mkWit := by
      intro i hi
      have m : listed Q i ∈ M := qs (q4 hi)
      have sub : insert (listed Q i) (L ∪ H) ⊆ V := insert_subset (qV (q4 hi)) cV
      obtain ⟨y,yw,lt,r⟩ := (mp _ m).2.rank (Subset.trans sub (Subset.trans vk bal.1))
      refine ⟨y,?_,lt,r.widen sub⟩
      rcases mem_insert.mp yw with h | h
      · exact (lt.ne h).elim
      by_cases yh : y ∈ Hs
      · obtain ⟨j,hj,e⟩ := listed_onto yh
        exact .inr ⟨j,hj,e⟩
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
      have l20 : L'.card = 20 := by
        rw [card_sdiff_of_subset hsc,ccard]
        change Hs.card + 20 = 23 at e
        omega
      have none : ∀ d, ¬ F.Has d L' 5 := fun d hh => by
        obtain ⟨y,hy,ey⟩ := hh.ends (by decide)
        exact lowNo y hy d (ey.mono (fun i h => cV (l'c h)))
      obtain ⟨D⟩ := selS20 gp avoid bal (Subset.trans l'c core) l20 ha'
        (fun y hy => amax y (l'c hy)) none ⟨c,ast⟩
      obtain ⟨v,hv⟩ := D.realise
      exact u3 v hv }⟩⟩

end ES7

#print axioms ES7.selS
#print axioms ES7.Frame.Contact46.sel
#print axioms ES7.Frame.Contact46.Tight.sel
#print axioms ES7.Frame.Contact46.selM
