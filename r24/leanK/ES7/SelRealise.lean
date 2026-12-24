import ES7.SelFirst

/-! # Las selecciones cumplen las familias S, C y M de `../genM/GenM.lean`

Predecesores extremos, crecimiento de rangos, caminos y paquetes de cuatro puntos, y el montaje:
`SelM.realise`. Sigue a `GPivotIn`, `GGrow`, `GPaths`, `GPacket` y `GRealise` de `../leanG/ES7/`
(Codex, a partir de Ali Uyar, MIT). -/
noncomputable section
namespace ES7.SelGood
open GenM Sym
variable {p : Par} (D : SelM p) {i j k l r x y : ℕ} {b : Bool}

/-! ### Predecesores extremos -/

theorem lowerI (h : D.I b i j r) {s : ℕ} (le : s ≤ r) : D.I b i j s := by
  obtain ⟨x,_,y,_,lab⟩ := D.hasLabel h.1
  exact (D.rank_iff b lab _).mpr (le.trans ((D.rank_iff b lab _).mp h))

theorem initPivot (c : Bool) (br : r ∈ upto 1 (min 3 (maximum p j c) + 1))
    (cond : (isLow j || (isHigh p j && c) || (full p && isMark p j && !c)) = true)
    (a : D.active j) : ∃ i, D.I c i j (r-1) := by
  have range := mem_upto.mp br
  simp only [Bool.or_eq_true,Bool.and_eq_true,isLow,isHigh,isMark,decide_eq_true_eq,
    Bool.not_eq_true'] at cond
  rcases cond with (low | ⟨high,rfl⟩) | ⟨⟨_,mk⟩,rfl⟩
  · cases c
    · rw [capExtent p low] at range
      obtain ⟨i,_,_,h⟩ := D.hitSome (r := 0) (s := r-1) a ((D.cell a low (by decide)).mpr (by omega))
      exact ⟨i,h⟩
    have h := (lowExtent p low (show r-1 < 4 by omega)).mp (by omega)
    obtain ⟨i,_,h,_⟩ := D.hitSome (r := r-1) (s := 0) a ((D.cell a low h.1).mpr h.2)
    exact ⟨i,h⟩
  · obtain ⟨i,_,h,_⟩ := highIn D high.1 high.2
    exact ⟨i,lowerI D h (by omega)⟩
  obtain ⟨i,_,h⟩ := markIn D mk.1 mk.2
  exact ⟨i,lowerI D h (by omega)⟩

def sources (t : Tabs p) (c : Bool) (j r : ℕ) : List ℕ :=
  (if j < pre p then prefix' p else names p).filter fun i => i != j && !isF (t.I c i j r)

theorem srcLt {t : Tabs p} {c : Bool} (u : i ∈ sources t c j r) : i < N p := by
  have v := (List.mem_filter.mp u).1
  split at v
  · exact (List.mem_range.mp v).trans_le (Nat.le_add_right _ _)
  exact List.mem_range.mp v

theorem pivotChoice (t : Tabs p) (c : Bool) (lj : j < N p) (pr : 1 ≤ r) (lr : r ≤ 4)
    (ex : ∃ i, D.pivot c j (r-1) i) :
    Holds (val D) ((sources t c j r).map fun i => pos (.extreme c j r i)) := by
  obtain ⟨i,q⟩ := ex
  have g := q.1.1
  have li := D.activeLt g.1
  have nf := notF D ((rI D t c li lj pr (by omega)).mpr q.1)
  rw [hMap]
  refine ⟨i,List.mem_filter.mpr ⟨?_,by simp [D.lne g,nf]⟩,q⟩
  split
  next lt => exact List.mem_range.mpr (D.prev g lt)
  exact List.mem_range.mpr li

theorem extremeBlock (t : Tabs p) (j : ℕ) (lj : j < N p) : Good (val D) (bExtreme t j) := by
  unfold bExtreme
  rw [Good.flat]
  intro c _
  rw [Good.flat]
  intro r hr
  have br := mem_upto.mp hr
  dsimp only
  split
  · exact Good.empty _
  have ll : ∀ l ∈ (names p).filter (fun l => l != j && !isF (t.I c j l (r+1))), l < N p :=
    fun _ m => List.mem_range.mp (List.mem_filter.mp m).1
  have rq : ∀ i, reads (val D) (pos (.extreme c j r i)) ↔ D.pivot c j (r-1) i := fun _ => Iff.rfl
  rw [Good.append,Good.flat]
  constructor
  · intro i hi
    have li := srcLt (t := t) (c := c) (j := j) (r := r) hi
    rw [Good.append,Good.append,Good.flat]
    refine ⟨⟨Good.decl _ _,?_⟩,?_⟩
    · simp only [addG,hCons,hNil,rNeg,rq,or_false,rI D t c li lj br.1 (by omega)]
      exact imp_iff_not_or.mp fun q => q.1
    intro l hl
    split
    · simp only [addG,hCons,hNil,rNeg,rq,or_false,rSign D,
        rS D t c lj (ll l hl) (show r < 7 by omega)]
      exact imp_iff_not_or.mp fun q => imp_iff_not_or.mp fun u =>
        q.2 l (by rw [show r-1+1 = r by omega]; exact u)
    exact Good.empty _
  split
  next cond =>
    rw [addG,hCons,rNeg,rActive D lj]
    exact imp_iff_not_or.mp fun a => pivotChoice D t c lj br.1 (by omega)
      (D.choosePivot (initPivot D c hr cond a))
  rw [Good.flat]
  intro l hl
  rw [addG,hCons,rNeg,rS D t c lj (ll l hl) (by omega)]
  apply imp_iff_not_or.mp
  intro u
  obtain ⟨i,h,_⟩ := D.attainable (r := r-1) (b := c) (j := j) (k := l)
    (by rw [show r-1+1 = r by omega]; exact u)
  exact pivotChoice D t c lj br.1 (by omega) (D.choosePivot ⟨i,h⟩)

/-! ### Crecimiento -/

theorem growBlock (t : Tabs p) (li : i < N p) (lj : j < N p) (ll : l < N p) :
    Good (val D) (bGrow t i j l) := by
  have late : late p = false := by rcases D.task with t | t | t <;> simp [GenM.late,t]
  rw [bGrow,Good.append,Good.flat,late]
  refine ⟨?_,by simp⟩
  intro c _
  rw [Good.flat]
  intro r hr
  have br := mem_upto.mp hr
  rw [Good.append]
  constructor
  · simp only [addG,hCons,hNil,rNeg,or_false,rSign D,rL D t _ ll,
      rI D t c li lj br.1 (by omega),rS D t c lj ll (show r < 7 by omega)]
    refine imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => imp_iff_not_or.mp fun m => ?_
    have := a.2.next (D.mem a.1.1) a.1.2.2 ((D.sgn c a.1 g).mp m)
    rw [show r-1+1 = r by omega] at this
    exact ⟨g,this⟩
  split
  · simp only [Good.append,addG,hCons,hNil,rNeg,or_false,rSign D,rL D t _ ll,rL D t _ lj,
      rI D t c li lj br.1 (by omega),rI D t c li ll br.1 (by omega)]
    constructor
    · refine imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => imp_iff_not_or.mp fun m => ?_
      exact ⟨D.trans a.1 g,a.2.raise D.VQ (D.inQ a.1.1) (D.inQ g.1) (D.inQ g.2.1) a.1.2.2 g.2.2
        ((D.sgn c a.1 g).mp m)⟩
    refine imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => imp_iff_not_or.mp fun h => ?_
    refine or_iff_not_imp_left.mpr fun m => ⟨g,?_⟩
    have m := (D.sgn (!c) g h).mp (D.sign_not.mpr m)
    rw [D.g_not] at m
    exact a.2.lower D.gp D.VQ (D.inQ g.1) (D.inQ h.1) (D.inQ h.2.1) g.2.2 h.2.2 m
  exact Good.empty _

/-! ### Caminos -/

theorem pathsBlock (t : Tabs p) (lj : j < N p) (ll : l < N p) (i : ℕ) :
    Good (val D) (bPaths t i j l) := by
  rw [bPaths,Good.flat]
  intro c _
  split
  · exact Good.empty _
  have r4 : reads (val D) (pos (.four c i j l)) ↔ D.live i j ∧ D.live j l ∧
      ∃ x ∈ D.V, D.F.Path4 (D.g c) (D.pt i) x (D.pt j) (D.pt l) := Iff.rfl
  have r5 : reads (val D) (pos (.ends c i l)) ↔
      ∃ x y, D.F.Path4 (D.g c) (D.pt i) x y (D.pt l) := Iff.rfl
  simp only [Good.append,Good.decl,true_and,and_true,addG,hCons,hNil,rNeg,r4,r5,or_false,
    rL D t _ lj,rI D t c lj ll (by decide : 1 ≤ 3) (by decide),rSign D,← imp_iff_not_or]
  refine ⟨⟨⟨fun h => h.1,?_⟩,?_⟩,?_⟩
  · rintro ⟨u,v,x,hx,P⟩
    exact ⟨v,(Frame.inc.zero.next (D.mem u.1) P.lab P.tabd).next hx P.lbd P.tbde⟩
  · rintro ⟨u,v,x,_,P⟩
    exact (D.sgn c u v).mpr (Frame.join P.ma P.mb P.md P.me P.lab P.lbd P.lde P.tabd P.tbde).2
  · rintro ⟨_,_,x,_,P⟩
    exact ⟨x,_,P⟩

/-! ### Cuatro puntos -/

theorem packetBlock (t : Tabs p) (reach : Bool → ℕ → ℕ → Bool) (i : ℕ) (lj : j < N p)
    (lk : k < N p) (ll : l < N p) : Good (val D) (bPacket t reach i j k l) := by
  have r4 : ∀ c i j l, reads (val D) (pos (.four c i j l)) ↔ D.live i j ∧ D.live j l ∧
      ∃ x ∈ D.V, D.F.Path4 (D.g c) (D.pt i) x (D.pt j) (D.pt l) := fun _ _ _ _ => Iff.rfl
  have r5 : ∀ c i l, reads (val D) (pos (.ends c i l)) ↔
      ∃ x y, D.F.Path4 (D.g c) (D.pt i) x y (D.pt l) := fun _ _ _ => Iff.rfl
  have T1 : ∀ i j k, D.T i j k ↔ D.sign true i j k := fun _ _ _ => by simp [SelM.sign]
  have T0 : ∀ i j k, ¬ D.T i j k ↔ D.sign false i j k := fun _ _ _ => by simp [SelM.sign]
  simp only [bPacket,Good.append,Good.flat]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · simp only [addG,hCons,hNil,rNeg,or_false,rTurn D,rL D t _ lj,rL D t _ lk,rL D t _ ll,
      ← imp_iff_not_or]
    intro a b d u
    rw [← or_comm,← imp_iff_not_or]
    exact fun w => (T1 _ _ _).mpr (D.join' true a b d ((T1 _ _ _).mp u) ((T1 _ _ _).mp w)).1
  · simp only [addG,hCons,hNil,rNeg,or_false,rTurn D,rL D t _ lj,rL D t _ lk,rL D t _ ll,
      ← imp_iff_not_or]
    intro a b d
    refine or_iff_not_imp_left.mpr fun u v => ?_
    by_contra w
    exact (T0 _ _ _).mpr (D.join' false a b d ((T0 _ _ _).mp u) ((T0 _ _ _).mp w)).1 v
  · simp only [addG,hCons,hNil,rNeg,or_false,rTurn D,rL D t _ lj,rL D t _ lk,rL D t _ ll,
      ← imp_iff_not_or]
    intro a b d u
    rw [← or_comm,← imp_iff_not_or]
    exact fun w => (T1 _ _ _).mpr (D.skip' true a b d ((T1 _ _ _).mp u) ((T1 _ _ _).mp w))
  · simp only [addG,hCons,hNil,rNeg,or_false,rTurn D,rL D t _ lj,rL D t _ lk,rL D t _ ll,
      ← imp_iff_not_or]
    intro a b d
    refine or_iff_not_imp_left.mpr fun u v => ?_
    by_contra w
    exact (T0 _ _ _).mpr (D.skip' false a b d ((T0 _ _ _).mp u) ((T0 _ _ _).mp w)) v
  · intro c _
    constructor
    · split
      · simp only [addG,hCons,hNil,rNeg,r4,or_false,rSign D,rL D t _ lj,rL D t _ lk,rL D t _ ll,
          ← imp_iff_not_or]
        intro a b d u v
        exact ⟨D.trans a b,d,D.pt j,D.mem b.1,D.inQ a.1,D.inQ b.1,D.inQ d.1,D.inQ d.2.1,
          a.2.2,b.2.2,d.2.2,(D.sgn c a b).mp u,(D.sgn c b d).mp v⟩
      exact Good.empty _
    split
    · simp only [addG,hCons,hNil,rNeg,r4,r5,or_false,rSign D,rL D t _ ll,← imp_iff_not_or]
      rintro ⟨_,b,x,_,P⟩ d v ⟨y,z,Q⟩
      rw [D.g_not] at Q
      exact Frame.clash54 D.avoid (show D.F.Path5 (D.g c) (D.pt i) x (D.pt j) (D.pt k) (D.pt l) from
        ⟨P.ma,P.mb,P.md,P.me,D.inQ d.2.1,P.lab,P.lbd,P.lde,d.2.2,P.tabd,P.tbde,(D.sgn c b d).mp v⟩) Q
    exact Good.empty _

/-! ### Montaje -/

theorem pairIn (q : (i,j) ∈ pairs p) : i < N p ∧ j < N p := by
  obtain ⟨xs,hxs,m⟩ := List.mem_flatMap.mp q
  split at m
  next a b =>
    have la := comboIn hxs a (by simp)
    have lb := comboIn hxs b (by simp)
    simp at m
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  simp at m

theorem tripleIn {t : Tabs p} (q : (i,j,l) ∈ triples t) : i < N p ∧ j < N p ∧ l < N p := by
  obtain ⟨xs,hxs,m⟩ := List.mem_flatMap.mp q
  exact permIn (comboIn hxs) (List.mem_filter.mp m).1

theorem firstBlock : Good (val D) [.decl .tru,.clause [T]] := by
  intro c hc
  simp only [List.mem_cons,reduceCtorEq,Ev.clause.injEq,List.not_mem_nil,or_false,false_or] at hc
  subst hc
  exact ⟨T,by simp,rT D⟩

theorem fullBlock : Good (val D) (bFull p) := by
  unfold bFull
  split
  next h =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rcases D.task with t | t | t
    · rw [t] at h; simp at h
    · rw [t] at h; simp at h
    rw [Good.flat]
    intro i hi
    have li : i < 20 := List.mem_range.mp hi
    rw [addG,hCons,rNeg]
    left
    intro h'
    obtain ⟨ai,_,e⟩ := h'
    exact D.mFull t h.2 (e ▸ (D.ptLow ai li).1)
  exact Good.empty _

include D in
theorem lateBlocks (t : Tabs p) : bLate t = [] := by
  unfold bLate
  rcases D.task with h | h | h <;> simp [GenM.late,h]

end SelGood

open SelGood GenM Sym in
/-- **Enlace de las familias S, C y M.** No usa ninguna refutación ni certificado. -/
theorem SelM.realise {p : GenM.Par} (D : SelM p) : ∃ v, Sym.Input (GenM.blocks p) v := by
  refine ⟨val D,Input.of_blocks _ ?_⟩
  unfold blocks
  dsimp only
  rw [lateBlocks D]
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_cons,List.append_nil,
    List.not_mem_nil,false_imp_iff,implies_true,and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨firstBlock D,activeBlock D⟩,?_⟩,?_⟩,cupsBlock D⟩,?_⟩,someLastBlock D⟩,?_⟩,
    ⟨witnessBlock D _,directBlock D _⟩⟩,fullBlock D⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · intro g hg
    split
    next i j =>
      have sub := (combo hg).2
      have ord := List.pairwise_lt_range.sublist sub
      simp at ord
      exact liveBlock D ord (comboIn hg j (by simp))
    exact Good.empty _
  · exact fun g hg => turnBlock D _ g hg
  · exact fun i hi => lastBlock D _ i hi
  · rintro ⟨i,j⟩ m
    exact incBlock D _ (pairIn m).1 (pairIn m).2
  · exact fun j m => extremeBlock D _ j (List.mem_range.mp m)
  · rintro ⟨i,j,l⟩ m
    obtain ⟨li,lj,ll⟩ := tripleIn m
    exact growBlock D _ li lj ll
  · rintro ⟨i,j,l⟩ m
    obtain ⟨_,lj,ll⟩ := tripleIn m
    exact pathsBlock D _ lj ll i
  intro g hg
  rw [Good.flat]
  intro o ho
  split
  next i j k l =>
    have sub : ∀ z ∈ [i,j,k,l], z < N p := fun z h => comboIn hg z ((mem_orders ho).1 z h)
    exact packetBlock D _ _ i (sub _ (by simp)) (sub _ (by simp)) (sub _ (by simp))
  exact Good.empty _

end ES7

#print axioms ES7.SelM.realise
