import ES7.SelRead

/-! # Cláusulas de presencia, orden, final y rangos de las familias S y C

Sigue a `GPresent`, `GLive`, `GCups`, `GLast`, `GInc` y `GWitness` de `../leanG/ES7/` (Codex). -/
noncomputable section
namespace ES7.SelGood
open GenM Sym
variable {p : Par} (D : SelM p) {i j k l r x y : ℕ} {b : Bool}

/-! ### Bajos ocupados -/

theorem rCount (i j : ℕ) : reads (val D) (cntBefore i j) ↔ D.count i j := by
  have le := D.prefixLeIdx i
  unfold cntBefore
  split
  next z => rw [beq_iff_eq.mp z]; exact iff_of_true (rT D) (Nat.zero_le _)
  next z =>
    have z : j ≠ 0 := by simpa using z
    split
    next lt =>
      rw [rPos]
      change D.count (i-1+1) j ↔ _
      rw [show i-1+1 = i by omega]
    next lt => exact iff_of_false (rF D) fun h => by unfold SelM.count at h; omega

theorem rLow (li : i < 20) : reads (val D) (GenM.active i) ↔ i ∈ D.names := by
  simp [GenM.active,isLow,li,val]

theorem row (i j : ℕ) (li : i < 20) (pj : 1 ≤ j) :
    let y := if j ≤ i+1 then pos (.count i j) else F
    let x := GenM.active i
    Good (val D) ((if j ≤ i+1 then [Ev.decl (.count i j)] else []) ++
      add [(cntBefore i j).neg, y] ++ add [(cntBefore i (j-1)).neg, x.neg, y] ++
      add [y.neg, cntBefore i j, cntBefore i (j-1)] ++ add [y.neg, cntBefore i j, x]) := by
  have le := D.prefixLeIdx (i+1)
  have ry : reads (val D) (if j ≤ i+1 then pos (.count i j) else F) ↔ D.count (i+1) j := by
    split
    · exact Iff.rfl
    exact iff_of_false (rF D) fun h => by unfold SelM.count at h; omega
  obtain ⟨up,same⟩ := D.addRow i
  dsimp only
  simp only [Good.append,Good.branch,Good.decl,Good.empty,implies_true,and_self,true_and,addG,
    hCons,hNil,or_false,rNeg,ry,rLow D li,rCount D]
  unfold SelM.count
  by_cases u : i ∈ D.names
  · have := up u
    simp only [u,not_true_eq_false,false_or,or_true,and_true]
    omega
  have := same u
  simp only [u,not_false_eq_true,true_or,or_true,and_true,or_false]
  omega

theorem countBlock : Good (val D) (bCount (p.size - p.h)) := by
  have cd := D.names_card
  have fin := D.finalCount
  have le := D.names_le
  unfold bCount
  split
  next eq =>
    have eq := beq_iff_eq.mp eq
    have full : D.names = Finset.range 20 := by
      apply Finset.eq_of_subset_of_card_le (fun _ h => Finset.mem_range.mpr (D.below h))
      rw [Finset.card_range]; omega
    rw [Good.flat]
    intro i hi
    have li : i < 20 := List.mem_range.mp hi
    rw [addG,hCons,rLow D li,full]
    exact .inl (Finset.mem_range.mpr li)
  split
  next eq =>
    have eq := beq_iff_eq.mp eq
    have := D.initial.1
    rw [Finset.card_eq_zero.mp (cd.trans eq)] at this
    simp at this
  dsimp only
  rw [Good.append,Good.append,Good.flat]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [Good.flat]
    exact fun j hj => row D i j (List.mem_range.mp hi) (mem_upto.mp hj).1
  · rw [addG,hCons,rCount]
    exact .inl fin.ge
  split
  · rw [addG,hCons,rNeg,rCount]
    exact .inl fun h => by unfold SelM.count at h; omega
  exact Good.empty _

theorem activeBlock : Good (val D) (bActive p) := by
  have de : Good (val D) (low.map fun i => Ev.decl (.occupied i)) := by simp [Good]
  unfold bActive
  simp only [Good.append,de,addG,hCons,hNil,or_false,countBlock D,true_and,and_true,
    rLow D (by decide : 0 < 20),rLow D (by decide : 1 < 20),rLow D (by decide : 2 < 20),
    rLow D (by decide : 3 < 20)]
  exact ⟨⟨D.initial.1,D.initial.2.1⟩,D.initial.2.2⟩

/-! ### Orden y transitividad -/

theorem liveOne (li : i < N p) (lj : j < N p) (ne : i ≠ j) : Good (val D) (bLive1 p i j) := by
  unfold bLive1
  dsimp only
  split
  · exact Good.empty _
  have rg : reads (val D) (pos (.live i j)) ↔ D.live i j := Iff.rfl
  simp only [Good.append,Good.decl,true_and,addG,hCons,hNil,or_false,rNeg,rg,
    rActive D li,rActive D lj]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · exact imp_iff_not_or.mp fun g => g.1
  · exact imp_iff_not_or.mp fun g => g.2.1
  · exact imp_iff_not_or.mp fun g => (rOrd D g.1 g.2.1 ne).mpr g.2.2
  · exact imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun b =>
      imp_iff_not_or.mp fun o => ⟨a,b,(rOrd D a b ne).mp o⟩
  split
  next none =>
    simp only [addG,hCons,hNil,or_false,rNeg,rg]
    intro g
    obtain ⟨x,_,y,_,lab⟩ := D.hasLabel g
    have := inAllowed D lab
    simp [List.isEmpty_iff.mp none] at this
  exact Good.empty _

theorem liveBlock (ij : i < j) (lj : j < N p) : Good (val D) (bLive p i j) := by
  have li := ij.trans lj
  unfold bLive
  rw [Good.append,Good.append]
  exact ⟨⟨by split <;> simp,liveOne D li lj ij.ne⟩,liveOne D lj li ij.ne'⟩

theorem permIn {g : List ℕ} {n : ℕ} (hg : ∀ i ∈ g, i < n) (q : (i,j,l) ∈ perms3 g) :
    i < n ∧ j < n ∧ l < n := by
  unfold perms3 at q
  split at q
  next a b c =>
    have la := hg a (by simp)
    have lb := hg b (by simp)
    have lc := hg c (by simp)
    simp at q
    rcases q with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ⟨by assumption,by assumption,by assumption⟩
  simp at q

theorem comboIn {n : ℕ} {g : List ℕ} (hg : g ∈ combs n (names p)) : ∀ i ∈ g, i < N p :=
  fun _ hi => List.mem_range.mp ((combo hg).2.subset hi)

theorem turnBlock (t : Tabs p) (g : List ℕ) (hg : g ∈ combs 3 (names p)) :
    Good (val D) (bTurn t g) := by
  unfold bTurn
  rw [Good.append,Good.flat]
  refine ⟨by split <;> simp,?_⟩
  rintro ⟨i,j,l⟩ q
  obtain ⟨_,lj,ll⟩ := permIn (comboIn hg) q
  dsimp only
  split
  · exact Good.empty _
  simp only [addG,hCons,hNil,rNeg,rL D t _ lj,rL D t _ ll,or_false]
  exact imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun b => D.trans a b

/-! ### Marcas, altos y puntos finales -/

theorem orderedUpto (a b : ℕ) : (upto a b).Pairwise (· < ·) := by
  rw [upto,List.pairwise_map]
  exact List.pairwise_lt_range.imp (by intro i j ij; omega)

theorem four {a c : ℕ} {g : List ℕ} (hg : g ∈ combs 4 (upto a c)) :
    ∃ i j k l, g = [i,j,k,l] ∧ a ≤ i ∧ i < j ∧ j < k ∧ k < l ∧ l < c := by
  obtain ⟨len,sub⟩ := combo hg
  match g, len with
  | [i,j,k,l], _ =>
    have s := (orderedUpto a c).sublist sub
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
    exact ⟨i,j,k,l,rfl,(mem_upto.mp (sub.subset (by simp))).1,s.1.1,s.2.1.1,s.2.2.1,
      (mem_upto.mp (sub.subset (by simp))).2⟩

theorem three {a c : ℕ} {g : List ℕ} (hg : g ∈ combs 3 (upto a c)) :
    ∃ i j k, g = [i,j,k] ∧ a ≤ i ∧ i < j ∧ j < k ∧ k < c := by
  obtain ⟨len,sub⟩ := combo hg
  match g, len with
  | [i,j,k], _ =>
    have s := (orderedUpto a c).sublist sub
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
    exact ⟨i,j,k,rfl,(mem_upto.mp (sub.subset (by simp))).1,s.1.1,s.2.1,
      (mem_upto.mp (sub.subset (by simp))).2⟩

theorem tailActive (a : pre p ≤ i) (b : i < N p) : D.active i := by
  have := D.sizes; exact .inr ⟨by omega,b⟩

/-- Color de los puntos finales. -/
theorem tailColor : D.g (p.task != .S) = if p.task = .S then !D.c else D.c := by
  rcases D.task with t | t | t
  · simp [t]
  all_goals (rw [t,ite_eq_right (fun h => by cases h)]; exact D.g_true)

theorem cupsBlock : Good (val D) (bCups p) := by
  have sz := D.sizes
  unfold bCups
  have late : late p = false := by rcases D.task with t | t | t <;> simp [GenM.late,t]
  rw [Good.append]
  constructor
  · split
    next f =>
      have C : p.task = .C := by simpa [full] using f
      have nm := sz.2.2.2.2.1 C
      rw [Good.append,Good.flat,Good.flat]
      constructor
      · intro g hg
        obtain ⟨i,j,k,l,rfl,ai,ij,jk,kl,lc⟩ := four hg
        have act : ∀ i, GenM.m p ≤ i → i < pre p → D.active i := fun i _ _ => .inr ⟨by omega,by omega⟩
        have ord : ∀ i j, GenM.m p ≤ i → i < j → j < pre p → D.pt i < D.pt j := fun i j a ij b =>
          D.markUp (act j (by omega) b) a (by omega) ij
        have s1 := D.sgnOf true (act i ai (by omega)) (act j (by omega) (by omega))
          (act k (by omega) (by omega)) (ord i j ai ij (by omega)) (ord j k (by omega) jk (by omega))
        have s2 := D.sgnOf true (act j (by omega) (by omega)) (act k (by omega) (by omega))
          (act l (by omega) lc) (ord j k (by omega) jk (by omega)) (ord k l (by omega) kl lc)
        simp only [addG,hCons,hNil,or_false,rNeg,rTurn D]
        rw [← not_and_or]
        rintro ⟨u,v⟩
        have u := s1.mp u; have v := s2.mp v
        rw [D.g_true,D.ptMark ai (by omega),D.ptMark (by omega) (by omega),
          D.ptMark (by omega) (by omega)] at u
        rw [D.g_true,D.ptMark (by omega) (by omega),D.ptMark (by omega) (by omega),
          D.ptMark (by omega) lc] at v
        exact D.mk4 _ _ _ _ (by omega) (by omega) (by omega) (by omega) ⟨u,v⟩
      · intro g hg
        obtain ⟨i,j,k,l,rfl,ai,ij,jk,kl,lc⟩ := four hg
        have act : ∀ i, 20 ≤ i → i < GenM.m p → D.active i := fun i _ _ => .inr ⟨by omega,by omega⟩
        have ord : ∀ i j, 20 ≤ i → i < j → j < GenM.m p → D.pt i < D.pt j := fun i j a ij b =>
          D.highUp a ij b
        have s1 := D.sgnOf false (act i ai (by omega)) (act j (by omega) (by omega))
          (act k (by omega) (by omega)) (ord i j ai ij (by omega)) (ord j k (by omega) jk (by omega))
        have s2 := D.sgnOf false (act j (by omega) (by omega)) (act k (by omega) (by omega))
          (act l (by omega) lc) (ord j k (by omega) jk (by omega)) (ord k l (by omega) kl lc)
        simp only [addG,hCons,hNil,or_false,rTurn D]
        by_contra! no
        have u := s1.mp no.1; have v := s2.mp no.2
        rw [D.g_false,D.ptHigh ai (by omega),D.ptHigh (by omega) (by omega),
          D.ptHigh (by omega) (by omega)] at u
        rw [D.g_false,D.ptHigh (by omega) (by omega),D.ptHigh (by omega) (by omega),
          D.ptHigh (by omega) lc] at v
        exact D.hi4 C _ _ _ _ (by omega) (by omega) (by omega) (by omega) ⟨u,v⟩
    next f =>
      rcases D.task with S | C | M
      · have nm := sz.2.2.2.1 S
        have : mark p = [] := by unfold mark upto; rw [show pre p - GenM.m p = 0 by omega]; rfl
        rw [this,Good.flat]
        intro g hg
        simp [combs] at hg
      · exact absurd (by simp [full,C]) f
      have nm := sz.2.2.2.2.2 M
      rw [Good.flat]
      intro g hg
      obtain ⟨i,j,k,rfl,ai,ij,jk,kc⟩ := three hg
      have act : ∀ i, GenM.m p ≤ i → i < pre p → D.active i := fun i _ _ => .inr ⟨by omega,by omega⟩
      have ord : ∀ i j, GenM.m p ≤ i → i < j → j < pre p → D.pt i < D.pt j := fun i j a ij b =>
        D.markUp (act j (by omega) b) a (by omega) ij
      have s := D.sgnOf false (act i ai (by omega)) (act j (by omega) (by omega))
        (act k (by omega) kc) (ord i j ai ij (by omega)) (ord j k (by omega) jk kc)
      rw [addG,hCons]
      left
      change reads (val D) (GenM.turn i j k).neg
      rw [rNeg,rTurn]
      have := s.mpr (by
        rw [D.g_false,D.ptMark ai (by omega),D.ptMark (by omega) (by omega),D.ptMark (by omega) kc]
        exact D.mkCap M _ _ _ (by omega) (by omega) (by omega))
      simpa [SelM.sign] using this
  rw [late]
  simp only [Bool.false_eq_true,ite_false]
  rw [Good.flat]
  intro g hg
  obtain ⟨i,j,k,rfl,ai,ij,jk,kc⟩ := three hg
  rw [addG,hCons]
  left
  have aj := tailActive D (i := j) (by omega) (by omega)
  have ak := tailActive D (i := k) (by omega) (by omega)
  have ai' := tailActive D (i := i) (by omega) (by omega)
  change reads (val D) ((GenM.turn i j k).col _)
  rw [rSign,D.sgnOf _ ai' aj ak (D.after ai' aj ij (by omega)) (D.after aj ak jk (by omega)),
    tailColor,D.ptTail ai,D.ptTail (by omega),D.ptTail (by omega)]
  exact D.tailT _ _ _ (by omega) (by omega) (by omega)

theorem lastBlock (t : Tabs p) (i : ℕ) (u : i ∈ core p) : Good (val D) (bLast t i) := by
  have sz := D.sizes
  have li : i < GenM.m p := List.mem_range.mp u
  have rl : reads (val D) (pos (.last i)) ↔ D.active i ∧ i < GenM.m p ∧ D.pt i = D.a := Iff.rfl
  have late : late p = false := by rcases D.task with t | t | t <;> simp [GenM.late,t]
  unfold bLast
  simp only [Good.append,Good.flat,Good.decl,true_and,late,Bool.false_eq_true,ite_false]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · simp only [addG,hCons,hNil,rNeg,or_false,rl,rActive D (by omega : i < N p)]
    exact imp_iff_not_or.mp fun l => l.1
  · intro j hj
    obtain ⟨lo,hi⟩ := mem_upto.mp hj
    simp only [addG,hCons,hNil,rNeg,or_false,rl,rL D t j (by omega : i < N p)]
    exact imp_iff_not_or.mp fun l => ⟨.inr ⟨by omega,by omega⟩,l.1,(D.markLt lo hi).trans_eq l.2.2.symm⟩
  · intro j hj
    have lj : j < GenM.m p := List.mem_range.mp hj
    split
    · simp only [addG,hCons,hNil,rNeg,or_false,rl,rL D t i (by omega : j < N p)]
      exact imp_iff_not_or.mp fun l g => (l.2.2.symm.trans_lt g.2.2).not_ge (D.coreLe g.2.1 lj)
    exact Good.empty _
  · intro g hg
    obtain ⟨len,sub⟩ := combo hg
    match g, len with
    | [j,l], _ =>
      have s := (orderedUpto _ _).sublist sub
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at s
      have jl := s.1
      have aj := (mem_upto.mp (sub.subset (by simp : j ∈ [j,l]))).1
      have bl := (mem_upto.mp (sub.subset (by simp : l ∈ [j,l]))).2
      simp only [addG,hCons,hNil,rNeg,or_false,rl,rSign D]
      apply imp_iff_not_or.mp
      rintro ⟨ai,_,e⟩
      have aj' := tailActive D (i := j) aj (by omega)
      have al' := tailActive D (i := l) (by omega) bl
      rw [D.sgnOf _ ai aj' al' (D.after ai aj' (by omega) aj) (D.after aj' al' jl (by omega)),
        tailColor,e,D.ptTail aj,D.ptTail (by omega)]
      exact D.tailA _ _ (by omega) (by omega)

theorem someLastBlock : Good (val D) (bSomeLast p) := by
  obtain ⟨i,li,ai,e⟩ := D.ontoCore D.aCore
  rw [bSomeLast,addG,hMap]
  exact ⟨i,List.mem_range.mpr li,ai,li,e⟩

/-! ### Rangos entrantes -/

theorem isVarGood (l : GenM.L) : Good (val D) (isVar l) := by
  unfold isVar; split <;> simp

theorem heightBound {a : ℕ} (u : a ∈ heights p j) : a ≤ 4 := by
  unfold heights at u
  split at u
  · by_cases lo : j < 20
    · have all : ∀ i : Fin 20, ((shape i).all (· ≤ 4)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp (all ⟨j,lo⟩) a u)
    simp [shape,isLow,lo] at u
    omega
  split at u <;> simp at u <;> omega

theorem yBounds (mem : (x,y) ∈ allowed p i j) : 1 ≤ y ∧ y ≤ 4 := by
  unfold allowed at mem
  split at mem
  · simp at mem
  obtain ⟨⟨a,b⟩,hab,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp m
  have yr := mem_upto.mp (List.mem_filter.mp hr).1
  have az : (a,b) ∈ (heights p j).zipIdx 1 := hab
  obtain ⟨_,_,ae⟩ := List.mem_zipIdx az
  have ha : a ∈ heights p j := by rw [ae]; exact List.getElem_mem _
  have := heightBound ha
  change (b,r) = (x,y) at eq
  cases eq
  omega

theorem yEntry (t : Tabs p) (lj : j < B) :
    y ∈ ((t.A i j).filter (·.1 == x)).map (·.2) ↔ (x,y) ∈ allowed p i j := by
  rw [tabA t _ lj]
  constructor
  · intro m
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := List.mem_map.mp m
    obtain ⟨m,e⟩ := List.mem_filter.mp ha
    have eq : a = x := beq_iff_eq.mp e
    subst a; exact m
  exact fun m => List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩

theorem incColumn (t : Tabs p) (li : i < N p) (lj : j < N p) (x : ℕ) (hx : x ∈ upto 1 5) :
    let ys := ((t.A i j).filter (·.1 == x)).map (·.2)
    Good (val D) (match ys.min?, ys.max? with
      | some lo, some hi =>
        add [(t.I true i j x).neg, t.I true i j (x+1), t.I false i j lo] ++
        add [(t.I true i j x).neg, t.I true i j (x+1), (t.I false i j (hi+1)).neg]
      | _, _ => []) := by
  intro ys
  split
  next lo hi mn mx =>
    obtain ⟨ml,least⟩ := List.min?_eq_some_iff.mp mn
    obtain ⟨mh,great⟩ := List.max?_eq_some_iff.mp mx
    have bnd := small D lj
    have blo := yBounds ((yEntry t bnd).mp ml)
    have bhi := yBounds ((yEntry t bnd).mp mh)
    have xx := mem_upto.mp hx
    simp only [Good.append,addG,hCons,hNil,rNeg,or_false,
      rI D t true li lj xx.1 (by omega),rS D t true li lj (show x < 7 by omega),
      rI D t false li lj blo.1 (by omega),rS D t false li lj (show hi < 7 by omega)]
    by_cases u : D.I true i j (x-1)
    · by_cases v : D.I true i j x
      · simp [v]
      obtain ⟨a,_,b,_,lab⟩ := D.hasLabel u.1
      have l : x-1 ≤ a := (D.rank_iff true lab _).mp u
      have r : ¬ x ≤ a := fun e => v ((D.rank_iff true lab _).mpr e)
      have mem : b+1 ∈ ys := (yEntry t bnd).mpr (by rw [show x = a+1 by omega]; exact inAllowed D lab)
      have lb := least _ mem
      have ub := great _ mem
      have lpos : D.I false i j (lo-1) := (D.rank_iff false lab _).mpr (by simp;omega)
      have hneg : ¬ D.I false i j hi := by
        intro q
        have : hi ≤ b := (D.rank_iff false lab _).mp q
        omega
      exact ⟨.inr (.inr lpos),.inr (.inr hneg)⟩
    exact ⟨.inl u,.inl u⟩
  exact Good.empty _

theorem incBlock (t : Tabs p) (li : i < N p) (lj : j < N p) : Good (val D) (bInc t i j) := by
  unfold bInc
  dsimp only
  rw [Good.append,Good.flat]
  constructor
  · intro c _
    rw [Good.flat]
    intro r hr
    have range := mem_upto.mp (List.mem_reverse.mp hr)
    rw [Good.append]
    constructor
    · split
      · apply isVarGood
      exact Good.empty _
    split
    · simp only [addG,hCons,hNil,or_false,rNeg,rS D t c li lj (show r < 7 by omega),
        rI D t c li lj range.1 (by omega)]
      apply imp_iff_not_or.mp
      intro q
      exact D.downI (r := r-1) (by rw [show r-1+1 = r by omega]; exact q)
    exact Good.empty _
  split
  · exact Good.empty _
  rw [Good.append,Good.flat]
  refine ⟨incColumn D t li lj,?_⟩
  split
  · rw [Good.flat]
    intro x _
    split
    · exact bothBlock D (plainI _ _ _ _ _) (plainI _ _ _ _ _)
    exact Good.empty _
  exact Good.empty _

/-! ### Testigos -/

theorem cornerLabel (ai : D.active i) (li : i < 20) (hx : x ∈ [1,2,3])
    (co : corner i x = true) :
    1 ≤ sh i (x-1) ∧ sh i (x-1) ≤ 3 ∧ ∃ j, D.label j i (x-1) (sh i (x-1)-1) := by
  have drop : sh i x < sh i (x-1) := of_decide_eq_true co
  simp at hx
  have xc : x-1 < 3 := by omega
  have eq := shEq li xc
  have il := (D.ptLow ai li).1
  have cl := fun s => D.cell ai li (s := s) xc
  have ub : sh i (x-1) ≤ 3 := by
    have := (D.col_spec il (x-1)).1
    rwa [(D.fits il).2 _ xc,(D.ptLow ai li).2,← eq] at this
  obtain ⟨j,g,cup,cap⟩ := D.hitSome ai ((cl (sh i (x-1)-1)).mpr (by omega))
  refine ⟨by omega,ub,j,cup,cap,?_,?_⟩
  · intro more
    rw [show x-1+1 = x by omega] at more
    have big := D.hitOf g more cap
    have tx := (D.cell_bounds il big).1
    have := (D.cell ai li tx).mp big
    rw [← shEq li tx] at this
    omega
  intro more
  have := (cl _).mp (D.hitOf g cup more)
  omega

theorem cornerWitness (t : Tabs p) (li : i < 20) (hx : x ∈ [1,2,3])
    (hc : corner i x = true) (ai : D.active i) :
    ∃ u ∈ (names p).filter (fun u =>
        u != i && !isF (t.L u i) && (t.A u i).contains (x, sh i (x-1))),
        reads (val D) (bothL (t.I true u i x) (t.I false u i (sh i (x-1)))) := by
  obtain ⟨py,by',u,lab⟩ := cornerLabel D ai li hx hc
  have g := lab.1.1
  have bu := D.activeLt g.1
  have lt := D.activeLt ai
  have ok := notF D ((rL D t u lt).mpr g)
  have allow := inAllowed D lab
  simp at hx
  rw [show x-1+1 = x by omega,show sh i (x-1)-1+1 = sh i (x-1) by omega] at allow
  refine ⟨u,List.mem_filter.mpr ⟨List.mem_range.mpr bu,?_⟩,?_⟩
  · simp [D.lne g,ok,tabA t _ (small D lt),allow]
  rw [rBoth D (plainI _ _ _ _ _) (plainI _ _ _ _ _),
    rI D t true bu lt (by omega) (by omega),rI D t false bu lt py (by omega)]
  exact ⟨lab.1,lab.2.1⟩

/-- Todo alto recibe rango 3 de copa desde un punto anterior; en C, no de otro alto. -/
theorem highIn (a : 20 ≤ j) (c : j < GenM.m p) : ∃ i < pre p, D.I true i j 3 ∧
    (p.task = .C → ¬ (20 ≤ i ∧ i < GenM.m p)) := by
  have sz := D.sizes
  have aj : D.active j := .inr ⟨a,by omega⟩
  obtain ⟨x,xv,lt,h,no⟩ := D.hiWit (j-20) (by omega)
  obtain ⟨i,ai,rfl⟩ := D.onto xv
  rw [← D.ptHigh a c] at lt h
  have g : D.live i j := ⟨ai,aj,lt⟩
  refine ⟨i,D.prev g (by omega),⟨g,by rwa [D.g_true]⟩,fun C h => ?_⟩
  exact no C (i-20) (by omega) (D.ptHigh h.1 h.2).symm

/-- Toda marca recibe rango 3 de tapa desde el núcleo. -/
theorem markIn (a : GenM.m p ≤ j) (c : j < pre p) : ∃ i < GenM.m p, D.I false i j 3 := by
  have sz := D.sizes
  have aj : D.active j := .inr ⟨by omega,by omega⟩
  obtain ⟨x,xc,lt,h⟩ := D.mkWit (j-GenM.m p) (by omega)
  obtain ⟨i,li,ai,rfl⟩ := D.ontoCore xc
  rw [← D.ptMark a c] at lt h
  exact ⟨i,li,⟨ai,aj,lt⟩,by rwa [D.g_false]⟩

theorem witnessBlock (t : Tabs p) : Good (val D) (bWitness t) := by
  have sz := D.sizes
  rw [bWitness,Good.append,Good.flat,Good.flat]
  constructor
  · intro i hi
    rw [Good.flat]
    intro x hx
    split
    next hc =>
      rw [addG,hCons,rNeg,hMap]
      apply imp_iff_not_or.mp
      intro ui
      have li : i < 20 := List.mem_range.mp hi
      exact cornerWitness D t li hx hc ((rActive D (by omega)).mp ui)
    exact Good.empty _
  · intro i hi
    have bi := mem_upto.mp hi
    obtain ⟨j,lj,ij,no⟩ := highIn D bi.1 bi.2
    rw [addG,hMap]
    refine ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr lj,?_⟩,?_⟩
    · have ne := D.lne ij.1
      by_cases f : full p = true
      · have := no (by simpa [full] using f)
        simp only [isHigh,Bool.and_eq_true,bne_iff_ne,ne_eq,ne,not_false_eq_true,true_and,
          Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not]
        omega
      simp [ne,f]
    exact (rI D t true (by omega) (by omega) (by decide : 1 ≤ 4) (by decide)).mpr ij

theorem directBlock (t : Tabs p) : Good (val D) (bDirect t) := by
  have sz := D.sizes
  unfold bDirect
  split
  · rw [Good.flat]
    intro i hi
    have bi := mem_upto.mp hi
    obtain ⟨j,lj,ij⟩ := markIn D bi.1 bi.2
    rw [addG,capsInto,hMap]
    exact ⟨j,List.mem_range.mpr lj,
      (rI D t false (by omega) (by omega) (by decide : 1 ≤ 4) (by decide)).mpr ij⟩
  next f =>
    rcases D.task with S | C | M
    · have nm := sz.2.2.2.1 S
      have : mark p = [] := by unfold mark upto; rw [show pre p - GenM.m p = 0 by omega]; rfl
      rw [this]
      simp [combs]
    · exact absurd (by simp [full,C]) f
    have s23 := D.msize M
    have nm := sz.2.2.2.2.2 M
    rw [s23,show ((23 : ℕ) == 22) = false by decide,Good.append,Good.flat]
    refine ⟨fun i hi => ?_,by simp⟩
    have bi := mem_upto.mp hi
    have li : i < N p := by omega
    have rz : reads (val D) (pos (.direct i)) ↔ ∃ j < GenM.m p, D.I false j i 3 := Iff.rfl
    have rc : ∀ j ∈ core p, reads (val D) (t.I false j i 4) ↔ D.I false j i 3 := fun j hj =>
      rI D t false (by have := List.mem_range.mp hj; omega) li (by decide) (by decide)
    dsimp only
    simp only [Good.append,Good.decl,true_and,orEv,Good.flat,capsInto,List.forall_mem_map,
      show ((23 : ℕ) == 23) = true by decide,ite_true]
    refine ⟨⟨fun j hj => ?_,?_⟩,?_⟩
    · simp only [addG,hCons,hNil,or_false,rNeg,rc j hj,rz]
      exact imp_iff_not_or.mp fun h => ⟨j,List.mem_range.mp hj,h⟩
    · rw [addG,hCons,rNeg,rz,hMap]
      exact imp_iff_not_or.mp fun ⟨j,lj,h⟩ =>
        ⟨j,List.mem_range.mpr lj,(rc j (List.mem_range.mpr lj)).mpr h⟩
    simp only [addG,hCons,hNil,or_false,rz]
    exact markIn D bi.1 bi.2

end ES7.SelGood
