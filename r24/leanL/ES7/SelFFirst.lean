import ES7.SelFRead

/-! # Cláusulas de presencia, orden, colas y rangos de las fórmulas del camino a 69

Sigue a `../../leanK/ES7/SelFirst.lean` (camino a 70). Lo nuevo: el contador genérico de
`count_range` (bajos ocupados y, con `mezcla`, puntos de la cola de copa), la primera marca, las dos
colas y los testigos de las marcas genéricas y de los posteriores. -/
noncomputable section
open scoped Classical
namespace ES7.SelFGood
open GenF Sym
variable {p : Par} (D : SelF p) {i j k l r x y : ℕ} {b : Bool}

/-! ### Contadores -/

/-- Un contador `cnt` que crece de uno en uno según los literales `xs`. -/
structure Counts (xs : List GenF.L) (cnt : ℕ → ℕ) : Prop where
  zero : cnt 0 = 0
  step : ∀ i (h : i < xs.length), cnt (i+1) = cnt i + if reads (val D) xs[i] then 1 else 0

theorem Counts.le {xs : List GenF.L} {cnt : ℕ → ℕ} (c : Counts D xs cnt) :
    ∀ i ≤ xs.length, cnt i ≤ i := by
  intro i
  induction i with
  | zero => intro _; rw [c.zero]
  | succ i ih =>
    intro h
    rw [c.step i (by omega)]
    have := ih (by omega)
    split <;> omega

theorem Counts.mono {xs : List GenF.L} {cnt : ℕ → ℕ} (c : Counts D xs cnt) :
    ∀ i j, i ≤ j → j ≤ xs.length → cnt i ≤ cnt j ∧ cnt j ≤ cnt i + (j - i) := by
  intro i j ij jn
  induction j with
  | zero => have : i = 0 := by omega
            subst this; simp
  | succ j ih =>
    rcases ij.eq_or_lt with e | lt
    · subst e; simp
    have := ih (by omega) (by omega)
    rw [c.step j (by omega)]
    split <;> omega

theorem rCnt (mk : ℕ → ℕ → Atom) (cnt : ℕ → ℕ) (hmk : ∀ i k, val D (mk i k) ↔ k ≤ cnt (i+1))
    {n : ℕ} (cle : ∀ i ≤ n, cnt i ≤ i) {i : ℕ} (hi : i ≤ n) (j : ℕ) :
    reads (val D) (cntPrev mk i j) ↔ j ≤ cnt i := by
  unfold cntPrev
  split
  next z => rw [beq_iff_eq.mp z]; exact iff_of_true (rT D) (Nat.zero_le _)
  next z =>
    have z : j ≠ 0 := by simpa using z
    split
    next lt =>
      rw [rPos,hmk,show i-1+1 = i by omega]
    next lt => exact iff_of_false (rF D) fun h => by have := cle i hi; omega

/-- `count_range(xs, lo, hi)` se cumple si el contador da entre `lo` y `hi`. -/
theorem counterGood (mk : ℕ → ℕ → Atom) (xs : List GenF.L) (lo hi : ℕ) (cnt : ℕ → ℕ)
    (hmk : ∀ i k, val D (mk i k) ↔ k ≤ cnt (i+1)) (c : Counts D xs cnt)
    (hlo : lo ≤ cnt xs.length) (hhi : cnt xs.length ≤ hi) :
    Good (val D) (bCounter mk xs lo hi) := by
  have cle := c.le
  have mono := c.mono
  unfold bCounter
  dsimp only
  split
  · exact Good.empty _
  split
  next h =>
    rw [Good.flat]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    have st := c.step i hi
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rw [addG,hCons]
    left
    split
    next lo0 =>
      have lo0 : lo ≠ 0 := by simpa using lo0
      have ln : lo = xs.length := h.resolve_right (by omega)
      by_contra no
      rw [if_neg no] at st
      have m1 := mono (i+1) xs.length (by omega) le_rfl
      have := cle i (by omega)
      omega
    next lo0 =>
      have lo0 : lo = 0 := by simpa using lo0
      rw [rNeg]
      intro yes
      rw [if_pos yes] at st
      have m1 := mono (i+1) xs.length (by omega) le_rfl
      rcases h with h | h
      · omega
      omega
  rw [Good.append,Good.append,Good.flat]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨x,i⟩ hxi
    have hi : i < xs.length := by have := (List.mem_zipIdx hxi).2.1; omega
    have xe : x = xs[i] := by
      have := (List.mem_zipIdx hxi).2.2
      simpa using this
    subst xe
    rw [Good.flat]
    intro j hj
    have pj := (mem_upto.mp hj).1
    have st := c.step i hi
    have ry : reads (val D) (if j ≤ i+1 then pos (mk i j) else F) ↔ j ≤ cnt (i+1) := by
      split
      · rw [rPos,hmk]
      exact iff_of_false (rF D) fun h' => by have := cle (i+1) (by omega); omega
    have rp := fun j => rCnt D mk cnt hmk cle (n := xs.length) (i := i) (by omega) j
    simp only [Good.append,Good.branch,Good.decl,Good.empty,implies_true,and_self,true_and,addG,
      hCons,hNil,or_false,rNeg,ry,rp]
    by_cases u : reads (val D) xs[i]
    · rw [if_pos u] at st
      refine ⟨⟨⟨?_,?_⟩,?_⟩,.inr (.inr u)⟩
      · omega
      · by_cases hh : j - 1 ≤ cnt i
        · exact .inr (.inr (by omega))
        exact .inl hh
      omega
    rw [if_neg u] at st
    refine ⟨⟨⟨?_,.inr (.inl u)⟩,?_⟩,?_⟩
    · omega
    · omega
    by_cases hh : j ≤ cnt (i+1)
    · exact .inr (.inl (by omega))
    exact .inl hh
  · rw [addG,hCons,rCnt D mk cnt hmk cle le_rfl]
    exact .inl hlo
  split
  · rw [addG,hCons,rNeg,rCnt D mk cnt hmk cle le_rfl]
    exact .inl (by omega)
  exact Good.empty _

/-! ### Bajos ocupados -/

theorem rLow (li : i < 20) : reads (val D) (GenF.active p i) ↔ i ∈ D.names := by
  rw [rActive D (by have := D.sizes; omega)]
  constructor
  · rintro (h | h | h | h)
    · exact h
    all_goals (have := D.sizes; omega)
  exact .inl

theorem lowCounts : Counts D (low.map (GenF.active p)) D.prefixSize := by
  refine ⟨by simp [SelF.prefixSize],fun i h => ?_⟩
  have li : i < 20 := by simpa [low] using h
  obtain ⟨up,same⟩ := D.addRow i
  simp only [List.getElem_map,low,List.getElem_range]
  rw [rLow D li]
  by_cases u : i ∈ D.names
  · rw [if_pos u,up u]
  rw [if_neg u,same u,Nat.add_zero]

theorem countBlock : Good (val D) (bCounter .count (low.map (GenF.active p)) (p.size - p.h) (p.size - p.h)) := by
  have fin := D.finalCount
  have len : (low.map (GenF.active p)).length = 20 := by simp [low]
  exact counterGood D _ _ _ _ D.prefixSize (fun i k => Iff.rfl) (lowCounts D) (by rw [len]; omega)
    (by rw [len]; omega)

theorem activeBlock : Good (val D) (bActive p) := by
  have sz := D.sizes
  have de : Good (val D) (low.map fun i => Ev.decl (.occupied i)) := by simp [Good]
  have de2 : Good (val D) ((tail p).map fun i => Ev.decl (.occupied i)) := by simp [Good]
  unfold bActive
  simp only [Good.append,de,countBlock D,true_and,and_true,Good.branch,de2,implies_true,
    Good.empty,addG,hCons,hNil,or_false,rLow D (by decide : 0 < 20),rLow D (by decide : 1 < 20),
    rLow D (by decide : 2 < 20),rLow D (by decide : 3 < 20)]
  refine ⟨⟨⟨fun _ => ?_,D.initial.1⟩,D.initial.2.1⟩,D.initial.2.2⟩
  rw [Good.flat]
  rintro ⟨a,b⟩ hab
  obtain ⟨m,hm,em⟩ := List.mem_iff_getElem.mp hab
  simp only [List.length_zip,List.getElem_zip,List.getElem_tail,tail,upto,List.getElem_map,
    List.getElem_range,List.length_tail,List.length_map,List.length_range,Prod.mk.injEq] at hm em
  obtain ⟨rfl,rfl⟩ := em
  have ht : t20 p - tl0 p = p.cola := by omega
  rw [ht] at hm
  simp only [addG,hCons,hNil,or_false,rNeg,rActive D (show tl0 p + (m+1) < N p by omega),
    rActive D (show tl0 p + m < N p by omega)]
  apply imp_iff_not_or.mp
  intro h
  rcases h with h | h | h | h
  · have := D.below h; omega
  · omega
  · exact .inr (.inr (.inl ⟨by omega,by omega⟩))
  omega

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

/-! ### La primera marca -/

theorem upto_drop (a b : ℕ) : (upto a b).drop 1 = upto (a+1) b := by
  unfold upto
  rcases Nat.lt_or_ge a b with h | h
  · rw [show b - a = (b - (a+1)) + 1 by omega,List.range_succ_eq_map,List.map_cons,List.drop_one,
      List.tail_cons,List.map_map]
    congr 1
    funext x
    simp only [Function.comp,Nat.succ_eq_add_one]
    omega
  rw [show b - a = 0 by omega,show b - (a+1) = 0 by omega]
  rfl

theorem primeroBlock : Good (val D) (bPrimero p) := by
  have sz := D.sizes
  unfold bPrimero
  split
  next pr =>
    obtain ⟨q0,fh,fv⟩ := D.first pr
    have a0 : D.active (GenF.m p) := .inr (.inl ⟨by omega,by omega⟩)
    rw [Good.flat]
    intro j hj
    rw [addG,hCons]
    left
    have tgt : 20 ≤ j ∧ j < GenF.pre p ∧ j ≠ GenF.m p ∧ D.mr 0 < D.pt j := by
      simp only [List.mem_append] at hj
      rcases hj with (h | h) | h
      · have b := mem_upto.mp h
        refine ⟨b.1,by omega,by omega,?_⟩
        rw [D.ptHigh b.1 b.2]; exact fh _ (by omega)
      · have h' : j ∈ upto (GenF.m p + 1) (GenF.vk0 p) := by rw [← upto_drop]; exact h
        have b := mem_upto.mp h'
        refine ⟨by omega,by omega,by omega,?_⟩
        rw [D.ptMark (by omega) b.2]
        exact D.mkLt 0 _ (by omega) (by omega)
      have b := mem_upto.mp h
      refine ⟨by omega,b.2,by omega,?_⟩
      rw [D.ptVk b.1 b.2]; exact fv _ (by omega)
    have aj : D.active j := .inr (.inl ⟨tgt.1,by omega⟩)
    rw [rOrd D a0 aj tgt.2.2.1.symm,D.ptMark le_rfl (by omega),Nat.sub_self]
    exact tgt.2.2.2
  exact Good.empty _

/-! ### Colas -/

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

theorem two {a c : ℕ} {g : List ℕ} (hg : g ∈ combs 2 (upto a c)) :
    ∃ i j, g = [i,j] ∧ a ≤ i ∧ i < j ∧ j < c := by
  obtain ⟨len,sub⟩ := combo hg
  match g, len with
  | [i,j], _ =>
    have s := (orderedUpto a c).sublist sub
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at s
    exact ⟨i,j,rfl,(mem_upto.mp (sub.subset (by simp))).1,s.1,(mem_upto.mp (sub.subset (by simp))).2⟩

theorem upto_append {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) : upto a b ++ upto b c = upto a c := by
  unfold upto
  rw [show c - a = (b - a) + (c - b) by omega,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  omega

theorem after_eq : after p = upto (pre p) (N p) := by
  have h1 : tl0 p = pre p + p.post := rfl
  have h2 : t20 p = tl0 p + p.cola := rfl
  have h3 : N p = t20 p + p.cola2 := rfl
  unfold after posL tail tail2
  rw [upto_append (by omega) (by omega),upto_append (by omega) (by omega)]

theorem nodup_after : (after p).Nodup := by
  rw [after_eq]
  exact (orderedUpto _ _).nodup

theorem rSel (lx : x < N p) : reads (val D) (selL p x) ↔ selx D x := by
  unfold selL selx
  split
  · exact rActive D lx
  exact Iff.rfl

theorem selPt (hx : x ∈ after p) (s : selx D x) : D.active x ∧ D.pt x ∈ D.Ty := by
  have sz := D.sizes
  rw [after_eq] at hx
  have bx := mem_upto.mp hx
  unfold selx at s
  split at s
  next h =>
    simp only [isTail,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨s,?_⟩
    rw [D.ptEx h.1 h.2]
    exact D.TyEx _ (D.exIdx s h.1 h.2)
  next h =>
    refine ⟨?_,s⟩
    simp only [isTail,Bool.and_eq_true,decide_eq_true_eq,not_and] at h
    rcases lt_or_ge x (tl0 p) with a | a
    · exact .inr (.inl ⟨by omega,a⟩)
    exact .inr (.inr (.inr ⟨by have := h a; omega,bx.2⟩))

theorem selCounts : Counts D ((after p).map (selL p)) (selPrefix D) := by
  refine ⟨by simp [selPrefix],fun i h => ?_⟩
  have hl : i < (after p).length := by simpa using h
  have all : ∀ x ∈ after p, x < N p := fun x hx => by
    rw [after_eq] at hx; exact (mem_upto.mp hx).2
  have lx : (after p)[i] < N p := all _ (List.getElem_mem hl)
  simp only [List.getElem_map,rSel D lx]
  unfold selPrefix
  rw [List.take_succ,List.getElem?_eq_getElem hl,Option.toList_some,List.filter_append,
    List.length_append]
  by_cases u : selx D (after p)[i]
  · rw [if_pos u]; simp [u]
  rw [if_neg u]; simp [u]

theorem selTotal (mz : p.mezcla = true) : selPrefix D (after p).length = 4 := by
  have sz := D.sizes
  unfold selPrefix
  rw [List.take_length]
  set Ls := (after p).filter fun x => decide (selx D x) with hLs
  have nd : Ls.Nodup := nodup_after.filter _
  have mem : ∀ x, x ∈ Ls ↔ x ∈ after p ∧ selx D x := fun x => by simp [Ls]
  have img : Ls.toFinset.image D.pt = D.Ty := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨m1,m2⟩ := (mem x).mp (List.mem_toFinset.mp hx)
      exact (selPt D m1 m2).2
    intro hy
    rw [Finset.mem_image]
    have inA : ∀ x, pre p ≤ x → x < N p → x ∈ after p := fun x a b => by
      rw [after_eq]; exact mem_upto.mpr ⟨a,b⟩
    rcases D.TyIn y hy with ⟨_,i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨_,i,hi,rfl⟩
    · refine ⟨pre p + i,List.mem_toFinset.mpr ((mem _).mpr ⟨inA _ (by omega) (by omega),?_⟩),?_⟩
      · unfold selx
        rw [if_neg (by simp [isTail]; omega),D.ptPos (by omega) (by omega)]
        simpa using hy
      rw [D.ptPos (by omega) (by omega)]; congr 1; omega
    · have act : D.active (tl0 p + i) := .inr (.inr (.inl ⟨by omega,by omega⟩))
      refine ⟨tl0 p + i,List.mem_toFinset.mpr ((mem _).mpr ⟨inA _ (by omega) (by omega),?_⟩),?_⟩
      · unfold selx
        rw [if_pos (by simp [isTail]; omega)]
        exact act
      rw [D.ptEx (by omega) (by omega)]; congr 1; omega
    refine ⟨t20 p + i,List.mem_toFinset.mpr ((mem _).mpr ⟨inA _ (by omega) (by omega),?_⟩),?_⟩
    · unfold selx
      rw [if_neg (by simp [isTail]),D.ptT2 (by omega)]
      simpa using hy
    rw [D.ptT2 (by omega)]; congr 1; omega
  have injOn : Set.InjOn D.pt (↑Ls.toFinset : Set ℕ) := by
    intro x hx y hy e
    have hx := (mem x).mp (List.mem_toFinset.mp hx)
    have hy := (mem y).mp (List.mem_toFinset.mp hy)
    exact D.inj (selPt D hx.1 hx.2).1 (selPt D hy.1 hy.2).1 e
  rw [← List.toFinset_card_of_nodup nd,← Finset.card_image_of_injOn injOn,img,D.TyCard (by
    by_contra n
    rw [D.nadaMz (by simpa using n)] at mz; simp at mz)]

theorem triTy (nd : p.nada = false) {x y z : ℝ} (hx : x ∈ D.Ty) (hy : y ∈ D.Ty) (hz : z ∈ D.Ty) (xy : x ≠ y) (yz : y ≠ z)
    (xz : x ≠ z) : D.tri x y z := by
  have key : ∀ {u v w : ℝ}, u ∈ D.Ty → v ∈ D.Ty → w ∈ D.Ty → u < v → v < w → D.tri u v w :=
    fun hu hv hw uv vw => by rw [D.tri_eq uv vw]; exact D.tailT nd _ hu _ hv _ hw uv vw
  rcases lt_or_gt_of_ne xy with h1 | h1 <;> rcases lt_or_gt_of_ne yz with h2 | h2 <;>
    rcases lt_or_gt_of_ne xz with h3 | h3
  · exact key hx hy hz h1 h2
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · rw [D.tri23]; exact key hx hz hy h3 h2
  · rw [D.tri23,D.tri12]; exact key hz hx hy h3 h1
  · rw [D.tri12]; exact key hy hx hz h1 h3
  · rw [D.tri12,D.tri23]; exact key hy hz hx h2 h3
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · rw [D.tri12,D.tri23,D.tri12]; exact key hz hy hx h2 h1

theorem triA (nd : p.nada = false) {x y : ℝ} (hx : x ∈ D.Ty) (hy : y ∈ D.Ty) (xy : x ≠ y) : D.tri D.a x y := by
  rcases lt_or_gt_of_ne xy with h | h
  · rw [D.tri_eq (D.TyA x hx) h]; exact D.tailA nd _ hx _ hy h
  rw [D.tri23,D.tri_eq (D.TyA y hy) h]; exact D.tailA nd _ hy _ hx h

include D in
theorem nadaF (mz : p.mezcla = true) : p.nada = false := by
  by_contra n
  rw [D.nadaMz (by simpa using n)] at mz; simp at mz

theorem mpList (hx : x ∈ mark p ++ posL p) :
    (GenF.m p ≤ x ∧ x < vk0 p) ∨ (pre p ≤ x ∧ x < tl0 p) := by
  rcases List.mem_append.mp hx with h | h
  · exact .inl (mem_upto.mp h)
  exact .inr (mem_upto.mp h)

theorem mpPair : (mark p ++ posL p).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨orderedUpto _ _,orderedUpto _ _,fun a ha b hb => ?_⟩
  have := mem_upto.mp ha; have := mem_upto.mp hb
  have := (show pre p = vk0 p + p.vm from rfl)
  omega

theorem mpAct (h : (GenF.m p ≤ x ∧ x < vk0 p) ∨ (pre p ≤ x ∧ x < tl0 p)) : D.active x := by
  have := D.sizes
  exact .inr (.inl ⟨by omega,by omega⟩)

theorem mpIs (h : (GenF.m p ≤ x ∧ x < vk0 p) ∨ (pre p ≤ x ∧ x < tl0 p)) :
    (∃ i < p.q, D.mr i = D.pt x) ∨ ∃ i < p.post, D.ps i = D.pt x := by
  have := D.sizes
  rcases h with h | h
  · exact .inl ⟨x - GenF.m p,by omega,(D.ptMark h.1 h.2).symm⟩
  exact .inr ⟨x - pre p,by omega,(D.ptPos h.1 h.2).symm⟩

theorem mpLt (hx : (GenF.m p ≤ x ∧ x < vk0 p) ∨ (pre p ≤ x ∧ x < tl0 p))
    (hy : (GenF.m p ≤ y ∧ y < vk0 p) ∨ (pre p ≤ y ∧ y < tl0 p)) (xy : x < y) : D.pt x < D.pt y := by
  have := D.sizes
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact D.markUp (mpAct D (.inl hy)) hx.1 hx.2 xy (by omega)
    exact D.after (mpAct D (.inl hx)) (mpAct D (.inr hy)) (by omega) hy.1
  rcases hy with hy | hy
  · omega
  exact D.posUp (mpAct D (.inr hy)) hx.1 hx.2 xy (by omega)

/-- Bloques: cinco puntos de la cola en orden no son copa ni tapa. -/
theorem nadaBlock (nd : p.nada = true) : Good (val D) ((combs 5 (tail p)).flatMap fun
      | [a, b, c, d, e] => [true, false].flatMap fun k =>
        add [(GenF.turn a b c).col (!k), (GenF.turn b c d).col (!k), (GenF.turn c d e).col (!k)]
      | _ => []) := by
  have sz := D.sizes
  have ne4 := D.neMz (D.nadaMz nd)
  rw [Good.flat]
  intro g hg
  obtain ⟨len,sub⟩ := combo hg
  match g, len with
  | [a,b,c,d,e], _ =>
    have s := (orderedUpto _ _).sublist sub
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq] at s
    have m : ∀ x ∈ [a,b,c,d,e], tl0 p ≤ x ∧ x < t20 p := fun x h => mem_upto.mp (sub.subset h)
    have act : ∀ x ∈ [a,b,c,d,e], D.active x := fun x h => by
      have := m x h; exact .inr (.inr (.inl ⟨by omega,by omega⟩))
    have inT : ∀ x ∈ [a,b,c,d,e], D.pt x ∈ D.Ty := fun x h => by
      have := m x h
      rw [D.ptEx this.1 this.2]; exact D.TyEx _ (by omega)
    have ha := m a (by simp); have hb := m b (by simp); have hc := m c (by simp)
    have hd := m d (by simp); have he := m e (by simp)
    have ab := D.exUp (act b (by simp)) ha.1 (by omega) hb.2
    have bc := D.exUp (act c (by simp)) hb.1 (by omega) hc.2
    have cd := D.exUp (act d (by simp)) hc.1 (by omega) hd.2
    have de := D.exUp (act e (by simp)) hd.1 (by omega) he.2
    show Good (val D) ([true, false].flatMap fun k => add [(GenF.turn a b c).col (!k),
      (GenF.turn b c d).col (!k), (GenF.turn c d e).col (!k)])
    rw [Good.flat]
    intro k _
    simp only [addG,hCons,hNil,or_false,rSign D,D.sign_not]
    by_contra! h
    obtain ⟨u,v,w⟩ := h
    have u := (D.sgnOf k (act a (by simp)) (act b (by simp)) (act c (by simp)) ab bc).mp u
    have v := (D.sgnOf k (act b (by simp)) (act c (by simp)) (act d (by simp)) bc cd).mp v
    have w := (D.sgnOf k (act c (by simp)) (act d (by simp)) (act e (by simp)) cd de).mp w
    have r : D.F.inc D.Ty (D.g k) 3 (D.pt d) (D.pt e) :=
      ((Frame.inc.zero.next (inT a (by simp)) ab u).next (inT b (by simp)) bc v).next
        (inT c (by simp)) cd w
    exact D.tailNo nd _ (r.witness (Finset.Subset.trans D.TyV D.VQ) (inT d (by simp))
      (inT e (by simp)) de).1.has

theorem cupsBlock : Good (val D) (bCups p) := by
  have sz := D.sizes
  unfold bCups
  rw [Good.append,Good.append,Good.append,Good.append]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · -- ni cuatro marcas o posteriores en copa
    rw [Good.flat]
    intro g hg
    obtain ⟨len,sub⟩ := combo hg
    match g, len with
    | [i,j,k,l], _ =>
      have s := mpPair.sublist sub
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
        forall_eq] at s
      have mi := mpList (sub.subset (by simp : i ∈ [i,j,k,l]))
      have mj := mpList (sub.subset (by simp : j ∈ [i,j,k,l]))
      have mk := mpList (sub.subset (by simp : k ∈ [i,j,k,l]))
      have ml := mpList (sub.subset (by simp : l ∈ [i,j,k,l]))
      have ij := mpLt D mi mj s.1.1; have jk := mpLt D mj mk s.2.1.1; have kl := mpLt D mk ml s.2.2.1
      have s1 := D.sgnOf true (mpAct D mi) (mpAct D mj) (mpAct D mk) ij jk
      have s2 := D.sgnOf true (mpAct D mj) (mpAct D mk) (mpAct D ml) jk kl
      simp only [addG,hCons,hNil,or_false,rNeg,rTurn D]
      rw [← not_and_or]
      rintro ⟨u,v⟩
      have u := s1.mp u; have v := s2.mp v
      rw [D.g_true] at u v
      exact D.mp4 _ _ _ _ (mpIs D mi) (mpIs D mj) (mpIs D mk) (mpIs D ml) ij jk kl ⟨u,v⟩
  · -- la cola del último posterior es tapa
    rw [Good.flat]
    intro g hg
    obtain ⟨i,j,k,rfl,ai,ij,jk,kc⟩ := three hg
    have act : ∀ x, t20 p ≤ x → x < N p → D.active x := fun x a b => .inr (.inr (.inr ⟨a,b⟩))
    have s := D.sgnOf false (act i ai (by omega)) (act j (by omega) (by omega)) (act k (by omega) kc)
      (D.t2Up (act j (by omega) (by omega)) ai ij) (D.t2Up (act k (by omega) kc) (by omega) jk)
    rw [addG,hCons]
    left
    change reads (val D) (GenF.turn i j k).neg
    rw [rNeg,rTurn]
    have := s.mpr (by
      rw [D.g_false,D.ptT2 ai,D.ptT2 (by omega),D.ptT2 (by omega)]
      exact D.t2T _ _ _ (by omega) (by omega) (by omega))
    simpa [SelF.sign] using this
  · -- el último posterior y su cola
    split
    next c2 =>
      have c2 : 0 < p.cola2 := Nat.pos_of_ne_zero (by simpa using c2)
      have p0 := D.t2Post c2
      rw [Good.flat]
      intro g hg
      obtain ⟨j,k,rfl,aj,jk,kc⟩ := two hg
      have act : ∀ x, t20 p ≤ x → x < N p → D.active x := fun x a b => .inr (.inr (.inr ⟨a,b⟩))
      have as : D.active (tl0 p - 1) := .inr (.inl ⟨by omega,by omega⟩)
      have sj : D.pt (tl0 p - 1) < D.pt j := by
        rw [D.ptPos (by omega) (by omega),D.ptT2 aj]
        exact D.pst2 _ (by omega) _ (by omega)
      have s := D.sgnOf false as (act j aj (by omega)) (act k (by omega) kc) sj
        (D.t2Up (act k (by omega) kc) aj jk)
      rw [addG,hCons]
      left
      rw [rNeg,rTurn]
      have := s.mpr (by
        rw [D.g_false,D.ptPos (by omega) (by omega),D.ptT2 aj,D.ptT2 (by omega),
          show tl0 p - 1 - pre p = p.post - 1 by omega]
        exact D.t2Cap _ _ (by omega) (by omega))
      simpa [SelF.sign] using this
    exact Good.empty _
  · -- ni cuatro altos en tapa
    rw [Good.flat]
    intro g hg
    obtain ⟨i,j,k,l,rfl,ai,ij,jk,kl,lc⟩ := four hg
    have act : ∀ i, 20 ≤ i → i < GenF.m p → D.active i := fun i _ _ => .inr (.inl ⟨by omega,by omega⟩)
    have ord : ∀ i j, 20 ≤ i → i < j → j < GenF.m p → D.pt i < D.pt j := fun i j a ij b =>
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
    exact D.hi4 _ _ _ _ (by omega) (by omega) (by omega) (by omega) ⟨u,v⟩
  -- la cola de copa del último del núcleo
  split
  next mz =>
    rw [Good.append,Good.append]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro c hc
      obtain ⟨x,_,hx⟩ := List.mem_filterMap.mp hc
      split at hx <;> simp at hx
    · have len : ((after p).map (selL p)).length = (after p).length := by simp
      exact counterGood D _ _ _ _ (selPrefix D) (fun i k => Iff.rfl) (selCounts D)
        (by rw [len,selTotal D mz]) (by rw [len,selTotal D mz])
    rw [Good.flat]
    intro g hg
    have hg' := hg
    rw [after_eq] at hg'
    obtain ⟨i,j,k,rfl,ai,ij,jk,kc⟩ := three hg'
    have mi : i ∈ after p := by rw [after_eq]; exact mem_upto.mpr ⟨ai,by omega⟩
    have mj : j ∈ after p := by rw [after_eq]; exact mem_upto.mpr ⟨by omega,by omega⟩
    have mk : k ∈ after p := by rw [after_eq]; exact mem_upto.mpr ⟨by omega,kc⟩
    simp only [addG,hCons,hNil,or_false,rNeg,rSel D (show i < N p by omega),
      rSel D (show j < N p by omega),rSel D kc,rTurn D]
    by_contra! no
    obtain ⟨si,sj,sk,t⟩ := no
    have pi := selPt D mi si; have pj := selPt D mj sj; have pk := selPt D mk sk
    exact t (triTy D (nadaF D mz) pi.2 pj.2 pk.2 (fun e => ij.ne (D.inj pi.1 pj.1 e))
      (fun e => jk.ne (D.inj pj.1 pk.1 e)) (fun e => (ij.trans jk).ne (D.inj pi.1 pk.1 e)))
  next mz =>
    have ne4 := D.neMz (by simpa using mz)
    split
    next nd => exact nadaBlock D nd
    next nd =>
    have nd : p.nada = false := by simpa using nd
    rw [Good.flat]
    intro g hg
    obtain ⟨i,j,k,rfl,ai,ij,jk,kc⟩ := three hg
    have act : ∀ x, tl0 p ≤ x → x < t20 p → D.active x := fun x a b =>
      .inr (.inr (.inl ⟨a,by omega⟩))
    have inT : ∀ x, tl0 p ≤ x → x < t20 p → D.pt x ∈ D.Ty := fun x a b => by
      rw [D.ptEx a b]; exact D.TyEx _ (by omega)
    rw [addG,hCons]
    left
    change reads (val D) (signs3 [i,j,k])
    simp only [signs3,rTurn D]
    have ai' := act i ai (by omega); have aj' := act j (by omega) (by omega)
    have ak' := act k (by omega) kc
    exact triTy D nd (inT i ai (by omega)) (inT j (by omega) (by omega)) (inT k (by omega) kc)
      (fun e => ij.ne (D.inj ai' aj' e)) (fun e => jk.ne (D.inj aj' ak' e))
      (fun e => (ij.trans jk).ne (D.inj ai' ak' e))

theorem lastBlock (t : Tabs p) (i : ℕ) (u : i ∈ core p) : Good (val D) (bLast t i) := by
  have sz := D.sizes
  have li : i < GenF.m p := List.mem_range.mp u
  have rl : reads (val D) (pos (.last i)) ↔ D.active i ∧ i < GenF.m p ∧ D.pt i = D.a := Iff.rfl
  unfold bLast
  simp only [Good.append,Good.flat,Good.decl,true_and]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · simp only [addG,hCons,hNil,rNeg,or_false,rl,rActive D (by omega : i < N p)]
    exact imp_iff_not_or.mp fun l => l.1
  · intro j hj
    have bj : GenF.m p ≤ j ∧ j < pre p := by
      rcases List.mem_append.mp hj with h | h
      · have := mem_upto.mp h; omega
      have := mem_upto.mp h; omega
    simp only [addG,hCons,hNil,rNeg,or_false,rl,rL D t j (by omega : i < N p)]
    exact imp_iff_not_or.mp fun l =>
      ⟨.inr (.inl ⟨by omega,by omega⟩),l.1,(D.markLt bj.1 bj.2).trans_eq l.2.2.symm⟩
  · intro j hj
    have lj : j < GenF.m p := List.mem_range.mp hj
    split
    · simp only [addG,hCons,hNil,rNeg,or_false,rl,rL D t i (by omega : j < N p)]
      exact imp_iff_not_or.mp fun l g => (l.2.2.symm.trans_lt g.2.2).not_ge (D.coreLe g.2.1 lj)
    exact Good.empty _
  split
  next mz =>
    rw [Good.flat]
    intro g hg
    have hg' := hg
    rw [after_eq] at hg'
    obtain ⟨j,l,rfl,aj,jl,lc⟩ := two hg'
    have mj : j ∈ after p := by rw [after_eq]; exact mem_upto.mpr ⟨aj,by omega⟩
    have ml : l ∈ after p := by rw [after_eq]; exact mem_upto.mpr ⟨by omega,lc⟩
    simp only [addG,hCons,hNil,rNeg,or_false,rl,rSel D (show j < N p by omega),rSel D lc,rTurn D]
    by_contra! no
    obtain ⟨⟨ai,_,e⟩,sj,sl,t⟩ := no
    have pj := selPt D mj sj; have pl := selPt D ml sl
    apply t
    change D.tri (D.pt i) (D.pt j) (D.pt l)
    rw [e]
    exact triA D (nadaF D mz) pj.2 pl.2 fun e => jl.ne (D.inj pj.1 pl.1 e)
  next mz =>
    have ne4 := D.neMz (by simpa using mz)
    split
    · exact Good.empty _
    next nd =>
    have nd : p.nada = false := by simpa using nd
    rw [Good.flat]
    intro g hg
    obtain ⟨j,l,rfl,aj,jl,lc⟩ := two hg
    have act : ∀ x, tl0 p ≤ x → x < t20 p → D.active x := fun x a b =>
      .inr (.inr (.inl ⟨a,by omega⟩))
    have inT : ∀ x, tl0 p ≤ x → x < t20 p → D.pt x ∈ D.Ty := fun x a b => by
      rw [D.ptEx a b]; exact D.TyEx _ (by omega)
    simp only [addG,hCons,hNil,rNeg,or_false,rl,rTurn D]
    apply imp_iff_not_or.mp
    rintro ⟨ai,_,e⟩
    change D.tri (D.pt i) (D.pt j) (D.pt l)
    rw [e]
    have aj' := act j aj (by omega); have al' := act l (by omega) lc
    exact triA D nd (inT j aj (by omega)) (inT l (by omega) lc) fun e => jl.ne (D.inj aj' al' e)

theorem someLastBlock : Good (val D) (bSomeLast p) := by
  obtain ⟨i,li,ai,e⟩ := D.ontoCore D.aCore
  rw [bSomeLast,addG,hMap]
  exact ⟨i,List.mem_range.mpr li,ai,li,e⟩

/-! ### Rangos entrantes -/

theorem isVarGood (l : GenF.L) : Good (val D) (isVar l) := by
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

/-- Todo alto recibe rango 3 de copa desde un punto anterior. -/
theorem highIn (a : 20 ≤ j) (c : j < GenF.m p) : ∃ i < pre p, D.I true i j 3 := by
  have sz := D.sizes
  have aj : D.active j := .inr (.inl ⟨a,by omega⟩)
  obtain ⟨x,xv,lt,h⟩ := D.hiWit (j-20) (by omega)
  obtain ⟨i,ai,rfl⟩ := D.onto xv
  rw [← D.ptHigh a c] at lt h
  have g : D.live i j := ⟨ai,aj,lt⟩
  exact ⟨i,D.prev g (by omega),⟨g,by rwa [D.g_true]⟩⟩

/-- Toda marca, genérica o posterior recibe rango 3 de tapa desde el núcleo. -/
theorem markIn (a : GenF.m p ≤ j) (c : j < tl0 p) : ∃ i < GenF.m p, D.I false i j 3 := by
  have sz := D.sizes
  have aj : D.active j := .inr (.inl ⟨by omega,by omega⟩)
  have key : ∃ x, (x ∈ D.L ∨ ∃ i < p.h, D.hi i = x) ∧ x < D.pt j ∧ D.F.inc D.V (!D.c) 3 x (D.pt j) := by
    rcases lt_or_ge j (vk0 p) with q | q
    · rw [D.ptMark a q]; exact D.mkWit _ (by omega)
    rcases lt_or_ge j (pre p) with v | v
    · rw [D.ptVk q v]; exact D.vkWit _ (by omega)
    rw [D.ptPos v c]
    obtain ⟨x,xc,_,h⟩ := D.psWit (j - pre p) (by omega) 0
    exact ⟨x,xc,h⟩
  obtain ⟨x,xc,lt,h⟩ := key
  obtain ⟨i,li,ai,rfl⟩ := D.ontoCore xc
  exact ⟨i,li,⟨ai,aj,lt⟩,by rwa [D.g_false]⟩

/-- Un posterior la recibe también desde un punto del núcleo distinto de `u`. -/
theorem postIn {u : ℕ} (a : pre p ≤ j) (c : j < tl0 p) :
    ∃ i < GenF.m p, i ≠ u ∧ D.I false i j 3 := by
  have sz := D.sizes
  have aj : D.active j := .inr (.inl ⟨by omega,by omega⟩)
  obtain ⟨x,xc,ne,lt,h⟩ := D.psWit (j - pre p) (by omega) (D.pt u)
  obtain ⟨i,li,ai,rfl⟩ := D.ontoCore xc
  rw [← D.ptPos a c] at lt h
  exact ⟨i,li,fun e => ne (by rw [e]),⟨ai,aj,lt⟩,by rwa [D.g_false]⟩

theorem witnessBlock (t : Tabs p) : Good (val D) (bWitness t) := by
  have sz := D.sizes
  rw [bWitness,Good.append,Good.append,Good.append]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [Good.flat]
    intro i hi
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
  · split
    · exact Good.empty _
    rw [Good.flat]
    intro i hi
    have bi := mem_upto.mp hi
    obtain ⟨j,lj,ij⟩ := highIn D bi.1 bi.2
    rw [addG,hMap]
    exact ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr lj,by simpa using D.lne ij.1⟩,
      (rI D t true (by omega) (by omega) (by decide : 1 ≤ 4) (by decide)).mpr ij⟩
  · rw [Good.flat]
    intro i hi
    have bi : GenF.m p ≤ i ∧ i < pre p := by
      rcases List.mem_append.mp hi with h | h <;> (have := mem_upto.mp h; omega)
    obtain ⟨j,lj,ij⟩ := markIn D bi.1 (by omega)
    rw [addG,hMap]
    exact ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr lj,by simpa using D.lne ij.1⟩,
      (rI D t false (by omega) (by omega) (by decide : 1 ≤ 4) (by decide)).mpr ij⟩
  rw [Good.flat]
  intro i hi
  have bi := mem_upto.mp hi
  rw [Good.append,Good.flat]
  constructor
  · obtain ⟨j,lj,ij⟩ := markIn D (by omega) bi.2
    rw [addG,hMap]
    exact ⟨j,List.mem_range.mpr lj,
      (rI D t false (by omega) (by omega) (by decide : 1 ≤ 4) (by decide)).mpr ij⟩
  intro u _
  obtain ⟨j,lj,ne,ij⟩ := postIn D (u := u) bi.1 bi.2
  rw [addG,hMap]
  exact ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr lj,by simpa using ne⟩,
    (rI D t false (by omega) (by omega) (by decide : 1 ≤ 4) (by decide)).mpr ij⟩

end ES7.SelFGood
