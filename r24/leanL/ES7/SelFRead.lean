import ES7.SelFPoints

/-! # Lectura de los literales de `../../genF/GenF.lean` en una selección

Valoración de los átomos y significado de cada literal: orden, pares vivos, etiquetas posibles y
umbrales de rango. Sigue a `../../leanK/ES7/SelRead.lean` (camino a 70). -/
noncomputable section
open scoped Classical
namespace ES7.SelFGood
open GenF Sym
variable {p : Par} (D : SelF p) {i j k l r x y : ℕ} {b : Bool}

/-- Con `mezcla`, el punto `x` (posterior, de cola o de la cola del último posterior) está en la
cola de copa del último del núcleo; los de cola, si están activos. -/
def selx (x : ℕ) : Prop := if GenF.isTail p x = true then D.active x else D.pt x ∈ D.Ty

/-- Cuántos de los primeros `i` candidatos están en la cola. -/
def selPrefix (i : ℕ) : ℕ := (((GenF.after p).take i).filter fun x => decide (selx D x)).length
def countSel (i k : ℕ) : Prop := k ≤ selPrefix D i

def val : Atom → Prop
  | .tru => True
  | .occupied i => D.active i
  | .count i k => D.count (i+1) k
  | .countSel i k => countSel D (i+1) k
  | .before i j => D.pt i < D.pt j
  | .live i j => D.live i j
  | .turn i j k => D.T i j k
  | .sel i => D.pt i ∈ D.Ty
  | .last i => D.active i ∧ i < GenF.m p ∧ D.pt i = D.a
  | .incoming b i j r => D.I b i j (r-1)
  | .both a b => val a ∧ val b
  | .extreme b j r i => D.pivot b j (r-1) i
  | .four b i j k => D.live i j ∧ D.live j k ∧
      ∃ x ∈ D.V, D.F.Path4 (D.g b) (D.pt i) x (D.pt j) (D.pt k)
  | .ends b i k => ∃ x y, D.F.Path4 (D.g b) (D.pt i) x y (D.pt k)

theorem rT : reads (val D) T := by change val D .tru; simp [val]
theorem rF : ¬ reads (val D) F := by unfold F; rw [rNeg]; exact not_not.mpr (rT D)
theorem addG (c : List GenF.L) : Good (val D) (add c) ↔ Holds (val D) c :=
  Good.filtered (val D) (rT D) (rF D) c

theorem notF {l : GenF.L} (h : reads (val D) l) : isF l = false := by
  simp only [isF,beq_eq_false_iff_ne]
  rintro rfl
  exact rF D h
theorem isFno {l : GenF.L} (h : isF l = true) : ¬ reads (val D) l := by
  rw [beq_iff_eq.mp h]; exact rF D

theorem hMap {α : Type} (s : List α) (f : α → GenF.L) :
    Holds (val D) (s.map f) ↔ ∃ x ∈ s, reads (val D) (f x) := by
  constructor
  · rintro ⟨a,ha,va⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ⟨x,hx,va⟩
  rintro ⟨x,hx,v⟩
  exact ⟨_,List.mem_map_of_mem hx,v⟩

/-! ### Formas -/

set_option maxHeartbeats 3000000 in
theorem shapes : ∀ m : Fin 20,
    shape m = [lowColumn m 0,lowColumn m 1,lowColumn m 2,0] ∧
    ∀ a : Fin 4, (a.val < ((shape m).filter (0 < ·)).length ↔
      a.val < 3 ∧ 0 < lowColumn m a) := by
  decide +kernel

theorem shEq (hi : i < 20) (hx : x < 3) : sh i x = lowColumn i x := by
  have eq := (shapes ⟨i,hi⟩).1
  change shape i = _ at eq
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
    rw [sh,eq] <;> rfl

theorem lowCore (p : Par) (hi : i < 20) : isCore p i = true :=
  decide_eq_true (by unfold GenF.m; omega)

theorem lowExtent (p : Par) (hi : i < 20) (hx : x < 4) :
    x < maximum p i true ↔ x < 3 ∧ 0 < lowColumn i x := by
  simpa [maximum,lowCore p hi] using (shapes ⟨i,hi⟩).2 ⟨x,hx⟩

theorem capExtent (p : Par) (hi : i < 20) : maximum p i false = lowColumn i 0 := by
  simp [maximum,lowCore p hi,shEq hi (by decide : 0 < 3)]

/-! ### Orden y pares vivos -/

theorem force (hi : D.active i) (hj : D.active j) (ij : i < j) (f : fixed p i j = true) :
    D.pt i < D.pt j := by
  have := D.sizes
  have flip : ¬ D.pt i < D.pt j → D.live j i := fun n =>
    ⟨hj,hi,(le_of_not_gt n).lt_of_ne fun e => ij.ne (D.inj hi hj e.symm)⟩
  have bj := D.activeLt hj
  unfold fixed at f
  split at f
  · exact absurd f (by decide)
  next h1 =>
  split at f
  · exact absurd f (by decide)
  next h2 =>
  simp only [isTail,isPos,isTail2,isMark,isVmk,isHigh,isLow,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at f h1 h2
  rcases f with (((((((t | p') | t2) | mk) | ⟨lj,le⟩) | ⟨hj',o⟩) | vk) | ⟨mj,o⟩)
  · -- j es de cola
    rcases lt_or_ge i (GenF.pre p) with ip | ip
    · exact D.after hi hj ip (by omega)
    rcases lt_or_ge i (GenF.tl0 p) with is | is
    · exact (h1 (.inl ⟨⟨ip,is⟩,t⟩)).elim
    exact D.exUp hj is ij t.2
  · -- j es posterior
    rcases lt_or_ge i (GenF.pre p) with ip | ip
    · exact D.after hi hj ip p'.1
    exact D.posUp hj ip (by omega) ij (by omega)
  · -- j es de la otra cola
    rcases lt_or_ge i (GenF.pre p) with ip | ip
    · exact D.after hi hj ip (by omega)
    rcases lt_or_ge i (GenF.tl0 p) with is | is
    · exact D.posUp hj ip is ij (by omega)
    rcases lt_or_ge i (GenF.t20 p) with ie | ie
    · exact (h1 (.inr ⟨⟨is,ie⟩,t2⟩)).elim
    exact D.t2Up hj ie ij
  · exact D.markUp hj mk.1 mk.2 ij fun h => h2 ⟨mk,h⟩
  · have li := ij.trans lj
    have si := (shapes ⟨i,li⟩).1
    have sj := (shapes ⟨j,lj⟩).1
    simp [si,sj,List.zip] at le
    have := D.inclusion (hi.resolve_right fun h => by omega) (hj.resolve_right fun h => by omega)
      ij.ne (by
        intro r hr
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
        · exact le.1
        · exact le.2.1
        exact le.2.2)
    rwa [SelF.pt,SelF.pt,ite_eq_left li,ite_eq_left lj]
  · rcases lt_or_ge i 20 with li | li
    · by_contra n
      have rev := flip n
      have ext := o.resolve_left fun h => by omega
      rw [capExtent p li] at ext
      have := (D.cell hi li (by decide)).mp
        (D.hitOf rev (r := 0) ⟨rev,Frame.inc.zero⟩ (D.highOut hj'.1 hj'.2 rev))
      omega
    exact D.highUp li ij hj'.2
  · exact D.vkUp hj vk.1 vk.2 ij
  · rcases lt_or_ge i 20 with li | li
    · by_contra n
      have rev := flip n
      have q := (D.cell hi li (by decide)).mp
        (D.hitOf rev (s := 0) (D.srcOut (by omega) (by omega) rev) ⟨rev,Frame.inc.zero⟩)
      have := (lowExtent p li (by decide : 1 < 4)).mpr ⟨by decide,q⟩
      omega
    exfalso
    rcases lt_or_ge i (GenF.m p) with m | m
    · have c : isCore p i = true := decide_eq_true m
      simp [maximum,c,shape,isLow,li.not_gt] at o
    have c : isCore p i = false := decide_eq_false (by omega)
    simp only [maximum,c,Bool.not_false,ite_true] at o
    split at o <;> omega

/-- Un alto y una de las marcas que van antes que todos los altos. -/
theorem revOk (r : rev p i j = true) : D.pt j < D.pt i := by
  have := D.sizes
  simp only [rev,isHigh,isMark,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨⟨h1,h2⟩,m1,m2⟩,k⟩ := r
  rw [D.ptHigh h1 h2,D.ptMark m1 m2]
  exact D.early _ (by omega) (by omega) _ (by omega)

theorem rOrd (hi : D.active i) (hj : D.active j) (ne : i ≠ j) :
    reads (val D) (ord p i j) ↔ D.pt i < D.pt j := by
  unfold ord
  split
  next ij =>
    split
    next r => exact iff_of_false (rF D) (revOk D r).not_gt
    split
    next f => exact iff_of_true (rT D) (force D hi hj ij f)
    exact Iff.rfl
  next ij =>
    have ji : j < i := by omega
    split
    next r => exact iff_of_true (rT D) (revOk D r)
    split
    next f => exact iff_of_false (rF D) (force D hj hi ji f).not_gt
    rw [rNeg]
    change ¬ D.pt j < D.pt i ↔ _
    rw [not_lt]
    exact ⟨fun h => h.lt_of_ne fun e => ne (D.inj hi hj e),le_of_lt⟩

theorem ordOk (g : D.live i j) : isF (ord p i j) = false :=
  notF D ((rOrd D g.1 g.2.1 (D.lne g)).mpr g.2.2)

theorem rLive : reads (val D) (GenF.live p i j) ↔ D.live i j := by
  unfold GenF.live
  split
  next f => exact iff_of_false (rF D) fun g => by simp [ordOk D g] at f
  exact Iff.rfl

include D in
theorem small (li : i < N p) : i < B := li.trans_le D.small

theorem tabL (t : Tabs p) (i : ℕ) (lj : j < B) : t.L i j = GenF.live p i j := by
  rw [Tabs.L,Memo.get_eq]
  unfold B at *
  congr 1 <;> omega
theorem tabA (t : Tabs p) (i : ℕ) (lj : j < B) : t.A i j = allowed p i j := by
  rw [Tabs.A,Memo.get_eq]
  unfold B at *
  congr 1 <;> omega

theorem rL (t : Tabs p) (i : ℕ) (lj : j < N p) : reads (val D) (t.L i j) ↔ D.live i j := by
  rw [tabL t i (small D lj),rLive]

theorem rTurn (i j k : ℕ) : reads (val D) (GenF.turn i j k) ↔ D.T i j k := by
  have e1 : D.T j i k = D.T i j k := D.tri12 _ _ _
  have e2 : D.T i k j = D.T i j k := D.tri23 _ _ _
  have e3 : D.T k i j = D.T i j k := (D.tri12 _ _ _).trans e2
  have e4 : D.T j k i = D.T i j k := (D.tri23 _ _ _).trans e1
  have e5 : D.T k j i = D.T i j k := (D.tri12 _ _ _).trans e4
  by_cases a : i < j <;> by_cases b : k < i <;> by_cases c : k < j <;>
    simp only [GenF.turn,sort3,a,b,c,ite_true,ite_false,Sym.rPos,val,e1,e2,e3,e4,e5]

theorem rSign (b : Bool) (i j k : ℕ) :
    reads (val D) ((GenF.turn i j k).col b) ↔ D.sign b i j k := by
  rw [Sym.rCol]
  cases b <;> simp [SelF.sign,rTurn]

/-! ### Etiquetas -/

def heights (p : Par) (j : ℕ) : List ℕ :=
  if isCore p j then shape j else if isMark p j || isPos p j then [4,4,4] else [4,4,4,4]

theorem dest (lab : D.label i j x y) : ∃ a, (a,x+1) ∈ (heights p j).zipIdx 1 ∧ y < a := by
  have := D.sizes
  have v := D.valid lab
  have x4 := v.x4
  unfold heights
  split
  next hj =>
    have lj : j < GenF.m p := of_decide_eq_true hj
    by_cases small : j < 20
    · obtain ⟨xx,yy⟩ := v.low small
      refine ⟨lowColumn j x,?_,yy⟩
      rw [(show shape j = _ from (shapes ⟨j,small⟩).1)]
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
        simp [List.zipIdx_cons]
    refine ⟨3,?_,v.high (by omega) lj⟩
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [shape,isLow,small,List.zipIdx_cons]
  split
  next hj =>
    simp only [isMark,isPos,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hj
    have x3 : x < 3 := hj.elim (fun h => v.mark h.1 h.2) (fun h => v.post h.1 h.2)
    refine ⟨4,?_,v.y4⟩
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
      simp [List.zipIdx_cons]
  refine ⟨4,?_,v.y4⟩
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [List.zipIdx_cons]

theorem inDomain (lab : D.label i j x y) : (x+1,y+1) ∈ domain p i j := by
  have sz := D.sizes
  obtain ⟨a,ha,ya⟩ := dest D lab
  have v := D.valid lab
  have x4 := v.x4
  have y4 := v.y4
  apply List.mem_flatMap.mpr
  refine ⟨(a,x+1),ha,List.mem_map.mpr ⟨y+1,List.mem_filter.mpr ⟨mem_upto.mpr ⟨by omega,by omega⟩,?_⟩,rfl⟩⟩
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [Bool.and_eq_true,neg,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,isHigh,isLow,isMark,
    isPos,isVmk,Nat.add_sub_cancel]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨li,bad⟩
    obtain ⟨lo,up,ty⟩ := v.src li
    rw [capExtent p li] at bad
    have tx : x ≤ maximum p i true := by
      by_cases xp : 0 < x
      · obtain ⟨x3,col⟩ := up xp
        have := (lowExtent p li (show x-1 < 4 by omega)).mpr ⟨by omega,col⟩
        omega
      omega
    rcases bad with (⟨_,y0⟩ | b1) | b2
    · have xt : x < 3 := by omega
      rw [shEq li xt] at y0
      have := lo xt
      omega
    · omega
    omega
  · rintro ⟨⟨⟨lo,hi⟩,h⟩,_⟩
    have := v.srcHigh lo hi
    omega
  rintro ⟨h,xl⟩
  have src : GenF.m p ≤ i ∧ i < GenF.tl0 p := by
    rcases h with (h | h) | h <;> exact ⟨by omega,by omega⟩
  have := v.srcMark src.1 src.2
  omega

theorem inAllowed (lab : D.label i j x y) : (x+1,y+1) ∈ allowed p i j := by
  simpa [allowed,ordOk D lab.1.1] using inDomain D lab

/-! ### Umbrales -/

theorem coordIn (b : Bool) (u : D.label i j x y) :
    (if b then x else y) + 1 ∈ coords b (allowed p i j) :=
  List.mem_map.mpr ⟨_,inAllowed D u,by cases b <;> rfl⟩

theorem rankLt (b : Bool) (u : D.label i j x y) : (if b then x else y) < 4 := by
  have v := D.valid u
  cases b
  · exact v.y4
  exact v.x4

theorem rAux (b : Bool) (i j n r : ℕ) (pr : 1 ≤ r) (ln : 5 ≤ n+r) :
    reads (val D) (incAux p b i j (coords b (allowed p i j)) n r) ↔ D.I b i j (r-1) := by
  induction n generalizing r with
  | zero =>
    rw [incAux]
    refine iff_of_false (rF D) fun u => ?_
    obtain ⟨x,_,y,_,lab⟩ := D.hasLabel u.1
    have := (D.rank_iff b lab _).mp u
    have := rankLt D b lab
    omega
  | succ n ih =>
    rw [incAux]
    split
    next all =>
      refine iff_of_false (rF D) fun u => ?_
      obtain ⟨x,_,y,_,lab⟩ := D.hasLabel u.1
      have lo := (D.rank_iff b lab _).mp u
      have hi := of_decide_eq_true (List.all_eq_true.mp all _ (coordIn D b lab))
      omega
    split
    next all =>
      rw [rLive]
      refine ⟨fun g => ?_,fun u => u.1⟩
      obtain ⟨x,_,y,_,lab⟩ := D.hasLabel g
      have lo := of_decide_eq_true (List.all_eq_true.mp all _ (coordIn D b lab))
      exact (D.rank_iff b lab _).mpr (by omega)
    split
    next absent =>
      rw [ih _ (by omega) (by omega),Nat.add_sub_cancel]
      constructor <;> intro u <;> obtain ⟨x,_,y,_,lab⟩ := D.hasLabel u.1 <;>
        apply (D.rank_iff b lab _).mpr <;> have lo := (D.rank_iff b lab _).mp u
      · omega
      have ne : (if b then x else y) + 1 ≠ r := by
        intro eq
        have a := coordIn D b lab
        rw [eq] at a
        simp at absent
        exact absent a
      omega
    exact Iff.rfl

theorem tabI (t : Tabs p) (b : Bool) (li : i < B) (lj : j < B) (lr : r < 8) :
    t.I b i j r = incP p b i j r := by
  rw [Tabs.I,Memo.get_eq]
  unfold B at li lj
  unfold incKey B
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> congr 1 <;>
    first | omega | (simp only [beq_iff_eq,beq_eq_false_iff_ne]; omega)

theorem rI (t : Tabs p) (b : Bool) (li : i < N p) (lj : j < N p) (pr : 1 ≤ r) (lr : r < 8) :
    reads (val D) (t.I b i j r) ↔ D.I b i j (r-1) := by
  rw [tabI t b (small D li) (small D lj) lr,incP]
  exact rAux D b i j _ _ pr (by omega)

theorem rS (t : Tabs p) (b : Bool) (li : i < N p) (lj : j < N p) (lr : r < 7) :
    reads (val D) (t.I b i j (r+1)) ↔ D.I b i j r := by
  rw [rI D t b li lj (by omega) (by omega),Nat.add_sub_cancel]

/-! ### Conjunciones -/

def Plain (l : GenF.L) : Prop := l = F ∨ l.sign = true

theorem plainAux (b : Bool) (i j : ℕ) (ps : List ℕ) (n r : ℕ) : Plain (incAux p b i j ps n r) := by
  induction n generalizing r with
  | zero => rw [incAux]; exact .inl rfl
  | succ n ih =>
    rw [incAux]
    split
    · exact .inl rfl
    split
    · unfold GenF.live
      split
      · exact .inl rfl
      exact .inr rfl
    split
    · exact ih _
    exact .inr rfl

theorem plainI (t : Tabs p) (b : Bool) (i j r : ℕ) : Plain (t.I b i j r) := by
  rw [Tabs.I,Memo.get_eq,incP]
  apply plainAux

theorem rBoth {x y : GenF.L} (px : Plain x) (py : Plain y) :
    reads (val D) (bothL x y) ↔ reads (val D) x ∧ reads (val D) y := by
  have t := rT D
  have f := rF D
  unfold bothL
  split
  next h =>
    simp only [Bool.or_eq_true,beq_iff_eq,isF] at h
    rcases h with rfl | rfl
    · simp [t]
    simp [f]
  split
  next h =>
    simp only [Bool.or_eq_true,beq_iff_eq,isF] at h
    rcases h with rfl | rfl
    · simp [t]
    simp [f]
  next h h' =>
    simp only [Bool.or_eq_true,beq_iff_eq,isF,not_or] at h h'
    have sx := px.resolve_left h'.2
    have sy := py.resolve_left h.2
    rcases x with ⟨_,x⟩
    rcases y with ⟨_,y⟩
    simp only at sx sy
    subst sx sy
    exact Iff.rfl

theorem bothBlock {x y : GenF.L} (px : Plain x) (py : Plain y) : Good (val D) (bothEv x y) := by
  unfold bothEv
  split
  · exact Good.empty _
  simp only [Good.append,Good.decl,addG,hCons,hNil,rNeg,rBoth D px py]
  tauto

theorem rActive (hi : i < N p) : reads (val D) (GenF.active p i) ↔ D.active i := by
  have := D.sizes
  unfold GenF.active
  split
  · exact Iff.rfl
  next h =>
    simp only [isLow,isTail,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,not_or,not_and] at h
    refine iff_of_true (rT D) ?_
    rcases lt_or_ge i (GenF.tl0 p) with s | s
    · exact .inr (.inl ⟨by omega,s⟩)
    rcases lt_or_ge i (GenF.t20 p) with e | e
    · have mz : p.mezcla = false := by
        by_contra mz
        exact h.2 (by simpa using mz) s e
      have := D.neMz mz
      exact .inr (.inr (.inl ⟨s,by omega⟩))
    exact .inr (.inr (.inr ⟨e,hi⟩))

end ES7.SelFGood
