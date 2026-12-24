import GenD
import ES7.SymGood
import ES7.Ranks
import ES7.Paths
import ES7.Obstructions

/-! # Los puntos de paso cumplen la familia D (`../genM/GenD.lean`)

`PassD p` recoge puntos de paso de los dos colores de un conjunto equilibrado, con los cuatro
testigos anteriores del primero y los cuatro posteriores del último. `PassD.realise` da una
valoración que cumple todas las cláusulas. El color que la fórmula llama copa es `c`. -/
noncomputable section
namespace ES7
open Finset Frame

structure PassD (p : GenD.Par) where
  S : Finset Point
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  F : Frame S
  K : Finset ℝ
  bal : F.Balanced K
  c : Bool
  q : ℕ → ℝ
  mem : ∀ i < 8 + p.x + p.y, q i ∈ K
  inj : ∀ i < 8 + p.x + p.y, ∀ j < 8 + p.x + p.y, q i = q j → i = j
  up : ∀ i j, i < j → j < 8 + p.x + p.y → ¬ (GenD.isP p i = true ∧ GenD.isQ p j = true) → q i < q j
  first : ∀ j, GenD.isQ p j = true → q 4 < q j
  lastP : p.cup = true → ∀ j, GenD.isQ p j = true → q j < q (3 + p.x)
  lastQ : p.cup = false → ∀ i, GenD.isP p i = true → q i < q (3 + p.x + p.y)
  passP : ∀ i, GenD.isP p i = true → F.Ends c K 5 (q i) ∧ F.Starts c K 5 (q i)
  passQ : ∀ i, GenD.isQ p i = true → F.Ends (!c) K 5 (q i) ∧ F.Starts (!c) K 5 (q i)
  early : ∀ i j k, i < j → j < k → k < 5 → F.turn c (q i) (q j) (q k)
  late : ∀ i j k, i < j → j < k → k < 8 + p.x + p.y → (i = GenD.last p ∨ 4 + p.x + p.y ≤ i) →
    4 + p.x + p.y ≤ j → F.turn (p.cup == c) (q i) (q j) (q k)
  posX : 0 < p.x
  posY : 0 < p.y

namespace PassD
open GenD Sym
variable {p : GenD.Par} (D : PassD p)

theorem KQ : D.K ⊆ D.F.Q := D.bal.1
theorem inQ {i : ℕ} (h : i < 8 + p.x + p.y) : D.q i ∈ D.F.Q := D.KQ (D.mem i h)

/-- Color geométrico de un color de la fórmula. -/
def g (b : Bool) : Bool := b == D.c
theorem g_true : D.g true = D.c := by unfold g; cases D.c <;> rfl
theorem g_false : D.g false = !D.c := by unfold g; cases D.c <;> rfl
theorem g_not (b : Bool) : D.g (!b) = !D.g b := by unfold g; cases b <;> cases D.c <;> rfl

/-- Giro de tres puntos en orden cronológico, sin depender del orden en que se nombran. -/
def tri (a b d : ℝ) : Prop :=
  D.F.turn D.c (min a (min b d)) (a+b+d - min a (min b d) - max a (max b d)) (max a (max b d))

theorem tri12 (a b d : ℝ) : D.tri a b d = D.tri b a d := by
  unfold tri; rw [min_left_comm,max_left_comm,add_comm a b]
theorem tri23 (a b d : ℝ) : D.tri a b d = D.tri a d b := by
  unfold tri; rw [min_comm b d,max_comm b d,add_right_comm]
theorem tri_eq {a b d : ℝ} (ab : a < b) (bd : b < d) : D.tri a b d = D.F.turn D.c a b d := by
  unfold tri
  rw [min_eq_left bd.le,min_eq_left ab.le,max_eq_right bd.le,max_eq_right (ab.trans bd).le]
  congr 1; ring

/-- Valor de cada átomo. En los pares que van al revés los rangos valen 2, que no estorba. -/
def val : Atom → Prop
  | .tru => True
  | .before i j => D.q i < D.q j
  | .turn i j k => D.tri (D.q i) (D.q j) (D.q k)
  | .incoming b i j d => if D.q i < D.q j then D.F.inc D.K (D.g b) (d-1) (D.q i) (D.q j) else d ≤ 2
  | .outgoing b i j d => if D.q i < D.q j then D.F.out D.K (D.g b) (d-1) (D.q i) (D.q j) else d ≤ 2
  | .ends b i l => ∃ x y, D.F.Path4 (D.g b) (D.q i) x y (D.q l)
  | .four b i k l => ∃ x, D.F.Path4 (D.g b) (D.q i) x (D.q k) (D.q l)

theorem rT : Sym.reads D.val GenD.T := by change D.val .tru; trivial
theorem rF : ¬ Sym.reads D.val GenD.F := by
  unfold GenD.F; rw [Sym.rNeg]; exact not_not.mpr D.rT
theorem addG (c : List GenD.L) : Sym.Good D.val (add c) ↔ Holds D.val c :=
  Good.filtered D.val D.rT D.rF c

/-! ### Lectura de los literales -/

theorem rTurn (i j k : ℕ) :
    Sym.reads D.val (GenD.turn i j k) ↔ D.tri (D.q i) (D.q j) (D.q k) := by
  have e1 : D.tri (D.q j) (D.q i) (D.q k) = D.tri (D.q i) (D.q j) (D.q k) := D.tri12 _ _ _
  have e2 : D.tri (D.q i) (D.q k) (D.q j) = D.tri (D.q i) (D.q j) (D.q k) := D.tri23 _ _ _
  have e3 : D.tri (D.q k) (D.q i) (D.q j) = D.tri (D.q i) (D.q j) (D.q k) := (D.tri12 _ _ _).trans e2
  have e4 : D.tri (D.q j) (D.q k) (D.q i) = D.tri (D.q i) (D.q j) (D.q k) := (D.tri23 _ _ _).trans e1
  have e5 : D.tri (D.q k) (D.q j) (D.q i) = D.tri (D.q i) (D.q j) (D.q k) := (D.tri12 _ _ _).trans e4
  by_cases a : i < j <;> by_cases b : k < i <;> by_cases c : k < j <;>
    simp only [GenD.turn,sort3,a,b,c,ite_true,ite_false,Sym.rPos,val,e1,e2,e3,e4,e5]

theorem rOrd {i j : ℕ} (ne : i ≠ j) (hi : i < 8 + p.x + p.y) (hj : j < 8 + p.x + p.y) :
    Sym.reads D.val (ord p i j) ↔ D.q i < D.q j := by
  have key : ∀ i j, i < j → j < 8 + p.x + p.y → (Sym.reads D.val (ordUp p i j) ↔ D.q i < D.q j) := by
    intro i j ij hj
    unfold ordUp
    split
    next pq =>
      have pi : isP p i = true := by simpa using (Bool.and_eq_true _ _ ▸ pq : _ ∧ _).1
      have qj : isQ p j = true := by simpa using (Bool.and_eq_true _ _ ▸ pq : _ ∧ _).2
      split
      next h => rw [beq_iff_eq.mp h]; exact iff_of_true D.rT (D.first j qj)
      split
      next h =>
        have h := Bool.and_eq_true _ _ ▸ h
        rw [beq_iff_eq.mp h.2]
        exact iff_of_false D.rF (D.lastP h.1 j qj).not_gt
      split
      next h =>
        have h := Bool.and_eq_true _ _ ▸ h
        rw [beq_iff_eq.mp h.2]
        exact iff_of_true D.rT (D.lastQ (by simpa using h.1) i pi)
      exact Iff.rfl
    next pq => exact iff_of_true D.rT (D.up i j ij hj (by simpa using pq))
  unfold ord
  split
  next ij => exact key i j ij hj
  next ij =>
    rw [Sym.rNeg,key j i (by omega) hi,not_lt]
    exact le_iff_lt_or_eq.trans (or_iff_left fun e => ne (D.inj i hi j hj e))

variable {i j k l : ℕ}

/-- El color de un giro, leído en la fórmula. -/
theorem rSign (b : Bool) (hi : i < 8 + p.x + p.y) (hj : j < 8 + p.x + p.y) (hk : k < 8 + p.x + p.y)
    (ij : D.q i < D.q j) (jk : D.q j < D.q k) :
    Sym.reads D.val ((GenD.turn i j k).col b) ↔ D.F.turn (D.g b) (D.q i) (D.q j) (D.q k) := by
  rw [Sym.rCol,D.rTurn,D.tri_eq ij jk]
  cases b
  · rw [D.g_false]
    refine ⟨fun h => ?_,fun h h' => h'.flip h⟩
    exact (turn_cases D.gp D.c (D.inQ hi) (D.inQ hj) (D.inQ hk) ij jk).resolve_left h
  · rw [D.g_true]; rfl

theorem incFour (b : Bool) (hi : i < 8 + p.x + p.y) (hj : j < 8 + p.x + p.y) (ij : D.q i < D.q j) :
    ¬ D.F.inc D.K (D.g b) 4 (D.q i) (D.q j) := fun h =>
  D.bal.2 _ (h.witness D.KQ (D.mem i hi) (D.mem j hj) ij).1.has
theorem outFour (b : Bool) (hi : i < 8 + p.x + p.y) (hj : j < 8 + p.x + p.y) (ij : D.q i < D.q j) :
    ¬ D.F.out D.K (D.g b) 4 (D.q i) (D.q j) := fun h =>
  D.bal.2 _ (h.witness D.KQ (D.mem i hi) (D.mem j hj) ij).1.has

theorem rInc (b : Bool) {d : ℕ} (d1 : 1 ≤ d) (d5 : d ≤ 5) (hi : i < 8 + p.x + p.y)
    (hj : j < 8 + p.x + p.y) (ij : D.q i < D.q j) :
    Sym.reads D.val (GenD.inc b i j d) ↔ D.F.inc D.K (D.g b) (d-1) (D.q i) (D.q j) := by
  unfold GenD.inc
  split
  next h => rw [show d = 1 by omega]; exact iff_of_true D.rT inc.zero
  split
  next h => rw [show d = 5 by omega]; exact iff_of_false D.rF (D.incFour b hi hj ij)
  simp only [Sym.rPos,val,ij,ite_true]

theorem rOut (b : Bool) {d : ℕ} (d1 : 1 ≤ d) (d5 : d ≤ 5) (hi : i < 8 + p.x + p.y)
    (hj : j < 8 + p.x + p.y) (ij : D.q i < D.q j) :
    Sym.reads D.val (GenD.out b i j d) ↔ D.F.out D.K (D.g b) (d-1) (D.q i) (D.q j) := by
  unfold GenD.out
  split
  next h => rw [show d = 1 by omega]; exact iff_of_true D.rT out.zero
  split
  next h => rw [show d = 5 by omega]; exact iff_of_false D.rF (D.outFour b hi hj ij)
  simp only [Sym.rPos,val,ij,ite_true]

/-! ### Hechos geométricos de los puntos de paso -/

theorem isPlt (h : isP p i = true) : 4 ≤ i ∧ i < 4 + p.x := by simpa [isP] using h
theorem isQlt (h : isQ p i = true) : 4 + p.x ≤ i ∧ i < 4 + p.x + p.y := by simpa [isQ] using h

/-- Tras el final de una cinco-cadena, todo par prolonga una del otro color. -/
theorem edge_out {S' : Finset Point} {F : Frame S'} {K : Finset ℝ} (gp : GeneralPosition S') (bal : F.Balanced K) {c : Bool}
    {a b : ℝ} (e : F.Ends c K 5 a) (hb : b ∈ K) (ab : a < b) : F.inc K (!c) 1 a b := by
  obtain ⟨T,ts,tl,tc,at',mx⟩ := e
  obtain ⟨i,hi,ia,last⟩ := penultimate at' (by omega) mx
  have sub := Subset.trans ts bal.1
  rcases turn_cases gp c (sub hi) (sub at') (bal.1 hb) ia ab with t | t
  · exact (bal.2 c ⟨insert b T,insert_subset hb ts,by
      rw [card_insert_of_notMem (fun h => ab.not_ge (mx b h)),tl],
      tc.append sub hi at' (bal.1 hb) ia ab last t⟩).elim
  exact ⟨i,ts hi,ia,t,trivial⟩

/-- Todo par que llega al comienzo de una cinco-cadena empieza una del otro color. -/
theorem edge_in {S' : Finset Point} {F : Frame S'} {K : Finset ℝ} (gp : GeneralPosition S') (bal : F.Balanced K) {c : Bool}
    {a b : ℝ} (s : F.Starts c K 5 b) (ha : a ∈ K) (ab : a < b) : F.out K (!c) 1 a b := by
  obtain ⟨T,ts,tl,tc,bt,mn⟩ := s
  obtain ⟨i,hi,bi,first⟩ := second bt (by omega) mn
  have sub := Subset.trans ts bal.1
  rcases turn_cases gp c (bal.1 ha) (sub bt) (sub hi) ab bi with t | t
  · exact (bal.2 c ⟨insert a T,insert_subset ha ts,by
      rw [card_insert_of_notMem (fun h => ab.not_ge (mn a h)),tl],
      tc.prepend sub (bal.1 ha) bt hi ab bi first t⟩).elim
  exact ⟨i,ts hi,bi,t,trivial⟩

/-- Entre puntos de paso de un color no hay cuatro en cadena del otro. -/
theorem no_four {S' : Finset Point} {F : Frame S'} {K : Finset ℝ} (gp : GeneralPosition S') (bal : F.Balanced K) {c : Bool}
    {a b d e : ℝ} (ea : F.Ends c K 5 a) (se : F.Starts c K 5 e) (ha : a ∈ K) (hb : b ∈ K)
    (hd : d ∈ K) (he : e ∈ K) (ab : a < b) (bd : b < d) (de : d < e) (t : F.turn (!c) a b d)
    (u : F.turn (!c) b d e) : False := by
  have i1 := edge_out gp bal ea hb ab
  have i3 := (i1.next ha ab t).next hb bd u
  have o1 := edge_in gp bal se hd de
  exact bal.2 _ (glue i3 o1 bal.1 hd he de)

/-! ### Cláusulas -/

theorem orderBlock : Sym.Good D.val (bOrder p) := by
  unfold bOrder
  simp only [Good.append,Good.flat]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro g _
    split
    · split <;> simp
    · simp
  · intro g hg
    split
    next i j =>
      have hs := (combo hg).2
      rw [Good.flat]
      intro q hq
      have mi := mem_upto.mp (hs.subset (by simp : i ∈ [i,j]))
      have mj := mem_upto.mp (hs.subset (by simp : j ∈ [i,j]))
      have mq := mem_upto.mp hq
      have lt : i < j := by
        have := (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h 4) :
          (upto 4 (4+p.x)).Pairwise (· < ·)).sublist hs
        simpa using this
      rw [D.addG]
      simp only [Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
      rw [D.rOrd (by omega) (by omega) (by omega),D.rOrd (by omega) (by omega) (by omega)]
      refine imp_iff_not_or.mp fun h => (D.up i j lt (by omega) fun h => ?_).trans h
      have := isQlt h.2; omega
    · simp
  · intro g hg
    split
    next q r =>
      have hs := (combo hg).2
      rw [Good.flat]
      intro i hi
      have mq := mem_upto.mp (hs.subset (by simp : q ∈ [q,r]))
      have mr := mem_upto.mp (hs.subset (by simp : r ∈ [q,r]))
      have mi := mem_upto.mp hi
      have lt : q < r := by
        have := (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h (4+p.x)) :
          (upto (4+p.x) (4+p.x+p.y)).Pairwise (· < ·)).sublist hs
        simpa using this
      rw [D.addG]
      simp only [Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
      rw [D.rOrd (by omega) (by omega) (by omega),D.rOrd (by omega) (by omega) (by omega)]
      refine imp_iff_not_or.mp fun h => h.trans (D.up q r lt (by omega) fun h => ?_)
      have := isPlt h.1; omega
    · simp

theorem turnsBlock : Sym.Good D.val (bTurns p) := by
  unfold bTurns
  simp only [Good.flat]
  intro g _
  split <;> simp

theorem chainsBlock : Sym.Good D.val (bChains p) := by
  unfold bChains
  simp only [Good.append,Good.flat]
  constructor
  · intro g hg
    obtain ⟨len,sub⟩ := combo hg
    match g, len with
    | [i,j,k], _ =>
      have s := List.pairwise_lt_range.sublist sub
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
      have hk := List.mem_range.mp (sub.subset (by simp : k ∈ [i,j,k]))
      have ij := s.1.1; have jk := s.2.1
      have np : ∀ a b, a < b → b < 5 → D.q a < D.q b := fun a b ab hb =>
        D.up a b ab (by omega) fun h => by have := isQlt h.2; have := D.posX; omega
      rw [D.addG]
      simp only [Sym.hCons,Sym.hNil,or_false,sg]
      rw [D.rTurn,D.tri_eq (np i j ij (by omega)) (np j k jk hk)]
      exact D.early i j k ij jk hk
  · intro g hg
    obtain ⟨len,sub⟩ := combo hg
    match g, len with
    | [i,j,k], _ =>
      have low : last p < 4 + p.x + p.y := by
        unfold last; have := D.posX; have := D.posY; split <;> omega
      have pw : (last p :: upto (4+p.x+p.y) (8+p.x+p.y)).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨fun a ha => ?_,?_⟩
        · have := mem_upto.mp ha; omega
        exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h _)
      have s := pw.sublist sub
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
      have ij := s.1.1; have jk := s.2.1
      have cl : ∀ a ∈ [i,j,k], a = last p ∨ 4+p.x+p.y ≤ a ∧ a < 8+p.x+p.y := fun a ha =>
        (List.mem_cons.mp (sub.subset ha)).imp id fun h => mem_upto.mp h
      have ci := cl i (by simp); have cj := cl j (by simp); have ck := cl k (by simp)
      have hj : 4+p.x+p.y ≤ j := by omega
      have hk : k < 8+p.x+p.y := by omega
      have o1 : D.q i < D.q j := D.up i j ij (by omega) fun h => by have := isQlt h.2; omega
      have o2 : D.q j < D.q k := D.up j k jk hk fun h => by have := isQlt h.2; omega
      rw [D.addG]
      simp only [Sym.hCons,Sym.hNil,or_false,sg]
      rw [D.rSign _ (by omega) (by omega) hk o1 o2]
      exact D.late i j k ij jk hk (ci.imp id (·.1)) hj

theorem pairBlock (hi : i < 8 + p.x + p.y) (hj : j < 8 + p.x + p.y) : Sym.Good D.val (bPair p i j) := by
  unfold bPair
  by_cases rev : D.q i < D.q j
  · rw [Good.branch]
    refine ⟨fun _ => Good.empty _,fun _ => ?_⟩
    have down : ∀ b d, d ∈ [2,3,4] → Sym.Good D.val (add [(GenD.inc b i j d).neg,GenD.inc b i j (d-1)]) ∧
        Sym.Good D.val (add [(GenD.out b i j d).neg,GenD.out b i j (d-1)]) ∧
        Sym.Good D.val (add [(GenD.inc b i j d).neg,(GenD.out b i j (6-d)).neg]) := by
      intro b d hd
      have hd : 2 ≤ d ∧ d ≤ 4 := by simp at hd; omega
      simp only [D.addG,Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
      rw [D.rInc b (by omega) (by omega) hi hj rev,D.rInc b (by omega) (by omega) hi hj rev,
        D.rOut b (by omega) (by omega) hi hj rev,D.rOut b (by omega) (by omega) hi hj rev,
        D.rOut b (by omega) (by omega) hi hj rev]
      have e : d - 1 = (d-1-1)+1 := by omega
      refine ⟨imp_iff_not_or.mp fun h => ?_,imp_iff_not_or.mp fun h => ?_,not_and_or.mp fun h => ?_⟩
      · rw [e] at h; exact h.shrink
      · rw [e] at h; exact h.shrink
      have := glue h.1 h.2 D.KQ (D.mem i hi) (D.mem j hj) rev
      rw [show d-1+(6-d-1)+2 = 6 by omega] at this
      exact D.bal.2 _ this
    simp only [Good.append,Good.flat,Good.branch,Good.empty,implies_true,and_true,Good.decl,true_and]
    refine ⟨⟨⟨⟨fun b _ => ⟨⟨fun d hd => (down b d hd).1,fun d hd => (down b d hd).2.1⟩,
      fun d hd => (down b d hd).2.2⟩,fun h => ?_⟩,fun h => ?_⟩,fun h => ?_⟩,fun h => ?_⟩ <;>
      rw [D.addG] <;> simp only [Sym.hCons,Sym.hNil,or_false]
    · rw [D.rInc false (by omega) (by omega) hi hj rev,D.g_false]
      exact edge_out D.gp D.bal (D.passP i h).1 (D.mem j hj) rev
    · rw [D.rOut false (by omega) (by omega) hi hj rev,D.g_false]
      exact edge_in D.gp D.bal (D.passP j h).2 (D.mem i hi) rev
    · rw [D.rInc true (by omega) (by omega) hi hj rev,D.g_true]
      have := edge_out D.gp D.bal (D.passQ i h).1 (D.mem j hj) rev
      rwa [Bool.not_not] at this
    · rw [D.rOut true (by omega) (by omega) hi hj rev,D.g_true]
      have := edge_in D.gp D.bal (D.passQ j h).2 (D.mem i hi) rev
      rwa [Bool.not_not] at this
  · -- el par va al revés: rangos 2
    have rI : ∀ b d, 1 ≤ d → d ≤ 5 → (Sym.reads D.val (GenD.inc b i j d) ↔ d ≤ 2) := by
      intro b d d1 d5
      unfold GenD.inc
      split
      next h => exact iff_of_true D.rT (by omega)
      split
      next h => exact iff_of_false D.rF (by omega)
      simp only [Sym.rPos,val,rev,ite_false]
    have rO : ∀ b d, 1 ≤ d → d ≤ 5 → (Sym.reads D.val (GenD.out b i j d) ↔ d ≤ 2) := by
      intro b d d1 d5
      unfold GenD.out
      split
      next h => exact iff_of_true D.rT (by omega)
      split
      next h => exact iff_of_false D.rF (by omega)
      simp only [Sym.rPos,val,rev,ite_false]
    rw [Good.branch]
    refine ⟨fun _ => Good.empty _,fun _ => ?_⟩
    have down : ∀ b d, d ∈ [2,3,4] → Sym.Good D.val (add [(GenD.inc b i j d).neg,GenD.inc b i j (d-1)]) ∧
        Sym.Good D.val (add [(GenD.out b i j d).neg,GenD.out b i j (d-1)]) ∧
        Sym.Good D.val (add [(GenD.inc b i j d).neg,(GenD.out b i j (6-d)).neg]) := by
      intro b d hd
      have hd : 2 ≤ d ∧ d ≤ 4 := by simp at hd; omega
      simp only [D.addG,Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
      rw [rI b d (by omega) (by omega),rI b (d-1) (by omega) (by omega),rO b d (by omega) (by omega),
        rO b (d-1) (by omega) (by omega),rO b (6-d) (by omega) (by omega)]
      omega
    simp only [Good.append,Good.flat,Good.branch,Good.empty,implies_true,and_true,Good.decl,true_and]
    refine ⟨⟨⟨⟨fun b _ => ⟨⟨fun d hd => (down b d hd).1,fun d hd => (down b d hd).2.1⟩,
      fun d hd => (down b d hd).2.2⟩,fun h => ?_⟩,fun h => ?_⟩,fun h => ?_⟩,fun h => ?_⟩ <;>
      rw [D.addG] <;> simp only [Sym.hCons,Sym.hNil,or_false]
    · exact (rI _ 2 (by omega) (by omega)).mpr le_rfl
    · exact (rO _ 2 (by omega) (by omega)).mpr le_rfl
    · exact (rI _ 2 (by omega) (by omega)).mpr le_rfl
    · exact (rO _ 2 (by omega) (by omega)).mpr le_rfl

theorem growBlock (hi : i < 8 + p.x + p.y) (hj : j < 8 + p.x + p.y) (hk : k < 8 + p.x + p.y)
    (nij : i ≠ j) (njk : j ≠ k) : Sym.Good D.val (bGrow p i j k) := by
  unfold bGrow
  simp only [Good.flat,Good.append,Good.branch,Good.empty,implies_true,and_true,D.addG,
    Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
  rw [D.rOrd nij hi hj,D.rOrd njk hj hk]
  by_cases ij : D.q i < D.q j
  swap
  · simp [ij]
  by_cases jk : D.q j < D.q k
  swap
  · simp [jk]
  have ik := ij.trans jk
  intro b _ d hd
  have hd : 1 ≤ d ∧ d ≤ 4 := by simp at hd; omega
  simp only [ij,jk,not_true_eq_false,false_or]
  rw [D.rSign b hi hj hk ij jk,D.rInc b (by omega) (by omega) hi hj ij,
    D.rInc b (by omega) (by omega) hj hk jk,D.rOut b (by omega) (by omega) hj hk jk,
    D.rOut b (by omega) (by omega) hi hj ij,D.rInc b (by omega) (by omega) hi hk ik,
    D.rOut b (by omega) (by omega) hi hk ik]
  have e : d + 1 - 1 = (d-1)+1 := by omega
  rw [e]
  have mi := D.mem i hi; have mj := D.mem j hj; have mk := D.mem k hk
  have qi := D.KQ mi; have qj := D.KQ mj; have qk := D.KQ mk
  have cs := turn_cases D.gp (D.g b) qi qj qk ij jk
  refine ⟨⟨?_,?_⟩,fun _ => ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩⟩
  · by_cases t : D.F.turn (D.g b) (D.q i) (D.q j) (D.q k)
    · exact .inr (imp_iff_not_or.mp fun h => h.next mi ij t)
    exact .inl t
  · by_cases t : D.F.turn (D.g b) (D.q i) (D.q j) (D.q k)
    · exact .inr (imp_iff_not_or.mp fun h => h.next mk jk t)
    exact .inl t
  · by_cases t : D.F.turn (D.g b) (D.q i) (D.q j) (D.q k)
    · exact .inr (imp_iff_not_or.mp fun h => h.raise D.KQ qi qj qk ij jk t)
    exact .inl t
  · by_cases t : D.F.turn (D.g b) (D.q i) (D.q j) (D.q k)
    · exact .inr (imp_iff_not_or.mp fun h => h.raise D.KQ qi qj qk ij jk t)
    exact .inl t
  · rcases cs with t | t
    · exact .inl t
    exact .inr (imp_iff_not_or.mp fun h => h.lower D.gp D.KQ qi qj qk ij jk t)
  · rcases cs with t | t
    · exact .inl t
    exact .inr (imp_iff_not_or.mp fun h => h.lower D.gp D.KQ qi qj qk ij jk t)

/-- Regla de las cuatro posiciones, para los dos colores. -/
theorem packs (hi : i < 8 + p.x + p.y) (hj : j < 8 + p.x + p.y) (hk : k < 8 + p.x + p.y)
    (hl : l < 8 + p.x + p.y) (ij : D.q i < D.q j) (jk : D.q j < D.q k) (kl : D.q k < D.q l) (b : Bool) :
    (D.F.turn b (D.q i) (D.q j) (D.q k) → D.F.turn b (D.q i) (D.q k) (D.q l) →
      D.F.turn b (D.q i) (D.q j) (D.q l)) ∧
    (D.F.turn b (D.q i) (D.q j) (D.q k) → D.F.turn b (D.q j) (D.q k) (D.q l) →
      D.F.turn b (D.q i) (D.q j) (D.q l) ∧ D.F.turn b (D.q i) (D.q k) (D.q l)) ∧
    (D.F.turn b (D.q i) (D.q j) (D.q l) → D.F.turn b (D.q j) (D.q k) (D.q l) →
      D.F.turn b (D.q i) (D.q k) (D.q l)) :=
  ⟨skip_right (D.inQ hi) (D.inQ hj) (D.inQ hk) (D.inQ hl) ij jk kl,
   join (D.inQ hi) (D.inQ hj) (D.inQ hk) (D.inQ hl) ij jk kl,
   skip_left (D.inQ hi) (D.inQ hj) (D.inQ hk) (D.inQ hl) ij jk kl⟩

/-- Las dos alternancias prohibidas de un trío de signos. -/
theorem alternate {e f g e' f' g' : Prop} (h : e → g → f) (h' : e' → g' → f') (ce : e ∨ e')
    (cg : g ∨ g') (nf : f' → ¬ f) : (¬ e ∨ f ∨ ¬ g) ∧ (e ∨ ¬ f ∨ g) := by
  constructor
  · by_cases a : e
    · by_cases b : g
      · exact .inr (.inl (h a b))
      exact .inr (.inr b)
    exact .inl a
  rcases ce with a | a
  · exact .inl a
  rcases cg with b | b
  · exact .inr (.inr b)
  exact .inr (.inl (nf (h' a b)))

theorem packetBlock (hi : i < 8 + p.x + p.y) (hj : j < 8 + p.x + p.y) (hk : k < 8 + p.x + p.y)
    (hl : l < 8 + p.x + p.y) (nij : i ≠ j) (njk : j ≠ k) (nkl : k ≠ l) :
    Sym.Good D.val (bPacket p i j k l) := by
  unfold bPacket
  simp only [Good.flat,Good.append,Good.branch,Good.empty,implies_true,and_true,true_and,Good.decl,Good.decl2,D.addG,
    Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
  rw [D.rOrd nij hi hj,D.rOrd njk hj hk,D.rOrd nkl hk hl]
  by_cases ij : D.q i < D.q j
  swap
  · simp [ij]
  by_cases jk : D.q j < D.q k
  swap
  · simp [jk]
  by_cases kl : D.q k < D.q l
  swap
  · simp [kl]
  have ik := ij.trans jk
  have jl := jk.trans kl
  simp only [ij,jk,kl,not_true_eq_false,false_or]
  have su := fun b => D.rSign b hi hj hk ij jk
  have sz := fun b => D.rSign b hj hk hl jk kl
  have tu : Sym.reads D.val (GenD.turn i j k) ↔ D.F.turn D.c (D.q i) (D.q j) (D.q k) := by
    rw [D.rTurn,D.tri_eq ij jk]
  have tv : Sym.reads D.val (GenD.turn i j l) ↔ D.F.turn D.c (D.q i) (D.q j) (D.q l) := by
    rw [D.rTurn,D.tri_eq ij jl]
  have tw : Sym.reads D.val (GenD.turn i k l) ↔ D.F.turn D.c (D.q i) (D.q k) (D.q l) := by
    rw [D.rTurn,D.tri_eq ik kl]
  have tz : Sym.reads D.val (GenD.turn j k l) ↔ D.F.turn D.c (D.q j) (D.q k) (D.q l) := by
    rw [D.rTurn,D.tri_eq jk kl]
  have pc := D.packs hi hj hk hl ij jk kl D.c
  have pn := D.packs hi hj hk hl ij jk kl (!D.c)
  have cu := turn_cases D.gp D.c (D.inQ hi) (D.inQ hj) (D.inQ hk) ij jk
  have cv := turn_cases D.gp D.c (D.inQ hi) (D.inQ hj) (D.inQ hl) ij jl
  have cw := turn_cases D.gp D.c (D.inQ hi) (D.inQ hk) (D.inQ hl) ik kl
  have cz := turn_cases D.gp D.c (D.inQ hj) (D.inQ hk) (D.inQ hl) jk kl
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> dsimp only
    · rw [tu,tv,tw]
      exact alternate pc.1 pn.1 cu cw fun h h' => h'.flip h
    · rw [tu,tv,tz]
      exact alternate (fun a b => (pc.2.1 a b).1) (fun a b => (pn.2.1 a b).1) cu cz fun h h' => h'.flip h
    · rw [tu,tw,tz]
      exact alternate (fun a b => (pc.2.1 a b).2) (fun a b => (pn.2.1 a b).2) cu cz fun h h' => h'.flip h
    · rw [tv,tw,tz]
      exact alternate pc.2.2 pn.2.2 cv cz fun h h' => h'.flip h
  · intro h
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at h
    rw [tu,tz]
    by_contra! no
    exact no_four D.gp D.bal (D.passP i h.1).1 (D.passP l h.2.2.2).2 (D.mem i hi) (D.mem j hj)
      (D.mem k hk) (D.mem l hl) ij jk kl (cu.resolve_left no.1) (cz.resolve_left no.2)
  · intro h
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at h
    rw [tu,tz,← not_and_or]
    rintro ⟨a,b⟩
    exact no_four D.gp D.bal (D.passQ i h.1).1 (D.passQ l h.2.2.2).2 (D.mem i hi) (D.mem j hj)
      (D.mem k hk) (D.mem l hl) ij jk kl (by simpa using a) (by simpa using b)
  · intro b _
    simp only [su,sz,Sym.rPos,val]
    have qi := D.inQ hi; have qj := D.inQ hj; have qk := D.inQ hk; have ql := D.inQ hl
    refine ⟨⟨?_,?_⟩,?_⟩
    · by_cases a : D.F.turn (D.g b) (D.q i) (D.q j) (D.q k)
      swap
      · exact .inl a
      by_cases e : D.F.turn (D.g b) (D.q j) (D.q k) (D.q l)
      swap
      · exact .inr (.inl e)
      exact .inr (.inr ⟨_,_,⟨qi,qj,qk,ql,ij,jk,kl,a,e⟩⟩)
    · by_cases a : D.F.turn (D.g b) (D.q i) (D.q j) (D.q k)
      swap
      · exact .inl a
      by_cases e : D.F.turn (D.g b) (D.q j) (D.q k) (D.q l)
      swap
      · exact .inr (.inl e)
      exact .inr (.inr ⟨_,⟨qi,qj,qk,ql,ij,jk,kl,a,e⟩⟩)
    · by_contra! no
      obtain ⟨⟨x,P⟩,e,⟨u,w,P'⟩⟩ := no
      rw [D.g_not] at P'
      exact clash54 D.avoid (show D.F.Path5 (D.g b) (D.q i) x (D.q j) (D.q k) (D.q l) from
        ⟨P.ma,P.mb,P.md,P.me,ql,P.lab,P.lbd,P.lde,kl,P.tabd,P.tbde,e⟩) P'

/-- **Enlace de la familia D.** -/
theorem realise (D : PassD p) : ∃ v, Sym.Input (blocks p) v := by
  refine ⟨D.val,Input.of_blocks _ fun b hb => ?_⟩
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
end ES7

#print axioms ES7.PassD.realise
