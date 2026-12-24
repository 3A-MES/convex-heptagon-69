import ES7.SelM
import ES7.Ranks
import ES7.Paths
import ES7.Obstructions

/-! # Los puntos nombrados de una selección y sus rangos

Sigue a `../leanG/ES7/GNames.lean` y `GGeometry.lean` (Codex, a partir de Ali Uyar, MIT), para
las familias S y C. Nombres: 0…19 los bajos por su forma, luego los altos, las marcas y los
cuatro puntos finales. -/
noncomputable section
namespace ES7.SelM
open Finset Frame
variable {p : GenM.Par} (D : SelM p) {i j k l r x y : ℕ} {b : Bool}

include D in
theorem sizes : GenM.m p = 20 + p.h ∧ GenM.pre p = GenM.m p + GenM.nMark p ∧
    GenM.N p = GenM.pre p + 4 ∧ (p.task = .S → GenM.nMark p = 0) ∧
    (p.task = .C → GenM.nMark p = p.h) ∧ (p.task = .M → GenM.nMark p = 4) := by
  rcases D.task with t | t | t <;>
    simp [GenM.N,GenM.pre,GenM.m,GenM.nMark,GenM.nTail,GenM.late,GenM.full,t]

def pt (i : ℕ) : ℝ :=
  if i < 20 then D.owner i else if i < GenM.m p then D.hi (i-20)
  else if i < GenM.pre p then D.mr (i - GenM.m p) else D.tl (i - GenM.pre p)

def active (i : ℕ) : Prop := i ∈ D.names ∨ 20 ≤ i ∧ i < GenM.N p
def live (i j : ℕ) : Prop := D.active i ∧ D.active j ∧ D.pt i < D.pt j

theorem activeLt (h : D.active i) : i < GenM.N p := by
  have := D.sizes
  rcases h with h | h
  · have := D.below h; omega
  exact h.2

theorem ptLow (h : D.active i) (l : i < 20) : D.pt i ∈ D.L ∧ D.index (D.pt i) = i := by
  rw [pt,ite_eq_left l]
  exact D.owns (h.resolve_right fun h => by omega)
theorem ptHigh (a : 20 ≤ i) (b : i < GenM.m p) : D.pt i = D.hi (i-20) := by
  rw [pt,ite_eq_right (by omega),ite_eq_left b]
theorem ptMark (a : GenM.m p ≤ i) (b : i < GenM.pre p) : D.pt i = D.mr (i-GenM.m p) := by
  have := D.sizes
  rw [pt,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left b]
theorem ptTail (a : GenM.pre p ≤ i) : D.pt i = D.tl (i-GenM.pre p) := by
  have := D.sizes
  rw [pt,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem mem (h : D.active i) : D.pt i ∈ D.V := by
  have := D.sizes
  have := D.activeLt h
  rcases lt_or_ge i 20 with l | l
  · exact D.LV (D.ptLow h l).1
  rcases lt_or_ge i (GenM.m p) with m | m
  · rw [D.ptHigh l m]; exact D.hiV _ (by omega)
  rcases lt_or_ge i (GenM.pre p) with q | q
  · rw [D.ptMark m q]; exact D.mkV _ (by omega)
  rw [D.ptTail q]; exact D.tlV _ (by omega)

theorem inQ (h : D.active i) : D.pt i ∈ D.F.Q := D.VQ (D.mem h)

theorem coreLe (h : D.active i) (l : i < GenM.m p) : D.pt i ≤ D.a := by
  have := D.sizes
  rcases lt_or_ge i 20 with q | q
  · exact D.aL _ (D.ptLow h q).1
  rw [D.ptHigh q l]; exact D.aH _ (by omega)

theorem markLt (a : GenM.m p ≤ i) (b : i < GenM.pre p) : D.pt i < D.a := by
  have := D.sizes
  rw [D.ptMark a b]; exact D.aM _ (by omega)

theorem prefixLe (h : D.active i) (l : i < GenM.pre p) : D.pt i ≤ D.a := by
  rcases lt_or_ge i (GenM.m p) with q | q
  · exact D.coreLe h q
  exact (D.markLt q l).le

theorem tailGt (a : GenM.pre p ≤ i) (b : i < GenM.N p) : D.a < D.pt i := by
  have := D.sizes
  rw [D.ptTail a]; exact D.aT _ (by omega)

theorem after (hi : D.active i) (hj : D.active j) (ij : i < j) (t : GenM.pre p ≤ j) :
    D.pt i < D.pt j := by
  have := D.sizes
  have bj := D.activeLt hj
  rcases lt_or_ge i (GenM.pre p) with q | q
  · exact (D.prefixLe hi q).trans_lt (D.tailGt t bj)
  rw [D.ptTail q,D.ptTail t]
  exact D.tlLt _ _ (by omega) (by omega)

theorem markUp (hj : D.active j) (a : GenM.m p ≤ i) (b : i < GenM.pre p) (ij : i < j) :
    D.pt i < D.pt j := by
  have := D.sizes
  have bj := D.activeLt hj
  rcases lt_or_ge j (GenM.pre p) with q | q
  · rw [D.ptMark a b,D.ptMark (by omega) q]
    exact D.mkLt _ _ (by omega) (by omega)
  exact (D.markLt a b).trans (D.tailGt q bj)

theorem highUp (a : 20 ≤ i) (ij : i < j) (b : j < GenM.m p) : D.pt i < D.pt j := by
  have := D.sizes
  rw [D.ptHigh a (by omega),D.ptHigh (by omega) b]
  exact D.hiLt _ _ (by omega) (by omega)

theorem inj (hi : D.active i) (hj : D.active j) (e : D.pt i = D.pt j) : i = j := by
  have s := D.sizes
  have one : ∀ i j, D.active i → D.active j → i < j → D.pt i ≠ D.pt j := by
    intro i j ai aj ij h
    rcases lt_or_ge j (GenM.pre p) with q | q
    swap
    · exact (D.after ai aj ij q).ne h
    rcases lt_or_ge i (GenM.m p) with m | m
    swap
    · exact (D.markUp aj m (by omega) ij).ne h
    rcases lt_or_ge i 20 with li | li
    · have il := (D.ptLow ai li).1
      rcases lt_or_ge j 20 with lj | lj
      · exact ij.ne ((D.ptLow ai li).2.symm.trans ((congrArg D.index h).trans (D.ptLow aj lj).2))
      rcases lt_or_ge j (GenM.m p) with m' | m'
      · rw [h,D.ptHigh lj m'] at il; exact D.hiL _ (by omega) il
      rw [h,D.ptMark m' q] at il; exact D.mkL _ (by omega) il
    rcases lt_or_ge j (GenM.m p) with m' | m'
    · exact (D.highUp li ij m').ne h
    rw [D.ptHigh li m,D.ptMark m' q] at h
    exact D.himk _ (by omega) _ (by omega) h
  exact le_antisymm (le_of_not_gt fun h => one _ _ hj hi h e.symm)
    (le_of_not_gt fun h => one _ _ hi hj h e)

theorem ontoCore {x : ℝ} (h : x ∈ D.L ∨ ∃ j < p.h, D.hi j = x) :
    ∃ i < GenM.m p, D.active i ∧ D.pt i = x := by
  have := D.sizes
  rcases h with h | ⟨i,hi,e⟩
  · have m : D.index x ∈ D.names := mem_image_of_mem _ h
    have b := D.below m
    exact ⟨D.index x,by omega,.inl m,by rw [pt,ite_eq_left b]; exact D.identify h⟩
  refine ⟨20+i,by omega,.inr ⟨by omega,by omega⟩,?_⟩
  rw [D.ptHigh (by omega) (by omega),← e]
  congr 1; omega

theorem onto {x : ℝ} (hx : x ∈ D.V) : ∃ i, D.active i ∧ D.pt i = x := by
  have := D.sizes
  rcases D.cover x hx with h | h | ⟨i,hi,e⟩ | ⟨i,hi,e⟩
  · obtain ⟨i,_,h⟩ := D.ontoCore (.inl h); exact ⟨i,h⟩
  · obtain ⟨i,_,h⟩ := D.ontoCore (.inr h); exact ⟨i,h⟩
  · refine ⟨GenM.m p+i,.inr ⟨by omega,by omega⟩,?_⟩
    rw [D.ptMark (by omega) (by omega),← e]
    congr 1; omega
  refine ⟨GenM.pre p+i,.inr ⟨by omega,by omega⟩,?_⟩
  rw [D.ptTail (by omega),← e]
  congr 1; omega

theorem prev (g : D.live i j) (l : j < GenM.pre p) : i < GenM.pre p := by
  by_contra! h
  exact ((D.tailGt h (D.activeLt g.1)).trans g.2.2).not_ge (D.prefixLe g.2.1 l)

theorem lne (g : D.live i j) : i ≠ j := by rintro rfl; exact lt_irrefl _ g.2.2
theorem trans (a : D.live i j) (b : D.live j k) : D.live i k := ⟨a.1,b.2.1,a.2.2.trans b.2.2⟩

/-! ### Colores y giros -/

/-- Color geométrico de un color de la fórmula. -/
def g (b : Bool) : Bool := b == D.c
@[simp] theorem g_true : D.g true = D.c := by unfold g; cases D.c <;> rfl
@[simp] theorem g_false : D.g false = !D.c := by unfold g; cases D.c <;> rfl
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

def T (i j k : ℕ) : Prop := D.tri (D.pt i) (D.pt j) (D.pt k)
def sign (b : Bool) (i j k : ℕ) : Prop := if b then D.T i j k else ¬ D.T i j k

theorem sgnOf (b : Bool) (hi : D.active i) (hj : D.active j) (hk : D.active k)
    (ij : D.pt i < D.pt j) (jk : D.pt j < D.pt k) :
    D.sign b i j k ↔ D.F.turn (D.g b) (D.pt i) (D.pt j) (D.pt k) := by
  unfold sign T
  rw [D.tri_eq ij jk]
  cases b
  · rw [D.g_false]
    refine ⟨fun h => ?_,fun h h' => h'.flip h⟩
    exact (turn_cases D.gp D.c (D.inQ hi) (D.inQ hj) (D.inQ hk) ij jk).resolve_left h
  · rw [D.g_true]; rfl

theorem sgn (b : Bool) (h : D.live i j) (u : D.live j k) :
    D.sign b i j k ↔ D.F.turn (D.g b) (D.pt i) (D.pt j) (D.pt k) :=
  D.sgnOf b h.1 h.2.1 u.2.1 h.2.2 u.2.2

theorem sign_not : D.sign (!b) i j k ↔ ¬ D.sign b i j k := by
  cases b <;> simp [sign]

theorem join' (b : Bool) (u : D.live i j) (v : D.live j k) (w : D.live k l)
    (s : D.sign b i j k) (t : D.sign b j k l) : D.sign b i j l ∧ D.sign b i k l := by
  have h := join (D.inQ u.1) (D.inQ v.1) (D.inQ w.1) (D.inQ w.2.1) u.2.2 v.2.2 w.2.2
    ((D.sgn b u v).mp s) ((D.sgn b v w).mp t)
  exact ⟨(D.sgn b u (D.trans v w)).mpr h.1,(D.sgn b (D.trans u v) w).mpr h.2⟩

theorem skip' (b : Bool) (u : D.live i j) (v : D.live j k) (w : D.live k l)
    (s : D.sign b i j l) (t : D.sign b j k l) : D.sign b i k l :=
  (D.sgn b (D.trans u v) w).mpr (skip_left (D.inQ u.1) (D.inQ v.1) (D.inQ w.1) (D.inQ w.2.1)
    u.2.2 v.2.2 w.2.2 ((D.sgn b u (D.trans v w)).mp s) ((D.sgn b v w).mp t))

/-! ### Rangos -/

def I (b : Bool) (i j r : ℕ) : Prop := D.live i j ∧ D.F.inc D.V (D.g b) r (D.pt i) (D.pt j)

theorem topI (h : D.I b i j 4) : False :=
  D.noFour _ (D.mem h.1.1) (D.mem h.1.2.1) h.1.2.2 h.2

theorem endOf (h : D.I b i j r) : D.F.Ends (D.g b) D.V (r+2) (D.pt j) :=
  (h.2.witness D.VQ (D.mem h.1.1) (D.mem h.1.2.1) h.1.2.2).1

def label (i j x y : ℕ) : Prop :=
  D.I true i j x ∧ D.I false i j y ∧ ¬ D.I true i j (x+1) ∧ ¬ D.I false i j (y+1)

theorem downI (h : D.I b i j (r+1)) : D.I b i j r := ⟨h.1,h.2.shrink⟩

theorem hasLabel (g : D.live i j) : ∃ x < 4, ∃ y < 4, D.label i j x y := by
  obtain ⟨x,hx,u,v⟩ := Threshold.last (p := D.I true i j) D.topI ⟨g,inc.zero⟩ (fun _ => D.downI)
  obtain ⟨y,hy,s,t⟩ := Threshold.last (p := D.I false i j) D.topI ⟨g,inc.zero⟩ (fun _ => D.downI)
  exact ⟨x,hx,y,hy,u,s,v,t⟩

theorem rank_iff (b : Bool) (h : D.label i j x y) (r : ℕ) :
    D.I b i j r ↔ r ≤ (if b then x else y) := by
  obtain ⟨_,spec⟩ := Threshold.exact_stop (p := D.I b i j) D.topI (fun _ => D.downI)
  rw [spec]
  cases b
  · have a := (spec _).mp h.2.1
    have b := mt (spec _).mpr h.2.2.2
    simp only [Bool.false_eq_true,ite_false]
    omega
  have a := (spec _).mp h.1
  have b := mt (spec _).mpr h.2.2.1
  simp only [ite_true]
  omega

/-- En M las marcas forman una tapa: el par que sale de la marca k llega con rango de tapa k. -/
theorem markChain (hM : p.task = .M) : ∀ k l, k < l → l < GenM.nMark p →
    D.F.inc D.V (!D.c) k (D.mr k) (D.mr l) := by
  intro k
  induction k with
  | zero => intro l _ _; exact inc.zero
  | succ k ih =>
    intro l kl hl
    exact (ih (k+1) (by omega) (by omega)).next (D.mkV k (by omega))
      (D.mkLt k (k+1) (by omega) (by omega)) (D.mkCap hM k (k+1) l (by omega) kl hl)

theorem markRank (hM : p.task = .M) (g : D.live i j) (a : GenM.m p ≤ i) (b : i < GenM.pre p)
    (c' : GenM.m p ≤ j) (d : j < GenM.pre p) : D.I false i j (i - GenM.m p) := by
  have := D.sizes
  have ij : i < j := by
    by_contra! h
    rcases h.eq_or_lt with e | lt
    · exact D.lne g e.symm
    exact lt_asymm g.2.2 (D.markUp g.1 c' d lt)
  refine ⟨g,?_⟩
  rw [D.g_false,D.ptMark a b,D.ptMark c' d]
  exact D.markChain hM _ _ (by omega) (by omega)

/-- Todo par que sale de un alto prolonga una cadena del otro color. -/
theorem highOut (a : 20 ≤ i) (b : i < GenM.m p) (g : D.live i j) : D.I false i j 1 := by
  have := D.sizes
  refine ⟨g,?_⟩
  rw [D.g_false]
  refine PassD.edge_out D.gp D.bal ?_ (D.mem g.2.1) g.2.2
  rw [D.ptHigh a b]; exact D.hiEnd _ (by omega)

theorem markOut (a : GenM.m p ≤ i) (b : i < GenM.pre p) (g : D.live i j) : D.I true i j 1 := by
  have := D.sizes
  refine ⟨g,?_⟩
  rw [D.g_true]
  have h := PassD.edge_out D.gp D.bal (c := !D.c) (a := D.pt i)
    (by rw [D.ptMark a b]; exact D.mkEnd _ (by omega)) (D.mem g.2.1) g.2.2
  rwa [Bool.not_not] at h

theorem hitOf {s : ℕ} (g : D.live i j) (u : D.I true i j r) (v : D.I false i j s) :
    D.hit (D.pt j) r s := by
  have u := u.2; have v := v.2
  rw [D.g_true] at u; rw [D.g_false] at v
  exact ⟨D.pt i,D.mem g.1,g.2.2,u,v⟩

/-- La casilla (r,s) de un bajo, con su forma. -/
theorem cell (a : D.active j) (l : j < 20) {s : ℕ} (hr : r < 3) :
    D.hit (D.pt j) r s ↔ s < lowColumn j r := by
  have h := D.ptLow a l
  rw [(D.col_spec h.1 r).2,(D.fits h.1).2 r hr,h.2]

theorem hitSome (a : D.active j) {s : ℕ} (h : D.hit (D.pt j) r s) :
    ∃ i, D.live i j ∧ D.I true i j r ∧ D.I false i j s := by
  obtain ⟨x,hx,lt,u,v⟩ := h
  obtain ⟨i,ai,rfl⟩ := D.onto hx
  have g : D.live i j := ⟨ai,a,lt⟩
  exact ⟨i,g,⟨g,by rwa [D.g_true]⟩,⟨g,by rwa [D.g_false]⟩⟩

structure Valid (p : GenM.Par) (i j x y : ℕ) : Prop where
  x4 : x < 4
  y4 : y < 4
  low : j < 20 → x < 3 ∧ y < lowColumn j x
  high : 20 ≤ j → j < GenM.m p → y < 3
  mark : GenM.m p ≤ j → j < GenM.pre p → x < 3
  src : i < 20 → (x < 3 → lowColumn i x ≤ y) ∧ (0 < x → x ≤ 3 ∧ 0 < lowColumn i (x-1)) ∧
    y ≤ lowColumn i 0
  srcHigh : 20 ≤ i → i < GenM.m p → 0 < y
  srcMark : GenM.m p ≤ i → i < GenM.pre p → 0 < x

theorem valid (h : D.label i j x y) : Valid p i j x y := by
  have := D.sizes
  have g := h.1.1
  have noX : ∀ r, ¬ D.I true i j r → x < r := fun r no => by
    by_contra! e; exact no ((D.rank_iff true h r).mpr e)
  have noY : ∀ r, ¬ D.I false i j r → y < r := fun r no => by
    by_contra! e; exact no ((D.rank_iff false h r).mpr e)
  have m3 : ∀ {b}, D.I b i j 3 → D.F.Ends (D.g b) D.V 5 (D.pt j) := fun h => D.endOf h
  refine ⟨noX 4 D.topI,noY 4 D.topI,?_,?_,?_,?_,?_,?_⟩
  · intro lj
    have jl := (D.ptLow g.2.1 lj).1
    have xr := noX 3 fun u => D.lowNo _ jl _ (m3 u)
    exact ⟨xr,(D.cell g.2.1 lj xr).mp (D.hitOf g h.1 h.2.1)⟩
  · intro a b
    refine noY 3 fun u => ?_
    have := m3 u
    rw [D.g_false,D.ptHigh a b] at this
    exact D.hiNo _ (by omega) this
  · intro a b
    refine noX 3 fun u => ?_
    have := m3 u
    rw [D.g_true,D.ptMark a b] at this
    exact D.mkNo _ (by omega) this
  · intro li
    have il := (D.ptLow g.1 li).1
    refine ⟨?_,?_,?_⟩
    · intro hx
      by_contra! hlt
      obtain ⟨u,ui,p1,p2⟩ := D.hitSome g.1 ((D.cell g.1 li hx).mpr hlt)
      rcases turn_cases D.gp D.c (D.inQ ui.1) (D.inQ g.1) (D.inQ g.2.1) ui.2.2 g.2.2 with t | t
      · exact h.2.2.1 ⟨g,p1.2.next (D.mem ui.1) ui.2.2 (by rwa [D.g_true])⟩
      exact h.2.2.2 ⟨g,p2.2.next (D.mem ui.1) ui.2.2 (by rwa [D.g_false])⟩
    · intro hx
      cases x with
      | zero => omega
      | succ x =>
        obtain ⟨u,hu,ui,_,up⟩ := h.1.2
        rw [D.g_true] at up
        have hh : D.hit (D.pt i) x 0 := ⟨u,hu,ui,up,inc.zero⟩
        have lt := (D.cell_bounds il hh).1
        exact ⟨by omega,(D.cell g.1 li lt).mp hh⟩
    cases y with
    | zero => omega
    | succ y =>
      obtain ⟨u,hu,ui,_,up⟩ := h.2.1.2
      rw [D.g_false] at up
      exact (D.cell g.1 li (by decide)).mp ⟨u,hu,ui,inc.zero,up⟩
  · intro a b
    exact (D.rank_iff false h 1).mp (D.highOut a b g)
  · intro a b
    exact (D.rank_iff true h 1).mp (D.markOut a b g)

/-! ### Predecesores extremos -/

def pivot (b : Bool) (j r i : ℕ) : Prop :=
  D.I b i j r ∧ ∀ k, D.I b j k (r+1) → D.sign b i j k

theorem attainable (u : D.I b j k (r+1)) : ∃ i, D.I b i j r ∧ D.sign b i j k := by
  obtain ⟨g,x,hx,xj,t,h⟩ := u
  obtain ⟨i,ai,rfl⟩ := D.onto hx
  have ij : D.live i j := ⟨ai,g.1,xj⟩
  exact ⟨i,⟨ij,h⟩,(D.sgn b ij g).mpr t⟩

theorem compare (b : Bool) (u : D.live i j) (v : D.live l j) :
    (∀ k, D.live j k → D.sign b i j k → D.sign b l j k) ∨
    (∀ k, D.live j k → D.sign b l j k → D.sign b i j k) := by
  have one : ∀ {i l}, D.live i j → D.live l j → D.pt i < D.pt l →
      (∀ k, D.live j k → D.sign b i j k → D.sign b l j k) ∨
      (∀ k, D.live j k → D.sign b l j k → D.sign b i j k) := by
    intro i l u v il
    have w : D.live i l := ⟨u.1,v.1,il⟩
    by_cases s : D.sign b i l j
    · exact .inr fun k e t => (D.join' b w v e s t).2
    refine .inl fun k e t => ?_
    by_contra n
    exact D.sign_not.mp (D.join' (!b) w v e (D.sign_not.mpr s) (D.sign_not.mpr n)).2 t
  rcases lt_trichotomy (D.pt i) (D.pt l) with lt | eq | gt
  · exact one u v lt
  · rw [D.inj u.1 v.1 eq]; exact .inl fun _ _ h => h
  exact (one v u gt).symm

theorem choosePivot (h : ∃ i, D.I b i j r) : ∃ i, D.pivot b j r i := by
  classical
  let A := fun i => (range (GenM.N p)).filter fun k => D.live j k ∧ D.sign b i j k
  let C := (range (GenM.N p)).filter fun i => D.I b i j r
  have inC : ∀ {i}, D.I b i j r → i ∈ C := fun h =>
    mem_filter.mpr ⟨mem_range.mpr (D.activeLt h.1.1),h⟩
  obtain ⟨i0,h0⟩ := h
  obtain ⟨i,hi,best⟩ := exists_max_image C (fun i => (A i).card) ⟨i0,inC h0⟩
  have hi := (mem_filter.mp hi).2
  refine ⟨i,hi,fun k u => ?_⟩
  obtain ⟨l,v,t⟩ := D.attainable u
  have kl : k ∈ A l := mem_filter.mpr ⟨mem_range.mpr (D.activeLt u.1.2.1),u.1,t⟩
  rcases D.compare b hi.1 v.1 with s | s
  · have sub : A i ⊆ A l := fun k m => by
      obtain ⟨m1,m2,m3⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨m1,m2,s k m2 m3⟩
    rw [← eq_of_subset_of_card_le sub (best l (inC v))] at kl
    exact (mem_filter.mp kl).2.2
  exact s k u.1 t

/-! ### Conteo de los bajos ocupados -/

def prefixSize (i : ℕ) : ℕ := (D.names.filter (· < i)).card
def count (i k : ℕ) : Prop := k ≤ D.prefixSize i

theorem addRow (i : ℕ) :
    (i ∈ D.names → D.prefixSize (i+1) = D.prefixSize i + 1) ∧
    (i ∉ D.names → D.prefixSize (i+1) = D.prefixSize i) := by
  constructor
  · intro h
    have eq : D.names.filter (· < i+1) = insert i (D.names.filter (· < i)) := by
      ext j
      simp only [mem_insert,mem_filter]
      constructor
      · rintro ⟨hj,lt⟩
        exact (Nat.lt_succ_iff.mp lt).eq_or_lt.imp id (fun e => ⟨hj,e⟩)
      rintro (rfl | ⟨hj,lt⟩)
      · exact ⟨h,by omega⟩
      exact ⟨hj,by omega⟩
    rw [prefixSize,eq,card_insert_of_notMem (by simp)]
    rfl
  intro h
  have eq : D.names.filter (· < i+1) = D.names.filter (· < i) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hj,lt⟩
      exact ⟨hj,(Nat.lt_succ_iff.mp lt).lt_of_ne (fun he => h (he ▸ hj))⟩
    exact fun hh => ⟨hh.1,hh.2.trans (Nat.lt_succ_self _)⟩
  rw [prefixSize,eq]
  rfl

theorem prefixLeIdx (i : ℕ) : D.prefixSize i ≤ i := by
  have sub : D.names.filter (· < i) ⊆ range i := fun j hj => mem_range.mpr (mem_filter.mp hj).2
  exact (card_le_card sub).trans_eq (card_range i)

theorem finalCount : D.prefixSize 20 = p.size - p.h := by
  unfold prefixSize
  rw [filter_true_of_mem (fun _ hi => D.below hi),D.names_card]

end ES7.SelM
