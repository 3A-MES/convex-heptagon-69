import GenF
import ES7.SymGood
import ES7.PassD
import ES7.LowCatalogue

/-! # Selecciones para las fórmulas de `../../genF/GenF.lean` (camino a 69)

`SelF p` recoge un núcleo de 23 puntos (bajos `L` y `p.h` altos `hi`), las marcas P `mr`, las marcas
genéricas `vk`, los puntos posteriores `ps`, la cola de copa `Ty` del último punto `a` del núcleo
(sus puntos que no son posteriores ni de la otra cola son los `ne` puntos `ex`; sin `mezcla`, son
toda la cola) y la cola de tapa `t2` del último posterior. Todo se mide dentro de la selección `V`.
El color que la fórmula llama copa es `c`: los altos terminan una cinco-cadena de color `c`, los
bajos ninguna, y las marcas y los posteriores, una del otro color.

Este módulo nombra los bajos por su forma y demuestra que los tres primeros nombres están ocupados.
Sigue a `../../leanK/ES7/SelM.lean` (familias S, C y M del camino a 70) y a `ES7/LowCatalogue.lean`
y `ES7/LowActivation.lean` de Ali Uyar (MIT). -/
noncomputable section
namespace ES7
open Finset Frame

structure SelF (p : GenF.Par) where
  S : Finset Point
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  F : Frame S
  c : Bool
  V : Finset ℝ
  bal : F.Balanced V
  L : Finset ℝ
  hi : ℕ → ℝ
  mr : ℕ → ℝ
  vk : ℕ → ℝ
  ps : ℕ → ℝ
  ex : ℕ → ℝ
  ne : ℕ
  t2 : ℕ → ℝ
  Ty : Finset ℝ
  a : ℝ
  small : GenF.N p ≤ GenF.B
  neLe : ne ≤ p.cola
  neMz : p.mezcla = false → ne = p.cola
  LV : L ⊆ V
  hiV : ∀ i < p.h, hi i ∈ V
  mkV : ∀ i < p.q, mr i ∈ V
  vkV : ∀ i < p.vm, vk i ∈ V
  psV : ∀ i < p.post, ps i ∈ V
  exV : ∀ i < ne, ex i ∈ V
  t2V : ∀ i < p.cola2, t2 i ∈ V
  cover : ∀ x ∈ V, x ∈ L ∨ (∃ i < p.h, hi i = x) ∨ (∃ i < p.q, mr i = x) ∨ (∃ i < p.vm, vk i = x) ∨
    (∃ i < p.post, ps i = x) ∨ (∃ i < ne, ex i = x) ∨ ∃ i < p.cola2, t2 i = x
  hiL : ∀ i < p.h, hi i ∉ L
  mkL : ∀ i < p.q, mr i ∉ L
  vkL : ∀ i < p.vm, vk i ∉ L
  himk : ∀ i < p.h, ∀ j < p.q, hi i ≠ mr j
  hivk : ∀ i < p.h, ∀ j < p.vm, hi i ≠ vk j
  mkvk : ∀ i < p.q, ∀ j < p.vm, mr i ≠ vk j
  psex : ∀ i < p.post, ∀ j < ne, ps i ≠ ex j
  ext2 : ∀ i < ne, ∀ j < p.cola2, ex i ≠ t2 j
  hiLt : ∀ i j, i < j → j < p.h → hi i < hi j
  mkLt : ∀ i j, i < j → j < p.q → mr i < mr j
  vkLt : ∀ i j, i < j → j < p.vm → vk i < vk j
  psLt : ∀ i j, i < j → j < p.post → ps i < ps j
  exLt : ∀ i j, i < j → j < ne → ex i < ex j
  t2Lt : ∀ i j, i < j → j < p.cola2 → t2 i < t2 j
  pst2 : ∀ i < p.post, ∀ j < p.cola2, ps i < t2 j
  Lcard : L.card = p.size - p.h
  hsize : p.h ≤ p.size
  big : 4 ≤ p.size
  aCore : a ∈ L ∨ ∃ i < p.h, hi i = a
  aL : ∀ x ∈ L, x ≤ a
  aH : ∀ i < p.h, hi i ≤ a
  aM : ∀ i < p.q, mr i < a
  aK : ∀ i < p.vm, vk i < a
  aP : ∀ i < p.post, a < ps i
  aE : ∀ i < ne, a < ex i
  aT2 : ∀ i < p.cola2, a < t2 i
  lowNo : ∀ x ∈ L, ∀ d, ¬ F.Ends d V 5 x
  hiNo : ∀ i < p.h, ¬ F.Ends (!c) V 5 (hi i)
  mkNo : ∀ i < p.q, ¬ F.Ends c V 5 (mr i)
  psNo : ∀ i < p.post, ¬ F.Ends c V 5 (ps i)
  hiWit : ∀ i < p.h, ∃ x ∈ V, x < hi i ∧ F.inc V c 3 x (hi i)
  mkWit : ∀ i < p.q, ∃ x, (x ∈ L ∨ ∃ j < p.h, hi j = x) ∧ x < mr i ∧ F.inc V (!c) 3 x (mr i)
  vkWit : ∀ i < p.vm, ∃ x, (x ∈ L ∨ ∃ j < p.h, hi j = x) ∧ x < vk i ∧ F.inc V (!c) 3 x (vk i)
  /-- Cada posterior termina una tapa desde el núcleo, también sin cualquier punto `u`. -/
  psWit : ∀ i < p.post, ∀ u : ℝ, ∃ x, (x ∈ L ∨ ∃ j < p.h, hi j = x) ∧ x ≠ u ∧ x < ps i ∧
    F.inc V (!c) 3 x (ps i)
  TyV : Ty ⊆ V
  TyNe : Ty.Nonempty
  nadaMz : p.nada = true → p.mezcla = false
  TyCard : p.nada = false → Ty.card = 4
  /-- Bloques: la cola no tiene ninguna cinco-cadena. -/
  tailNo : p.nada = true → ∀ d, ¬ F.Has d Ty 5
  TyA : ∀ x ∈ Ty, a < x
  tailA : p.nada = false → ∀ x ∈ Ty, ∀ y ∈ Ty, x < y → F.turn c a x y
  tailT : p.nada = false → ∀ x ∈ Ty, ∀ y ∈ Ty, ∀ z ∈ Ty, x < y → y < z → F.turn c x y z
  TyEx : ∀ i < ne, ex i ∈ Ty
  TyIn : ∀ x ∈ Ty, (p.mezcla = true ∧ ∃ i < p.post, ps i = x) ∨ (∃ i < ne, ex i = x) ∨
    (p.mezcla = true ∧ ∃ i < p.cola2, t2 i = x)
  t2Post : 0 < p.cola2 → 0 < p.post
  t2Cap : ∀ i j, i < j → j < p.cola2 → F.turn (!c) (ps (p.post - 1)) (t2 i) (t2 j)
  t2T : ∀ i j k, i < j → j < k → k < p.cola2 → F.turn (!c) (t2 i) (t2 j) (t2 k)
  hi4 : ∀ i j k l, i < j → j < k → k < l → l < p.h →
    ¬ (F.turn (!c) (hi i) (hi j) (hi k) ∧ F.turn (!c) (hi j) (hi k) (hi l))
  /-- Ni cuatro marcas P o posteriores en copa. -/
  mp4 : ∀ x y z w, ((∃ i < p.q, mr i = x) ∨ ∃ i < p.post, ps i = x) →
    ((∃ i < p.q, mr i = y) ∨ ∃ i < p.post, ps i = y) → ((∃ i < p.q, mr i = z) ∨ ∃ i < p.post, ps i = z) →
    ((∃ i < p.q, mr i = w) ∨ ∃ i < p.post, ps i = w) → x < y → y < z → z < w →
    ¬ (F.turn c x y z ∧ F.turn c y z w)
  first : p.primero = true → 0 < p.q ∧ (∀ i < p.h, mr 0 < hi i) ∧ ∀ i < p.vm, mr 0 < vk i
  /-- Las primeras `p.antes` marcas van antes que todos los altos. -/
  early : ∀ i < p.antes, i < p.q → ∀ j < p.h, mr i < hi j

namespace SelF
variable {p : GenF.Par} (D : SelF p)

theorem VQ : D.V ⊆ D.F.Q := D.bal.1
theorem lowQ : D.L ⊆ D.F.Q := Subset.trans D.LV D.VQ

theorem aV : D.a ∈ D.V := D.aCore.elim (fun h => D.LV h) fun ⟨i,hi,e⟩ => e ▸ D.hiV i hi

theorem hiEnd (i : ℕ) (hi : i < p.h) : D.F.Ends D.c D.V 5 (D.hi i) := by
  obtain ⟨x,xv,lt,h⟩ := D.hiWit i hi
  exact (h.witness D.VQ xv (D.hiV i hi) lt).1

theorem mkWitV {x : ℝ} (h : x ∈ D.L ∨ ∃ j < p.h, D.hi j = x) : x ∈ D.V :=
  h.elim (fun h => D.LV h) fun ⟨i,hi,e⟩ => e ▸ D.hiV i hi

theorem mkEnd (i : ℕ) (hi : i < p.q) : D.F.Ends (!D.c) D.V 5 (D.mr i) := by
  obtain ⟨x,xc,lt,h⟩ := D.mkWit i hi
  exact (h.witness D.VQ (D.mkWitV xc) (D.mkV i hi) lt).1

theorem vkEnd (i : ℕ) (hi : i < p.vm) : D.F.Ends (!D.c) D.V 5 (D.vk i) := by
  obtain ⟨x,xc,lt,h⟩ := D.vkWit i hi
  exact (h.witness D.VQ (D.mkWitV xc) (D.vkV i hi) lt).1

theorem psEnd (i : ℕ) (hi : i < p.post) : D.F.Ends (!D.c) D.V 5 (D.ps i) := by
  obtain ⟨x,xc,_,lt,h⟩ := D.psWit i hi 0
  exact (h.witness D.VQ (D.mkWitV xc) (D.psV i hi) lt).1

theorem noFour (b : Bool) {x y : ℝ} (hx : x ∈ D.V) (hy : y ∈ D.V) (xy : x < y) :
    ¬ D.F.inc D.V b 4 x y := fun h => D.bal.2 _ (h.witness D.VQ hx hy xy).1.has

/-! ### Forma de un punto -/

def hit (y : ℝ) (r s : ℕ) : Prop :=
  ∃ x ∈ D.V, x < y ∧ D.F.inc D.V D.c r x y ∧ D.F.inc D.V (!D.c) s x y

theorem noThree (b : Bool) {x y : ℝ} (hx : x ∈ D.V) (hy : y ∈ D.L) (xy : x < y) :
    ¬ D.F.inc D.V b 3 x y := fun h => D.lowNo y hy b (h.witness D.VQ hx (D.LV hy) xy).1

def col (y : ℝ) (r : ℕ) := Threshold.stop (D.hit y r)

theorem col_spec {y : ℝ} (hy : y ∈ D.L) (r : ℕ) :
    D.col y r ≤ 3 ∧ ∀ s, D.hit y r s ↔ s < D.col y r := by
  apply Threshold.exact_stop
  · rintro ⟨x,hx,xy,_,h⟩
    exact D.noThree _ hx hy xy h
  rintro i ⟨x,hx,xy,h,k⟩
  exact ⟨x,hx,xy,h,k.shrink⟩

theorem col_dec {y : ℝ} (hy : y ∈ D.L) (r : ℕ) : D.col y (r+1) ≤ D.col y r := by
  by_contra! h
  obtain ⟨x,hx,xy,hi,hj⟩ := (D.col_spec hy (r+1)).2 _ |>.mpr h
  exact (lt_irrefl _) (((D.col_spec hy r).2 _).mp ⟨x,hx,xy,hi.shrink,hj⟩)

theorem cell_bounds {y : ℝ} (hy : y ∈ D.L) {r s : ℕ} (h : D.hit y r s) : r < 3 ∧ s < 3 := by
  refine ⟨?_,lt_of_lt_of_le (((D.col_spec hy r).2 _).mp h) (D.col_spec hy r).1⟩
  obtain ⟨x,hx,xy,u,_⟩ := h
  obtain ⟨le,hiff⟩ := Threshold.exact_stop (p := fun n => D.F.inc D.V D.c n x y)
    (D.noThree _ hx hy xy) (fun _ => inc.shrink)
  exact ((hiff _).mp u).trans_le le

theorem different_label {x y : ℝ} (hx : x ∈ D.V) (hy : y ∈ D.V) (xy : x < y) :
    ∃ r s, D.hit y r s ∧ ¬ D.hit x r s := by
  obtain ⟨r,_,r1,r2⟩ := Threshold.last (p := fun n => D.F.inc D.V D.c n x y)
    (D.noFour _ hx hy xy) inc.zero (fun _ => inc.shrink)
  obtain ⟨s,_,s1,s2⟩ := Threshold.last (p := fun n => D.F.inc D.V (!D.c) n x y)
    (D.noFour _ hx hy xy) inc.zero (fun _ => inc.shrink)
  refine ⟨r,s,⟨x,hx,xy,r1,s1⟩,?_⟩
  rintro ⟨z,hz,zx,u,v⟩
  rcases turn_cases D.gp D.c (D.VQ hz) (D.VQ hx) (D.VQ hy) zx xy with t | t
  · exact r2 (u.next hz zx t)
  exact s2 (v.next hz zx t)

def Fits (y : ℝ) (i : ℕ) : Prop := i < 20 ∧ ∀ r, r < 3 → D.col y r = lowColumn i r

theorem naming {y : ℝ} (hy : y ∈ D.L) : ∃ i, D.Fits y i := by
  let f (r : ℕ) : Fin 4 := ⟨D.col y r, Nat.lt_succ_of_le (D.col_spec hy r).1⟩
  obtain ⟨i,h0,h1,h2⟩ := lowCatalogue_complete (f 0) (f 1) (f 2) (D.col_dec hy 1) (D.col_dec hy 0)
  refine ⟨i,i.isLt,?_⟩
  intro r hr
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  exact h2.symm

def index (y : ℝ) : ℕ := if h : y ∈ D.L then (D.naming h).choose else 0

theorem fits {y : ℝ} (hy : y ∈ D.L) : D.Fits y (D.index y) := by
  rw [index,dite_eq_left hy]
  exact (D.naming hy).choose_spec

theorem index_eq {y : ℝ} {i : ℕ} (hy : y ∈ D.L) (hi : D.Fits y i) : D.index y = i := by
  have hf := D.fits hy
  have eq : ∀ r, r < 3 → lowColumn (D.index y) r = lowColumn i r :=
    fun r hr => (hf.2 r hr).symm.trans (hi.2 r hr)
  exact congrArg Fin.val (lowCatalogue_unique ⟨_,hf.1⟩ ⟨_,hi.1⟩
    (eq 0 (by decide)) (eq 1 (by decide)) (eq 2 (by decide)))

theorem index_ne {x y : ℝ} (hx : x ∈ D.L) (hy : y ∈ D.L) (xy : x < y) :
    D.index x ≠ D.index y := by
  obtain ⟨r,s,h,hn⟩ := D.different_label (D.LV hx) (D.LV hy) xy
  have hr := (D.cell_bounds hy h).1
  intro e
  apply hn
  rw [(D.col_spec hx r).2,(D.fits hx).2 r hr,e,← (D.fits hy).2 r hr,← (D.col_spec hy r).2]
  exact h

theorem index_inj : Set.InjOn D.index (↑D.L : Set ℝ) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (D.index_ne hx hy h he).elim
  · exact h
  exact (D.index_ne hy hx h he.symm).elim

def names : Finset ℕ := D.L.image D.index

theorem names_card : D.names.card = p.size - p.h :=
  (card_image_of_injOn D.index_inj).trans D.Lcard

theorem below {i : ℕ} (hi : i ∈ D.names) : i < 20 := by
  obtain ⟨_,hx,rfl⟩ := mem_image.mp hi
  exact (D.fits hx).1

include D in
theorem names_le : p.size - p.h ≤ 20 := by
  rw [← D.names_card]
  exact (card_le_card fun i hi => mem_range.mpr (D.below hi)).trans_eq (card_range 20)

def owner (i : ℕ) : ℝ := if h : i ∈ D.names then (mem_image.mp h).choose else D.a

theorem owns {i : ℕ} (hi : i ∈ D.names) : D.owner i ∈ D.L ∧ D.index (D.owner i) = i := by
  rw [owner,dite_eq_left hi]
  exact (mem_image.mp hi).choose_spec

theorem identify {x : ℝ} (hx : x ∈ D.L) : D.owner (D.index x) = x := by
  have h := D.owns (show D.index x ∈ D.names from mem_image_of_mem _ hx)
  exact D.index_inj h.1 hx h.2

theorem matchesCell {i : ℕ} (hi : i ∈ D.names) {r : ℕ} (hr : r < 3) (s : ℕ) :
    D.hit (D.owner i) r s ↔ s < lowColumn i r := by
  have h := D.owns hi
  rw [(D.col_spec h.1 r).2,(D.fits h.1).2 r hr,h.2]

theorem inclusion {i j : ℕ} (hi : i ∈ D.names) (hj : j ∈ D.names) (ne : i ≠ j)
    (sub : ∀ r, r < 3 → lowColumn i r ≤ lowColumn j r) : D.owner i < D.owner j := by
  rcases lt_trichotomy (D.owner i) (D.owner j) with lt | eq | gt
  · exact lt
  · exact (ne ((D.owns hi).2.symm.trans ((congrArg D.index eq).trans (D.owns hj).2))).elim
  obtain ⟨r,s,h,hn⟩ := D.different_label (D.LV (D.owns hj).1) (D.LV (D.owns hi).1) gt
  have hr := (D.cell_bounds (D.owns hi).1 h).1
  exact (hn ((D.matchesCell hj hr s).mpr (((D.matchesCell hi hr s).mp h).trans_le (sub r hr)))).elim

/-! ### Los tres primeros puntos -/

/-- Un punto que no es bajo tiene al menos cuatro puntos antes. -/
theorem four_before {y : ℝ} (hy : y ∈ D.V) (no : y ∉ D.L) : 4 ≤ (D.V.filter (· < y)).card := by
  have ends : ∀ d, D.F.Ends d D.V 5 y → 4 ≤ (D.V.filter (· < y)).card := by
    rintro d ⟨U,us,ul,_,yu,mx⟩
    have : (U.erase y).card = 4 := by rw [card_erase_of_mem yu,ul]
    rw [← this]
    refine card_le_card fun i hi => ?_
    obtain ⟨ne,iu⟩ := mem_erase.mp hi
    exact mem_filter.mpr ⟨us iu,(mx i iu).lt_of_ne ne⟩
  have late : D.a < y → 4 ≤ (D.V.filter (· < y)).card := by
    intro ay
    have sub : D.L ∪ (range p.h).image D.hi ⊆ D.V.filter (· < y) := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_filter.mpr ⟨D.LV h,(D.aL x h).trans_lt ay⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨D.hiV j (mem_range.mp hj),(D.aH j (mem_range.mp hj)).trans_lt ay⟩
    refine le_trans ?_ (card_le_card sub)
    have inj : Set.InjOn D.hi (↑(range p.h) : Set ℕ) := by
      intro i hi j hj e
      have hi := mem_range.mp hi; have hj := mem_range.mp hj
      rcases lt_trichotomy i j with lt | eq | lt
      · exact ((D.hiLt i j lt hj).ne e).elim
      · exact eq
      · exact ((D.hiLt j i lt hi).ne e.symm).elim
    rw [card_union_of_disjoint (disjoint_right.mpr fun x hx => by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact D.hiL j (mem_range.mp hj)),card_image_of_injOn inj,card_range,D.Lcard]
    have := D.hsize; have := D.big
    omega
  rcases D.cover y hy with h | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact (no h).elim
  · exact ends _ (D.hiEnd i hi)
  · exact ends _ (D.mkEnd i hi)
  · exact ends _ (D.vkEnd i hi)
  · exact ends _ (D.psEnd i hi)
  · exact late (D.aE i hi)
  exact late (D.aT2 i hi)

theorem triple_min :
    ∃ a ∈ D.V, ∃ b ∈ D.V, ∃ d ∈ D.V, a < b ∧ b < d ∧ (∀ i ∈ D.V, a ≤ i) ∧
      (∀ i ∈ D.V, i < b → i = a) ∧ (∀ i ∈ D.V, i < d → i = a ∨ i = b) := by
  obtain ⟨y,hy⟩ := D.TyNe
  have sz : 4 ≤ (D.V.filter (· < y)).card := D.four_before (D.TyV hy) fun h =>
    (D.aL _ h).not_gt (D.TyA y hy)
  have vz : 4 ≤ D.V.card := sz.trans (card_le_card (filter_subset _ _))
  obtain ⟨a,ha,ma⟩ := exists_min_image D.V id ⟨D.a,D.aV⟩
  obtain ⟨b,hb,ab,mb⟩ := second ha (by omega) ma
  have sz' : ((D.V.erase a).erase b).card ≥ 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.ne',hb⟩),card_erase_of_mem ha]; omega
  obtain ⟨d,hd,md⟩ := exists_min_image ((D.V.erase a).erase b) id (card_pos.mp (by omega))
  obtain ⟨db,hd'⟩ := mem_erase.mp hd
  obtain ⟨da,hw⟩ := mem_erase.mp hd'
  refine ⟨a,ha,b,hb,d,hw,ab,(mb d hw da).lt_of_ne db.symm,ma,?_,?_⟩
  · intro i hi ib
    exact Classical.byContradiction fun ne => ib.not_ge (mb i hi ne)
  intro i hi lt
  by_contra! h
  exact lt.not_ge (md i (mem_erase.mpr ⟨h.2,mem_erase.mpr ⟨h.1,hi⟩⟩))

variable {a b d : ℝ}

private theorem first_name (ha : a ∈ D.L) (ma : ∀ i ∈ D.V, a ≤ i) : D.index a = 0 := by
  refine D.index_eq ha ⟨by decide,?_⟩
  intro r hr
  have hz : D.col a r = 0 := by
    by_contra! h
    obtain ⟨i,hi,lt,_⟩ := ((D.col_spec ha r).2 0).mpr (Nat.pos_of_ne_zero h)
    exact lt.not_ge (ma i hi)
  rw [hz]
  exact (show ∀ j : Fin 3, 0 = lowColumn 0 j by decide +kernel) ⟨r,hr⟩

private theorem second_name (ha : a ∈ D.V) (hb : b ∈ D.L) (ab : a < b)
    (ma : ∀ i ∈ D.V, a ≤ i) (mb : ∀ i ∈ D.V, i < b → i = a) : D.index b = 1 := by
  have none : ∀ e n, D.F.inc D.V e n a b → n = 0 := by
    intro e n h
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨i,hi,ia,_⟩ := h
      exact (ia.not_ge (ma i hi)).elim
  have cell : D.hit b 0 0 := ⟨a,ha,ab,inc.zero,inc.zero⟩
  have one := ((D.col_spec hb 0).2 0).mp cell
  refine D.index_eq hb ⟨by decide,?_⟩
  intro r hr
  have bound : ∀ s, s < D.col b r → r = 0 ∧ s = 0 := by
    intro s h
    obtain ⟨i,hi,ib,u,v⟩ := ((D.col_spec hb r).2 s).mpr h
    rw [mb i hi ib] at u v
    exact ⟨none _ _ u,none _ _ v⟩
  have eq : lowColumn 1 r = if r = 0 then 1 else 0 :=
    (show ∀ j : Fin 3, lowColumn 1 j = if j.val = 0 then 1 else 0 by decide +kernel) ⟨r,hr⟩
  rw [eq]
  specialize bound (D.col b r - 1)
  split <;> subst_vars <;> omega

private theorem third_cells (ma : ∀ i ∈ D.V, a ≤ i) (bd : b < d)
    (md : ∀ i ∈ D.V, i < d → i = a ∨ i = b) (e' : Bool) (t : D.F.turn e' a b d)
    (i : ℝ) (hi : i ∈ D.V) (id : i < d) (e : Bool) (r : ℕ)
    (u : D.F.inc D.V e r i d) : r = 0 ∨ (r = 1 ∧ e = e') := by
  cases r with
  | zero => exact .inl rfl
  | succ r =>
    obtain ⟨j,hj,ji,ti,v⟩ := u
    have ia : i ≠ a := (lt_of_le_of_lt (ma j hj) ji).ne'
    have ib := (md i hi id).resolve_left ia
    subst i
    have ja := (md j hj (ji.trans bd)).resolve_right ji.ne
    subst j
    have ec : e = e' := by
      by_contra h
      exact t.flip ((Bool.eq_not.mpr h) ▸ ti)
    cases r with
    | zero => exact .inr ⟨rfl,ec⟩
    | succ r =>
      obtain ⟨k,hk,ka,_⟩ := v
      exact (ka.not_ge (ma k hk)).elim

theorem initial : 0 ∈ D.names ∧ 1 ∈ D.names ∧ (2 ∈ D.names ∨ 3 ∈ D.names) := by
  obtain ⟨a,ha,b,hb,d,hd,ab,bd,ma,mb,md⟩ := D.triple_min
  have small : ∀ i ∈ D.V, i ≤ d → i ∈ D.L := by
    intro i hi le
    by_contra no
    have h := D.four_before hi no
    have sub : D.V.filter (· < i) ⊆ ({a,b} : Finset ℝ) := by
      intro y hy
      obtain ⟨yv,yi⟩ := mem_filter.mp hy
      simp only [mem_insert,mem_singleton]
      exact md y yv (yi.trans_le le)
    have := card_le_card sub
    rw [card_pair ab.ne] at this
    omega
  have al := small a ha (ab.trans bd).le
  have bl := small b hb bd.le
  have dl := small d hd le_rfl
  refine ⟨mem_image.mpr ⟨a,al,D.first_name al ma⟩,mem_image.mpr ⟨b,bl,D.second_name ha bl ab ma mb⟩,?_⟩
  have d0 := D.index_ne al dl (ab.trans bd)
  have d1 := D.index_ne bl dl bd
  rw [D.first_name al ma] at d0
  rw [D.second_name ha bl ab ma mb] at d1
  have calcIdx := D.fits dl
  have htable : ∀ i : Fin 20, i.val ≠ 0 → i.val ≠ 1 → lowColumn i 0 ≤ 2 →
      lowColumn i 1 ≤ 1 → lowColumn i 2 = 0 →
      (lowColumn i 0 ≤ 1 ∨ lowColumn i 1 = 0) → i.val = 2 ∨ i.val = 3 := by decide +kernel
  have choice : ∃ e, D.F.turn e a b d :=
    (turn_cases D.gp true (D.VQ ha) (D.VQ hb) (D.VQ hd) ab bd).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨e,t⟩ := choice
  have bounds : ∀ r s, s < D.col d r →
      (r = 0 ∨ (r = 1 ∧ D.c = e)) ∧ (s = 0 ∨ (s = 1 ∧ (!D.c) = e)) := by
    intro r s hs
    obtain ⟨i,hi,id,u,v⟩ := ((D.col_spec dl r).2 s).mpr hs
    exact ⟨D.third_cells ma bd md e t i hi id _ _ u,D.third_cells ma bd md e t i hi id _ _ v⟩
  have h2 := bounds 2 0
  have h0 := bounds 0 2
  have h1 := bounds 1 1
  have h01 := bounds 0 1
  have h10 := bounds 1 0
  have ne : (!D.c) ≠ D.c := by cases D.c <;> decide
  have idx : D.index d = 2 ∨ D.index d = 3 := by
    apply htable ⟨_,calcIdx.1⟩ d0.symm d1.symm
    · change lowColumn (D.index d) 0 ≤ 2
      rw [← calcIdx.2 0 (by decide)]
      omega
    · change lowColumn (D.index d) 1 ≤ 1
      rw [← calcIdx.2 1 (by decide)]
      by_contra! h
      exact ne (((h1 h).2.resolve_left (by decide)).2.trans ((h1 h).1.resolve_left (by decide)).2.symm)
    · change lowColumn (D.index d) 2 = 0
      rw [← calcIdx.2 2 (by decide)]
      omega
    change lowColumn (D.index d) 0 ≤ 1 ∨ lowColumn (D.index d) 1 = 0
    rw [← calcIdx.2 0 (by decide),← calcIdx.2 1 (by decide)]
    by_contra! h
    exact ne (((h01 h.1).2.resolve_left (by decide)).2.trans
      ((h10 (by omega)).1.resolve_left (by decide)).2.symm)
  exact idx.imp (fun e => mem_image.mpr ⟨d,dl,e⟩) (fun e => mem_image.mpr ⟨d,dl,e⟩)

end SelF
end ES7
