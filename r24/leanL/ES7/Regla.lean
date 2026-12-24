import ES7.Split45

/-! # La regla de alternancia

Cuatro puntos de paso de color `!e` del mismo lado no forman una cadena de color `!e`: lo excluye la familia M23
(`Formulas69.noMarkChain`). Así que de los giros `i j k` y `j k l` alguno es de color `e`. Como tampoco pueden ser
los dos de color `e` (`PassD.no_four`), alternan. La idea es de Codex. -/
noncomputable section
namespace ES7
open Finset Frame
variable {S : Finset Point} {F : Frame S} {K : Finset ℝ}

/-- La regla para los puntos exteriores `W` de un núcleo `T` de color `e` que acaba en `y`. Los cuatro puntos están
en el mismo lado si van todos antes que `y`, o si el primero ya va detrás de algún alto. Esto último permite usar
el lado reflejado sin exigir que el primer alto de la selección sea el primero de todos. -/
def MarkRule (F : Frame S) (K : Finset ℝ) (e : Bool) (T W : Finset ℝ) (y : ℝ) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, ∀ l ∈ W, i < j → j < k → k < l →
    (l < y ∨ ¬ ∀ w ∈ T, F.Ends e K 5 w → i < w) → F.turn e i j k ∨ F.turn e j k l

theorem MarkRule.mono {e : Bool} {T W W' : Finset ℝ} {y : ℝ} (h : MarkRule F K e T W y) (sub : W' ⊆ W) :
    MarkRule F K e T W' y :=
  fun i hi j hj k hk l hl => h i (sub hi) j (sub hj) k (sub hk) l (sub hl)

set_option maxHeartbeats 800000 in
/-- Dos giros consecutivos del mismo color dan una cadena de cuatro. -/
theorem four_of_turns {c : Bool} {M : Finset ℝ} {a b d e : ℝ} (mq : M ⊆ F.Q) (ha : a ∈ M) (hb : b ∈ M)
    (hd : d ∈ M) (he : e ∈ M) (ab : a < b) (bd : b < d) (de : d < e) (t : F.turn c a b d)
    (u : F.turn c b d e) : F.Has c M 4 := by
  have ad := ab.trans bd
  have ae := ad.trans de
  have be := bd.trans de
  obtain ⟨v,w⟩ := join (mq ha) (mq hb) (mq hd) (mq he) ab bd de t u
  refine ⟨{a,b,d,e},insert_subset ha (insert_subset hb (insert_subset hd (singleton_subset_iff.mpr he))),?_,?_⟩
  · simp [card_insert_of_notMem,ab.ne,ad.ne,ae.ne,bd.ne,be.ne,de.ne]
  intro x hx y hy z hz xy yz
  simp only [mem_insert,mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first
    | assumption
    | exact (lt_irrefl _ xy).elim
    | exact (lt_irrefl _ yz).elim
    | exact (ab.not_gt xy).elim
    | exact (ad.not_gt xy).elim
    | exact (ae.not_gt xy).elim
    | exact (bd.not_gt xy).elim
    | exact (be.not_gt xy).elim
    | exact (de.not_gt xy).elim
    | exact (ab.not_gt yz).elim
    | exact (ad.not_gt yz).elim
    | exact (ae.not_gt yz).elim
    | exact (bd.not_gt yz).elim
    | exact (be.not_gt yz).elim
    | exact (de.not_gt yz).elim

/-- Si no hay cadenas de cuatro de color `!e`, uno de cada dos giros consecutivos es de color `e`. -/
theorem turn_of_no4 (gp : GeneralPosition S) {e : Bool} {M : Finset ℝ} (mq : M ⊆ F.Q) (n : ¬ F.Has (!e) M 4)
    {i j k l : ℝ} (hi : i ∈ M) (hj : j ∈ M) (hk : k ∈ M) (hl : l ∈ M) (ij : i < j) (jk : j < k) (kl : k < l) :
    F.turn e i j k ∨ F.turn e j k l := by
  by_contra h
  obtain ⟨a,b⟩ := not_or.mp h
  exact n (four_of_turns mq hi hj hk hl ij jk kl
    ((turn_cases gp e (mq hi) (mq hj) (mq hk) ij jk).resolve_left a)
    ((turn_cases gp e (mq hj) (mq hk) (mq hl) jk kl).resolve_left b))

theorem markRule_of_no4 (gp : GeneralPosition S) {e : Bool} {T M : Finset ℝ} {y : ℝ} (mq : M ⊆ F.Q)
    (n : ¬ F.Has (!e) M 4) : MarkRule F K e T M y :=
  fun _ hi _ hj _ hk _ hl ij jk kl _ => turn_of_no4 gp mq n hi hj hk hl ij jk kl

end ES7
