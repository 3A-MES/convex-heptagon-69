import ES7.Regla

/-! # Un conjunto equilibrado no tiene 45 puntos, a partir de cuatro refutaciones (camino a 69)

El razonamiento por casos de `../../k45/README.md`, con las fórmulas como hipótesis abstractas:
- `MarksCfg`: un núcleo de 23 puntos con `m ≥ 4` marcas de paso del otro color (lema M, M23_h);
- `VMarksCfg`: lo mismo con cuatro marcas cualesquiera y como mucho cuatro altos (marcas V);
- `ABCfg`: 19 puntos que no terminan ninguna cadena seguidos de 10 que no empiezan ninguna;
- `FCfg`: el caso F.

Aquí solo hay combinatoria; las refutaciones vendrán de las fórmulas. -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K : Finset ℝ}

section Cfg
variable (F K)

/-- Núcleo de 23 puntos acabado en `a`, cuyo último punto empieza una cadena de color `c`, con `m`
marcas: puntos de paso del otro color anteriores a `a`, cada uno con una cadena que acaba en él y
cuyos otros cuatro puntos están en el núcleo. Como mucho `p` puntos del núcleo terminan una cadena. -/
def MarksCfg (c : Bool) (p m : ℕ) : Prop :=
  ∃ (C M : Finset ℝ) (a : ℝ), C ⊆ K ∧ M ⊆ K ∧ C.card = 23 ∧ M.card = m ∧
    a ∈ C ∧ (∀ i ∈ C, i ≤ a) ∧ F.Starts c K 5 a ∧
    (∀ i ∈ C, ¬ F.Ends (!c) K 5 i) ∧ (∀ i ∈ C, F.Ends c K 5 i → F.Starts c K 5 i) ∧
    (C.filter (F.Ends c K 5)).card ≤ p ∧
    ∀ i ∈ M, i < a ∧ F.Ends (!c) (insert i C) 5 i ∧ F.Starts (!c) K 5 i

/-- Lo mismo con marcas cualesquiera: no hace falta que empiecen una cadena. -/
def VMarksCfg (c : Bool) (p m : ℕ) : Prop :=
  ∃ (C M : Finset ℝ) (a : ℝ), C ⊆ K ∧ M ⊆ K ∧ C.card = 23 ∧ M.card = m ∧
    a ∈ C ∧ (∀ i ∈ C, i ≤ a) ∧ F.Starts c K 5 a ∧
    (∀ i ∈ C, ¬ F.Ends (!c) K 5 i) ∧ (∀ i ∈ C, F.Ends c K 5 i → F.Starts c K 5 i) ∧
    (C.filter (F.Ends c K 5)).card ≤ p ∧
    ∀ i ∈ M, i < a ∧ F.Ends (!c) (insert i C) 5 i

/-- Diecinueve puntos que no terminan ninguna cadena y, después, diez que no empiezan ninguna. -/
def ABCfg : Prop :=
  ∃ A B : Finset ℝ, A ⊆ K ∧ B ⊆ K ∧ (∀ i ∈ A, ∀ j ∈ B, i < j) ∧
    (∀ i ∈ A, ∀ d, ¬ F.Ends d K 5 i) ∧ (∀ j ∈ B, ∀ d, ¬ F.Starts d K 5 j) ∧
    19 ≤ A.card ∧ 10 ≤ B.card

/-- El caso F: un núcleo `T` de 23 puntos sin cadenas de color `c` acabado en `y`, que empieza una
de color `!c`; `a` marcas de color `c` antes de `y` (la primera, `f`, antes de todo lo que termina
una cadena) y `b` puntos de paso de color `c` después de `y` (el último, `s`). Como mucho
`a + b + 1` puntos del núcleo terminan una cadena, y al menos `k` marcas van antes que todos ellos. Las marcas y
los posteriores cumplen la regla de alternancia (`MarkRule`). -/
def FCfg (c : Bool) (a b k : ℕ) : Prop :=
  ∃ (T Mk Ps : Finset ℝ) (y f s : ℝ), T ⊆ K ∧ Mk ⊆ K ∧ Ps ⊆ K ∧ T.card = 23 ∧ Mk.card = a ∧
    Ps.card = b ∧ y ∈ T ∧ (∀ i ∈ T, i ≤ y) ∧ F.Starts (!c) K 5 y ∧
    (∀ i ∈ T, ¬ F.Ends c K 5 i) ∧ (∀ i ∈ T, F.Ends (!c) K 5 i → F.Starts (!c) K 5 i) ∧
    (T.filter (F.Ends (!c) K 5)).card ≤ a + b + 1 ∧
    (∀ i ∈ Mk, i < y ∧ F.Ends c (insert i T) 5 i ∧ F.Starts c K 5 i) ∧
    f ∈ Mk ∧ (∀ i ∈ Mk, f ≤ i) ∧ (∀ i ∈ T, F.Ends (!c) K 5 i → f < i) ∧
    (∀ i ∈ Ps, y < i ∧ (∀ u ∈ T, F.Ends c (insert i (T.erase u)) 5 i) ∧ F.Starts c K 5 i) ∧
    s ∈ Ps ∧ (∀ i ∈ Ps, i ≤ s) ∧
    k ≤ (Mk.filter fun i => ∀ j ∈ T, F.Ends (!c) K 5 j → i < j).card ∧
    MarkRule F K (!c) T (Mk ∪ Ps) y

end Cfg

/-- Las refutaciones que usa el teorema de los 45 puntos, para cualquier marco (así sirven también
para el conjunto reflejado). Vendrán de las fórmulas; `pass` es la familia D (`pass_bound_xy`).
- `clean`: con un núcleo de 23 puntos y como mucho 11 altos, no hay cuatro marcas en cadena (M23_h);
- `marks`: con m ≥ 4 marcas y como mucho p ≤ 11 altos, si m ≥ 7 (M23_h) o p ≤ m + 1 (tabla del lema M);
- `vmarks`: cuatro marcas cualesquiera y como mucho cuatro altos;
- `blocks`: AB(19, 10);
- `caseF`: el caso F con 1 ≤ a ≤ 6 marcas y b ≥ 1 puntos posteriores, a + b ≤ 10, y al menos b marcas
  anteriores a todos los altos (así que b ≤ a);
- `pass`: no hay once puntos de paso de un color y doce del otro. -/
structure Refs45 : Prop where
  clean : ∀ (S : Finset Point) (F : Frame S) (K : Finset ℝ), Ctx F K → ∀ c : Bool,
    (PP F K (!c)).Nonempty → (TT F K (!c)).card = 23 → (PP F K (!c)).card ≤ 11 →
    ¬ F.Has c ((PP F K c).filter (· < yy F K (!c))) 4
  marks : ∀ (S : Finset Point) (F : Frame S) (K : Finset ℝ), Ctx F K → ∀ c p m, 4 ≤ m → p ≤ 11 →
    (7 ≤ m ∨ p ≤ m + 1) → ¬ MarksCfg F K c p m
  vmarks : ∀ (S : Finset Point) (F : Frame S) (K : Finset ℝ), Ctx F K → ∀ c p, p ≤ 4 →
    ¬ VMarksCfg F K c p 4
  blocks : ∀ (S : Finset Point) (F : Frame S) (K : Finset ℝ), Ctx F K → ¬ ABCfg F K
  caseF : ∀ (S : Finset Point) (F : Frame S) (K : Finset ℝ), Ctx F K → ∀ c a b k, 1 ≤ a → a ≤ 6 →
    1 ≤ b → b ≤ k → a + b ≤ 10 → ¬ FCfg F K c a b k
  pass : ∀ (S : Finset Point) (F : Frame S) (K : Finset ℝ), Ctx F K → ∀ c : Bool,
    (PP F K c).card < 11 ∨ (PP F K (!c)).card < 12

namespace Ctx
variable (X : Ctx F K)
include X

/-- (H5) Marcas: un núcleo de 23 puntos sin finales de color `!c` cuyo último punto empieza una
cadena de color `c`. Todo punto anterior fuera del núcleo termina una de color `!c` con los otros
cuatro en el núcleo. -/
theorem mark_end {C : Finset ℝ} {a v : ℝ} {c : Bool} (ck : C ⊆ K) (cc : C.card = 23)
    (ha : a ∈ C) (mx : ∀ i ∈ C, i ≤ a) (st : F.Starts c K 5 a)
    (no : ∀ i ∈ C, ¬ F.Ends (!c) K 5 i) (hv : v ∈ K) (nv : v ∉ C) (va : v < a) :
    F.Ends (!c) (insert v C) 5 v := by
  have yk : insert v C ⊆ K := insert_subset hv ck
  have has : F.Has (!c) (insert v C) 5 := by
    by_contra h
    have := X.anyK _ yk (!c) h a (mem_insert_of_mem ha)
      (.inl ⟨fun i hi => (mem_insert.mp hi).elim (fun e => e ▸ va.le) (mx i),c,st⟩)
    rw [card_insert_of_notMem nv,cc] at this
    omega
  obtain ⟨i,hi,e⟩ := has.ends (by decide)
  rcases mem_insert.mp hi with rfl | h
  · exact e
  exact (no i h (e.mono yk)).elim

/-- (H6) Puntos posteriores: un núcleo de 23 puntos sin finales de color `c`. Todo punto posterior
que empieza una cadena de color `c` termina una de ese color con los otros cuatro en el núcleo,
y para cada punto `u` del núcleo hay una que lo evita. -/
theorem post_end {T : Finset ℝ} {y v u : ℝ} {c : Bool} (tk : T ⊆ K) (tc : T.card = 23)
    (mx : ∀ i ∈ T, i ≤ y) (no : ∀ i ∈ T, ¬ F.Ends c K 5 i) (hv : v ∈ K) (yv : y < v)
    (st : F.Starts c K 5 v) (hu : u ∈ T) : F.Ends c (insert v (T.erase u)) 5 v := by
  have nv : v ∉ T.erase u := fun h => (mx v (mem_of_mem_erase h)).not_gt yv
  have yk : insert v (T.erase u) ⊆ K := insert_subset hv (Subset.trans (erase_subset _ _) tk)
  have has : F.Has c (insert v (T.erase u)) 5 := by
    by_contra h
    have := X.same _ yk c h v (mem_insert_self _ _)
      (.inl ⟨fun i hi => (mem_insert.mp hi).elim (fun e => e.le)
        (fun h => (mx i (mem_of_mem_erase h)).trans yv.le),st⟩)
    rw [card_insert_of_notMem nv,card_erase_of_mem hu,tc] at this
    omega
  obtain ⟨i,hi,e⟩ := has.ends (by decide)
  rcases mem_insert.mp hi with rfl | h
  · exact e
  exact (no i (mem_of_mem_erase h) (e.mono yk)).elim

/-! ### El último comienzo -/

/-- Si `s` es el último punto que empieza una cadena y empieza una de color `c`, entonces
`yy c = s`. -/
theorem yy_last {s : ℝ} {c : Bool} (hs : s ∈ K) (st : F.Starts c K 5 s)
    (last : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ s) : yy F K c = s ∧ s ∈ LS F K c := by
  have ne : (PP F K c).Nonempty ∨ True := .inr trivial
  have sw : s ∉ WW F K := fun h => (mem_WW.mp h).2.2 c st
  have sLS : s ∈ LS F K c := by
    refine mem_sdiff.mpr ⟨?_,sw⟩
    by_cases e : ∃ d, F.Ends d K 5 s
    · obtain ⟨d,e⟩ := e
      have := X.endStart hs e st
      have dc : d = c := by
        by_contra ne'
        have dn : d = !c := Bool.eq_not.mpr ne'
        subst dn
        exact X.clash e (by simpa using st)
      subst dc
      exact mem_union_right _ this
    exact mem_union_left _ (mem_UU.mpr ⟨hs,fun d h => e ⟨d,h⟩⟩)
  have lsne : (LS F K c).Nonempty := ⟨s,sLS⟩
  have ymem : yy F K c ∈ LS F K c := by unfold yy; rw [dif_pos lsne]; exact max'_mem _ _
  have yle : s ≤ yy F K c := by unfold yy; rw [dif_pos lsne]; exact le_max' _ _ sLS
  obtain ⟨e,h⟩ := X.LS_starts ymem
  have yk : yy F K c ∈ K := by
    rcases mem_union.mp (mem_sdiff.mp ymem).1 with h | h
    · exact UU_sub h
    · exact PP_sub _ h
  exact ⟨le_antisymm (last _ yk e h) yle,sLS⟩

/-- El núcleo de la izquierda es U hasta `yy d` más todo P d. -/
theorem TT_card (d : Bool) (ne : (PP F K d).Nonempty) :
    (TT F K d).card = ((UU F K).filter (· ≤ yy F K d)).card + (PP F K d).card := by
  rw [← card_union_of_disjoint ((X.PP_UU d).mono_left (filter_subset _ _))]
  congr 1
  ext i
  simp only [TT,mem_filter,mem_union]
  constructor
  · rintro ⟨h | h,le⟩
    · exact .inl ⟨h,le⟩
    · exact .inr h
  rintro (⟨h,le⟩ | h)
  · exact ⟨.inl h,le⟩
  exact ⟨.inr h,X.PP_le_yy d ne h⟩

/-- Los puntos del núcleo de la izquierda no terminan cadenas del otro color, y los que terminan
una de su color son puntos de paso. -/
theorem TT_ends (d : Bool) {i : ℝ} (h : i ∈ TT F K d) : ¬ F.Ends (!d) K 5 i := by
  intro e
  rcases mem_union.mp (mem_TT.mp h).1 with u | p
  · exact (mem_UU.mp u).2 _ e
  exact X.clash e (by simpa using (mem_PP.mp p).2.2)

theorem TT_pass (d : Bool) {i : ℝ} (h : i ∈ TT F K d) (e : F.Ends d K 5 i) : i ∈ PP F K d := by
  rcases mem_union.mp (mem_TT.mp h).1 with u | p
  · exact ((mem_UU.mp u).2 _ e).elim
  exact p

/-- **Lema A.** Con 45 puntos, sea `s` el último punto que empieza una cadena, de color `c`. Si el
núcleo de la izquierda de `c` tiene 23 puntos y el de `!c` al menos 22, falla una refutación:
marcas (lema M), la familia D, marcas cualesquiera o bloques. Son los pasos 1 y 2a de `README.md`. -/
theorem lemmaA (R : Refs45) (sz : K.card = 45) {s : ℝ} {c : Bool} (hs : s ∈ K) (st : F.Starts c K 5 s)
    (last : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ s)
    (t23 : (TT F K c).card = 23) (t22 : 22 ≤ (TT F K (!c)).card) : False := by
  have ne := X.pne (by omega)
  have pass := R.pass _ F K X (!c)
  rw [Bool.not_not] at pass
  obtain ⟨ys,sLS⟩ := X.yy_last hs st last
  have only : ¬ F.Starts (!c) K 5 s := fun h => by
    have := X.TT_same c (ne c) (ys ▸ h)
    omega
  have tc := X.TT_card c (ne c)
  have tn := X.TT_card (!c) (ne (!c))
  rw [ys] at tc
  have ylt : yy F K (!c) ≤ s := by
    obtain ⟨e,h⟩ := X.LS_starts (X.yy_mem (!c) (ne (!c)))
    exact last _ (X.TT_sub _ (X.yy_TT (!c) (ne (!c)))) e h
  have mono : ((UU F K).filter (· ≤ yy F K (!c))).card ≤ ((UU F K).filter (· ≤ s)).card :=
    card_le_card fun i h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans ylt⟩
  have u20 := X.uu20
  have usub : ((UU F K).filter (· ≤ s)).card ≤ (UU F K).card := card_le_card (filter_subset _ _)
  have pq : (PP F K c).card ≤ (PP F K (!c)).card + 1 := by omega
  have p3 : 3 ≤ (PP F K c).card := by omega
  -- el núcleo y sus propiedades
  have ck := X.TT_sub c
  have sC : s ∈ TT F K c := ys ▸ X.yy_TT c (ne c)
  have mxC : ∀ i ∈ TT F K c, i ≤ s := fun i h => ys ▸ (mem_TT.mp h).2
  have noC : ∀ i ∈ TT F K c, ¬ F.Ends (!c) K 5 i := fun i h => X.TT_ends c h
  have passC : ∀ i ∈ TT F K c, F.Ends c K 5 i → F.Starts c K 5 i := fun i h e =>
    (mem_PP.mp (X.TT_pass c h e)).2.2
  have hiC : ((TT F K c).filter (F.Ends c K 5)).card ≤ (PP F K c).card :=
    card_le_card fun i h => X.TT_pass c (mem_filter.mp h).1 (mem_filter.mp h).2
  -- toda marca anterior a s termina una cadena de color !c desde el núcleo
  have mk : ∀ i ∈ K, i ∉ TT F K c → i < s → F.Ends (!c) (insert i (TT F K c)) 5 i := fun i hi ni is =>
    X.mark_end ck t23 sC mxC st noC hi ni is
  have markP : ∀ i ∈ PP F K (!c), i < s ∧ F.Ends (!c) (insert i (TT F K c)) 5 i ∧
      F.Starts (!c) K 5 i := by
    intro i hi
    obtain ⟨ik,e,st'⟩ := mem_PP.mp hi
    have is : i < s := (last i ik _ st').lt_of_ne fun h => only (h ▸ st')
    exact ⟨is,mk i ik (fun h => noC i h e) is,st'⟩
  rcases le_or_gt 4 (PP F K (!c)).card with q4 | q3
  · rcases le_or_gt (PP F K c).card 11 with p11 | p12
    · exact R.marks _ F K X c _ _ q4 p11 (.inr pq) ⟨TT F K c,PP F K (!c),s,ck,PP_sub _,t23,rfl,sC,mxC,st,noC,passC,hiC,
        markP⟩
    omega
  -- como mucho tres puntos de paso de color !c: marcas cualesquiera o bloques
  let Vm := (VV F K \ WW F K).filter (· < s)
  let G := PP F K (!c) ∪ Vm
  have gk : G ⊆ K := union_subset (PP_sub _) fun i h => VV_sub (mem_sdiff.mp (mem_filter.mp h).1).1
  have gm : ∀ i ∈ G, i < s ∧ F.Ends (!c) (insert i (TT F K c)) 5 i := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact ⟨(markP i h).1,(markP i h).2.1⟩
    obtain ⟨hv,is⟩ := mem_filter.mp h
    obtain ⟨hv,hw⟩ := mem_sdiff.mp hv
    refine ⟨is,mk i (VV_sub hv) (fun hc => ?_) is⟩
    rcases mem_union.mp (mem_TT.mp hc).1 with u | p
    · exact hw (WW_eq ▸ mem_inter.mpr ⟨u,hv⟩)
    exact disjoint_left.mp (X.PP_VV c) hv p
  rcases le_or_gt 4 G.card with g4 | g3
  · obtain ⟨G4,g4s,g4c⟩ := exists_subset_card_eq g4
    exact R.vmarks _ F K X c _ (by omega) ⟨TT F K c,G4,s,ck,Subset.trans g4s gk,t23,g4c,sC,mxC,st,noC,passC,hiC,
      fun i h => gm i (g4s h)⟩
  -- bloques: U hasta s y lo que va después de s
  apply R.blocks _ F K X
  refine ⟨(UU F K).filter (· ≤ s),K.filter (s < ·),Subset.trans (filter_subset _ _) UU_sub,
    filter_subset _ _,fun i hi j hj => (mem_filter.mp hi).2.trans_lt (mem_filter.mp hj).2,
    fun i hi => (mem_UU.mp (mem_filter.mp hi).1).2,
    fun j hj d h => (last j (mem_filter.mp hj).1 d h).not_gt (mem_filter.mp hj).2,by omega,?_⟩
  have split : K.filter (· ≤ s) ⊆ ((UU F K).filter (· ≤ s) ∪ PP F K c) ∪ G := by
    intro i hi
    obtain ⟨ik,is⟩ := mem_filter.mp hi
    rcases X.cover ik with h | h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,is⟩))
    · by_cases w : i ∈ WW F K
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨WW_UU w,is⟩))
      refine mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,w⟩,?_⟩))
      exact is.lt_of_ne fun e => (mem_VV.mp h).2 c (e ▸ st)
    all_goals cases c
    all_goals first
      | exact mem_union_left _ (mem_union_right _ h)
      | exact mem_union_right _ (mem_union_left _ h)
  have c1 := card_le_card split
  have c2 := card_union_le (((UU F K).filter (· ≤ s)) ∪ PP F K c) G
  have c3 := card_union_le ((UU F K).filter (· ≤ s)) (PP F K c)
  have c4 := card_filter_add_card_filter_not (s := K) (fun i => i ≤ s)
  have c5 : (K.filter fun i => ¬ i ≤ s) = K.filter (s < ·) := by
    ext i; simp only [mem_filter,not_le]
  rw [c5] at c4
  omega

end Ctx
end ES7.Frame
