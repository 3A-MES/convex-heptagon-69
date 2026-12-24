import ES7.SelFRealise
import ES7.SelMake

/-! # Construcción de las selecciones del camino a 69

`Build` recoge un núcleo de 23 puntos con sus marcas, posteriores y colas dentro de un conjunto
equilibrado `K`; `Build.sel` da la selección `SelF` correspondiente. Los altos son los puntos del
núcleo que terminan una cinco-cadena de color `c` con los otros cuatro en el núcleo o las marcas:
no dependen de los posteriores ni de las colas. -/
noncomputable section
open scoped Classical
namespace ES7
open Finset Frame
variable {S : Finset Point} {F : Frame S} {K : Finset ℝ}

/-- Un tramo inicial `E` de `M` contiene los primeros puntos de `M`. -/
theorem listed_low {M E : Finset ℝ} (down : ∀ x ∈ M, ∀ y ∈ E, x ≤ y → x ∈ E) (em : E ⊆ M) {i : ℕ}
    (hi : i < E.card) : listed M i ∈ E := by
  have iM : i < M.card := hi.trans_le (card_le_card em)
  by_contra n
  have lt : ∀ y ∈ E, y < listed M i := fun y hy => by
    by_contra h
    exact n (down _ (listed_mem iM) y hy (le_of_not_gt h))
  have sub : E ⊆ (range i).image (listed M) := fun y hy => by
    obtain ⟨k,hk,e⟩ := listed_onto (em hy)
    refine mem_image.mpr ⟨k,mem_range.mpr ?_,e⟩
    by_contra h
    have := lt y hy
    rw [← e] at this
    rcases (le_of_not_gt h).eq_or_lt with r | r
    · exact this.ne (by rw [r])
    exact this.not_gt (listed_lt r hk)
  have := (card_le_card sub).trans card_image_le
  rw [card_range] at this
  omega

structure Build (F : Frame S) (K : Finset ℝ) (c : Bool) (C M G P Ty T2 : Finset ℝ) (a : ℝ)
    (mz pr : Bool) (an : ℕ) : Prop where
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  bal : F.Balanced K
  ck : C ⊆ K
  mkK : M ⊆ K
  gk : G ⊆ K
  pk : P ⊆ K
  yk : Ty ⊆ K
  tk : T2 ⊆ K
  cc : C.card = 23
  aC : a ∈ C
  mx : ∀ i ∈ C, i ≤ a
  no : ∀ i ∈ C, ¬ F.Ends (!c) K 5 i
  pass : ∀ i ∈ C, F.Ends c K 5 i → F.Starts c K 5 i
  mh : ∀ i ∈ M, i < a ∧ F.Ends (!c) (insert i C) 5 i ∧ F.Starts (!c) K 5 i
  gh : ∀ i ∈ G, i < a ∧ F.Ends (!c) (insert i C) 5 i
  mg : Disjoint M G
  ph : ∀ i ∈ P, a < i ∧ (∀ u ∈ C, F.Ends (!c) (insert i (C.erase u)) 5 i) ∧ F.Starts (!c) K 5 i
  yc : Ty.card = 4
  ya : ∀ i ∈ Ty, a < i
  y2 : ∀ i ∈ Ty, ∀ j ∈ Ty, i < j → F.turn c a i j
  y3 : ∀ i ∈ Ty, ∀ j ∈ Ty, ∀ k ∈ Ty, i < j → j < k → F.turn c i j k
  plain : mz = false → P = ∅ ∧ T2 = ∅
  s2 : 0 < T2.card → ∃ s ∈ P, (∀ i ∈ P, i ≤ s) ∧ (∀ i ∈ T2, s < i) ∧
    ∀ i ∈ T2, ∀ j ∈ T2, i < j → F.turn (!c) s i j
  s3 : ∀ i ∈ T2, ∀ j ∈ T2, ∀ k ∈ T2, i < j → j < k → F.turn (!c) i j k
  fst : pr = true → ∃ f ∈ M, (∀ i ∈ M, f ≤ i) ∧ (∀ i ∈ G, f < i) ∧
    ∀ i ∈ C, F.Ends c K 5 i → f < i
  /-- Las primeras `an` marcas van antes que todo punto del núcleo que termina una cadena. -/
  ant : ∀ i < an, i < M.card → ∀ x ∈ C, F.Ends c K 5 x → listed M i < x
  size : M.card + G.card + P.card + T2.card ≤ 17

namespace Build
variable {c : Bool} {C M G P Ty T2 : Finset ℝ} {a : ℝ} {mz pr : Bool} {an : ℕ}

/-- Los altos. -/
def highs (F : Frame S) (c : Bool) (C M G : Finset ℝ) : Finset ℝ :=
  C.filter (F.Ends c (C ∪ M ∪ G) 5)

theorem selData (X : Build F K c C M G P Ty T2 a mz pr an) (lib : Bool) :
    ∃ D : SelF ⟨(highs F c C M G).card,M.card,G.card,P.card,T2.card,mz,pr,lib,23,4,false,an⟩,
      D.mr = listed M ∧ D.hi = listed (highs F c C M G) ∧ D.ps = listed P ∧
      ∀ x y z, D.F.turn D.c x y z ↔ F.turn c x y z := by
  have clash : ∀ d i, F.Ends d K 5 i → F.Starts (!d) K 5 i → False := fun d i e s =>
    X.bal.disjoint X.gp (c := !d) (by simpa using e) s
  set Hs := highs F c C M G with hHs
  set Ex := Ty \ (P ∪ T2) with hEx
  have hc : Hs ⊆ C := filter_subset _ _
  have exy : Ex ⊆ Ty := sdiff_subset
  let V := C ∪ M ∪ G ∪ P ∪ Ty ∪ T2
  have wV : C ∪ M ∪ G ⊆ V := fun i h => by simp only [V,mem_union] at h ⊢; tauto
  have cV : C ⊆ V := fun i h => by simp only [V,mem_union]; tauto
  have mV : M ⊆ V := fun i h => by simp only [V,mem_union]; tauto
  have gV : G ⊆ V := fun i h => by simp only [V,mem_union]; tauto
  have pV : P ⊆ V := fun i h => by simp only [V,mem_union]; tauto
  have yV : Ty ⊆ V := fun i h => by simp only [V,mem_union]; tauto
  have tV : T2 ⊆ V := fun i h => by simp only [V,mem_union]; tauto
  have vk : V ⊆ K := union_subset (union_subset (union_subset (union_subset (union_subset X.ck X.mkK)
    X.gk) X.pk) X.yk) X.tk
  have vq := Subset.trans vk X.bal.1
  have t2a : ∀ i ∈ T2, a < i := fun i hi => by
    obtain ⟨s,sp,_,lt,_⟩ := X.s2 (card_pos.mpr ⟨i,hi⟩)
    exact (X.ph s sp).1.trans (lt i hi)
  have pt2 : ∀ i ∈ P, ∀ j ∈ T2, i < j := fun i hi j hj => by
    obtain ⟨s,_,le,lt,_⟩ := X.s2 (card_pos.mpr ⟨j,hj⟩)
    exact (le i hi).trans_lt (lt j hj)
  -- una cadena de V que acaba en el núcleo solo usa núcleo y marcas
  have back : ∀ d, ∀ y ∈ C, F.Ends d V 5 y → F.Ends d (C ∪ M ∪ G) 5 y := by
    rintro d y hy ⟨U,us,sz,ch,yu,mm⟩
    refine ⟨U,fun i hi => ?_,sz,ch,yu,mm⟩
    have le := (mm i hi).trans (X.mx y hy)
    have := us hi
    simp only [V,mem_union] at this ⊢
    rcases this with ((h | h) | h) | h
    · exact h
    · exact ((X.ph i h).1.not_ge le).elim
    · exact ((X.ya i h).not_ge le).elim
    exact ((t2a i h).not_ge le).elim
  have wk : C ∪ M ∪ G ⊆ K := Subset.trans wV vk
  have hK : ∀ i ∈ Hs, F.Ends c K 5 i := fun i hi => (mem_filter.mp hi).2.mono wk
  have mK : ∀ i ∈ M, F.Ends (!c) K 5 i := fun i hi =>
    (X.mh i hi).2.1.mono (insert_subset (X.mkK hi) X.ck)
  have gK : ∀ i ∈ G, F.Ends (!c) K 5 i := fun i hi =>
    (X.gh i hi).2.mono (insert_subset (X.gk hi) X.ck)
  have pK : ∀ i ∈ P, F.Ends (!c) K 5 i := fun i hi =>
    ((X.ph i hi).2.1 a X.aC).mono (insert_subset (X.pk hi) (Subset.trans (erase_subset _ _) X.ck))
  have mC : ∀ i ∈ M, i ∉ C := fun i hi h => X.no i h (mK i hi)
  have gC : ∀ i ∈ G, i ∉ C := fun i hi h => X.no i h (gK i hi)
  have lC : C \ Hs ⊆ C := sdiff_subset
  have split : ∀ y ∈ C, y ∈ C \ Hs ∨ ∃ i < Hs.card, listed Hs i = y := fun y hy => by
    by_cases h : y ∈ Hs
    · exact .inr (listed_onto h)
    exact .inl (mem_sdiff.mpr ⟨hy,h⟩)
  -- testigo de tapa desde el núcleo
  have wit : ∀ i ∈ V, ∀ D ⊆ C, F.Ends (!c) (insert i D) 5 i →
      ∃ x ∈ D, x < i ∧ F.inc V (!c) 3 x i := fun i hi D dc e => by
    have sub : insert i D ⊆ V := insert_subset hi (Subset.trans dc cV)
    obtain ⟨y,yw,lt,r⟩ := e.rank (Subset.trans sub vq)
    exact ⟨y,(mem_insert.mp yw).resolve_left lt.ne,lt,r.widen sub⟩
  have hsz : Hs.card ≤ 23 := X.cc ▸ card_le_card hc
  have hm : ∀ {T : Finset ℝ} {i : ℕ}, i < T.card → listed T i ∈ T := listed_mem
  have nz : (0 : ℕ) < 5 := by decide
  refine ⟨{
    S := S, gp := X.gp, avoid := X.avoid, F := F, c := c, V := V, bal := X.bal.sub vk
    L := C \ Hs, hi := listed Hs, mr := listed M, vk := listed G, ps := listed P
    ex := listed Ex, ne := Ex.card, t2 := listed T2, Ty := Ty, a := a
    small := ?_, neLe := X.yc ▸ card_le_card exy, neMz := ?_
    LV := fun i h => cV (lC h), hiV := fun i h => cV (hc (hm h)), mkV := fun i h => mV (hm h)
    vkV := fun i h => gV (hm h), psV := fun i h => pV (hm h), exV := fun i h => yV (exy (hm h))
    t2V := fun i h => tV (hm h), cover := ?_
    hiL := fun i hi h => (mem_sdiff.mp h).2 (hm hi)
    mkL := fun i hi h => mC _ (hm hi) (lC h), vkL := fun i hi h => gC _ (hm hi) (lC h)
    himk := fun i hi j hj e => mC _ (hm hj) (e ▸ hc (hm hi))
    hivk := fun i hi j hj e => gC _ (hm hj) (e ▸ hc (hm hi))
    mkvk := fun i hi j hj e => disjoint_left.mp X.mg (hm hi) (e ▸ hm hj)
    psex := fun i hi j hj e => (mem_sdiff.mp (hm hj)).2 (mem_union_left _ (e ▸ hm hi))
    ext2 := fun i hi j hj e => (mem_sdiff.mp (hm hi)).2 (mem_union_right _ (e ▸ hm hj))
    hiLt := fun i j ij h => listed_lt ij h, mkLt := fun i j ij h => listed_lt ij h
    vkLt := fun i j ij h => listed_lt ij h, psLt := fun i j ij h => listed_lt ij h
    exLt := fun i j ij h => listed_lt ij h, t2Lt := fun i j ij h => listed_lt ij h
    pst2 := fun i hi j hj => pt2 _ (hm hi) _ (hm hj)
    Lcard := by rw [card_sdiff_of_subset hc,X.cc]
    hsize := hsz, aCore := split a X.aC
    aL := fun x hx => X.mx x (lC hx), aH := fun i hi => X.mx _ (hc (hm hi))
    aM := fun i hi => (X.mh _ (hm hi)).1, aK := fun i hi => (X.gh _ (hm hi)).1
    aP := fun i hi => (X.ph _ (hm hi)).1, aE := fun i hi => X.ya _ (exy (hm hi))
    aT2 := fun i hi => t2a _ (hm hi)
    lowNo := ?_
    hiNo := fun i hi e => X.no _ (hc (hm hi)) (e.mono vk)
    mkNo := fun i hi e => clash c _ (e.mono vk) (X.mh _ (hm hi)).2.2
    psNo := fun i hi e => clash c _ (e.mono vk) (X.ph _ (hm hi)).2.2
    hiWit := ?_, mkWit := ?_, vkWit := ?_, psWit := ?_
    big := by show 4 ≤ 23; omega
    TyV := yV, TyNe := card_pos.mp (by rw [X.yc]; decide), nadaMz := fun h => by cases h
    TyCard := fun _ => X.yc, tailNo := fun h => by cases h
    TyA := X.ya, tailA := fun _ => X.y2, tailT := fun _ => X.y3
    TyEx := fun i hi => exy (hm hi), TyIn := ?_, t2Post := ?_, t2Cap := ?_
    t2T := fun i j k ij jk hk => X.s3 _ (hm (ij.trans (jk.trans hk))) _ (hm (jk.trans hk)) _ (hm hk)
      (listed_lt ij (jk.trans hk)) (listed_lt jk hk)
    early := fun i hi hq j hj => X.ant i hi hq _ (hc (hm hj)) (hK _ (hm hj))
    hi4 := ?_, mp4 := ?_, first := ?_ },rfl,rfl,rfl,fun _ _ _ => Iff.rfl⟩
  · have := X.size
    show 20 + Hs.card + M.card + G.card + P.card + 4 + T2.card ≤ 64
    omega
  · intro h
    obtain ⟨p0,t0⟩ := X.plain h
    rw [hEx,p0,t0]; simpa using X.yc
  · intro y hy
    by_cases p : y ∈ P
    · obtain ⟨i,hi,e⟩ := listed_onto p
      exact .inr (.inr (.inr (.inr (.inl ⟨i,hi,e⟩))))
    by_cases t : y ∈ T2
    · obtain ⟨i,hi,e⟩ := listed_onto t
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi,e⟩)))))
    simp only [V,mem_union] at hy
    rcases hy with ((((h | h) | h) | h) | h) | h
    · exact (split y h).imp id .inl
    · obtain ⟨i,hi,e⟩ := listed_onto h
      exact .inr (.inr (.inl ⟨i,hi,e⟩))
    · obtain ⟨i,hi,e⟩ := listed_onto h
      exact .inr (.inr (.inr (.inl ⟨i,hi,e⟩)))
    · exact (p h).elim
    · obtain ⟨i,hi,e⟩ := listed_onto (show y ∈ Ex from mem_sdiff.mpr ⟨h,by simp [p,t]⟩)
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i,hi,e⟩)))))
    exact (t h).elim
  · intro x hx d e
    obtain ⟨xc,xh⟩ := mem_sdiff.mp hx
    by_cases dc : d = c
    · exact xh (mem_filter.mpr ⟨xc,dc ▸ back d x xc e⟩)
    exact X.no x xc ((Bool.eq_not.mpr dc) ▸ e.mono vk)
  · intro i hi
    have e := (mem_filter.mp (hm (T := Hs) hi)).2
    obtain ⟨y,yv,lt,r⟩ := (e.mono wV).rank vq
    exact ⟨y,yv,lt,r⟩
  · intro i hi
    obtain ⟨x,xc,h⟩ := wit _ (mV (hm hi)) C Subset.rfl (X.mh _ (hm hi)).2.1
    exact ⟨x,split x xc,h⟩
  · intro i hi
    obtain ⟨x,xc,h⟩ := wit _ (gV (hm hi)) C Subset.rfl (X.gh _ (hm hi)).2
    exact ⟨x,split x xc,h⟩
  · intro i hi u
    by_cases uc : u ∈ C
    · obtain ⟨x,xc,h⟩ := wit _ (pV (hm hi)) _ (erase_subset u C) ((X.ph _ (hm hi)).2.1 u uc)
      obtain ⟨ne,xc⟩ := mem_erase.mp xc
      exact ⟨x,split x xc,ne,h⟩
    obtain ⟨x,xc,h⟩ := wit _ (pV (hm hi)) _ (erase_subset a C) ((X.ph _ (hm hi)).2.1 a X.aC)
    have xc := (mem_erase.mp xc).2
    exact ⟨x,split x xc,fun e => uc (e ▸ xc),h⟩
  · intro x hx
    have mz1 : ∀ y, y ∈ P ∨ y ∈ T2 → mz = true := fun y h => by
      by_contra n
      obtain ⟨p0,t0⟩ := X.plain (by simpa using n)
      rw [p0,t0] at h; simp at h
    by_cases p : x ∈ P
    · exact .inl ⟨mz1 x (.inl p),listed_onto p⟩
    by_cases t : x ∈ T2
    · exact .inr (.inr ⟨mz1 x (.inr t),listed_onto t⟩)
    exact .inr (.inl (listed_onto (mem_sdiff.mpr ⟨hx,by simp [p,t]⟩)))
  · intro h
    obtain ⟨s,sp,_⟩ := X.s2 h
    exact card_pos.mpr ⟨s,sp⟩
  · intro i j ij hj
    obtain ⟨s,sp,mxs,_,t⟩ := X.s2 (show 0 < T2.card from (Nat.zero_le _).trans_lt hj)
    obtain ⟨n,hn,e⟩ := listed_onto sp
    have pl : P.card - 1 < P.card := by omega
    have es : listed P (P.card - 1) = s := by
      refine le_antisymm (mxs _ (hm pl)) ?_
      rcases (show n ≤ P.card - 1 by omega).eq_or_lt with h | h
      · rw [← h,e]
      · rw [← e]; exact (listed_lt h pl).le
    show F.turn (!c) (listed P (P.card - 1)) _ _
    rw [es]
    exact t _ (hm (ij.trans hj)) _ (hm hj) (listed_lt ij hj)
  · intro i j k l ij jk kl hl h
    have hl : l < Hs.card := hl
    have mi := hm (T := Hs) (show i < _ by omega); have mj := hm (T := Hs) (show j < _ by omega)
    have mk' := hm (T := Hs) (show k < _ by omega); have ml := hm (T := Hs) hl
    exact PassD.no_four X.gp X.bal (hK _ mi) (X.pass _ (hc ml) (hK _ ml)) (X.ck (hc mi)) (X.ck (hc mj))
      (X.ck (hc mk')) (X.ck (hc ml)) (listed_lt ij (by omega)) (listed_lt jk (by omega))
      (listed_lt kl hl) h.1 h.2
  · intro x y z w hx hy hz hw xy yz zw h
    have key : ∀ x, ((∃ i < M.card, listed M i = x) ∨ ∃ i < P.card, listed P i = x) →
        x ∈ K ∧ F.Ends (!c) K 5 x ∧ F.Starts (!c) K 5 x := by
      rintro x (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
      · exact ⟨X.mkK (hm hi),mK _ (hm hi),(X.mh _ (hm hi)).2.2⟩
      exact ⟨X.pk (hm hi),pK _ (hm hi),(X.ph _ (hm hi)).2.2⟩
    exact PassD.no_four X.gp X.bal (c := !c) (key x hx).2.1 (key w hw).2.2 (key x hx).1 (key y hy).1
      (key z hz).1 (key w hw).1 xy yz zw (by simpa using h.1) (by simpa using h.2)
  · intro h
    obtain ⟨f,fm,le,lg,lh⟩ := X.fst h
    have m0 : 0 < M.card := card_pos.mpr ⟨f,fm⟩
    have e0 : listed M 0 = f := by
      obtain ⟨n,hn,e⟩ := listed_onto fm
      refine le_antisymm ?_ (le _ (hm m0))
      rcases (Nat.zero_le n).eq_or_lt with h | h
      · rw [h,e]
      · rw [← e]; exact (listed_lt h hn).le
    refine ⟨m0,fun i hi => ?_,fun i hi => ?_⟩
    · show listed M 0 < _
      rw [e0]; exact lh _ (hc (hm hi)) (hK _ (hm hi))
    show listed M 0 < _
    rw [e0]; exact lg _ (hm hi)

theorem sel (X : Build F K c C M G P Ty T2 a mz pr an) (lib : Bool) :
    Nonempty (SelF ⟨(highs F c C M G).card,M.card,G.card,P.card,T2.card,mz,pr,lib,23,4,false,an⟩) := by
  obtain ⟨D,_⟩ := X.selData lib
  exact ⟨D⟩

/-- Hay al menos tres altos, y no más que los puntos del núcleo que terminan una cadena en `K`. -/
theorem highs_ge (X : Build F K c C M G P Ty T2 a mz pr an) : 3 ≤ (highs F c C M G).card := by
  obtain ⟨D⟩ := X.sel false
  have : 23 - (highs F c C M G).card ≤ 20 := D.names_le
  omega

theorem highs_le (X : Build F K c C M G P Ty T2 a mz pr an) :
    (highs F c C M G).card ≤ (C.filter (F.Ends c K 5)).card :=
  card_le_card fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (mem_filter.mp hi).2.mono (union_subset (union_subset X.ck X.mkK) X.gk)⟩

end Build
end ES7
#print axioms ES7.Build.sel
