import ES7.GLast

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

theorem keptAsc (k h : ℕ) : (left h ++ right k h).Pairwise (· < ·) := by
  refine List.pairwise_append.mpr ⟨orderedUpto _ _,orderedUpto _ _,?_⟩
  intro i hi j hj
  have a := (uptoMem.mp hi).2
  have b' := (uptoMem.mp hj).1
  unfold leftS at a
  unfold rightS b e at b'
  omega

theorem keptMem {i : ℕ} (u : i ∈ left h ++ right k h) : ContactG.keptId k h i := by
  simp only [List.mem_append,left,right,uptoMem,leftS,rightS,b,e] at u
  unfold ContactG.keptId
  omega

theorem keptBlock : Good D (bKept k h) := by
  rw [bKept,append,addGood,hMap,flat]
  constructor
  · obtain ⟨i,li,hi⟩ := D.lastExists
    exact ⟨i,List.mem_range.mpr (by omega),by simpa [valG] using hi⟩
  intro g hg
  obtain ⟨len,sub⟩ := combo hg
  obtain ⟨a,b,c,d,e,f,rfl⟩ : ∃ a b c d e f, g = [a,b,c,d,e,f] := by
    match g with
    | [a,b,c,d,e,f] => exact ⟨a,b,c,d,e,f,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ => simp at len
  have asc := (keptAsc k h).sublist sub
  simp at asc
  have u : ∀ i ∈ [a,b,c,d,e,f], ContactG.keptId k h i := fun i m => keptMem (sub.subset m)
  have no := D.kept6 a b c d e f (decide_eq_true
    ⟨u a (by simp),u b (by simp),u c (by simp),u d (by simp),u e (by simp),u f (by simp),
     by omega,by omega,by omega,by omega,by omega⟩)
  rw [addGood,hMap]
  by_contra bad
  have all : ∀ i ∈ List.range 4, reads D (signs3 (([a,b,c,d,e,f].drop i).take 3)) := by
    intro i hi
    by_contra hn
    exact bad ⟨i,hi,(rNeg D _).mpr hn⟩
  exact no ((rTurn D a b c).mp (all 0 (by decide)))
    ((rTurn D b c d).mp (all 1 (by decide)))
    ((rTurn D c d e).mp (all 2 (by decide)))
    ((rTurn D d e f).mp (all 3 (by decide)))

end ES7.GProof
