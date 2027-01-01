import Graham.FullSliceShape
import Graham.EdgeExtraction

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def columnDrop (a : Vertex 5) : Vertex 4 :=
  Fin.snoc (tailOf (by decide : 3 ≤ 5) a) (a 4)

def sliceFromKeys (f : EdgeKey → Bool) (s : Bool) : Profile :=
  fun i => f (.slice (tailDirs.getD i.val 0) s)

theorem columnDrop_rect : ∀ a b c d : Vertex 5, Rect a b c d →
    a 3 = b 3 → a 3 = c 3 → a 3 = d 3 →
    Rect (columnDrop a) (columnDrop b) (columnDrop c) (columnDrop d) := by
  native_decide

theorem columnDrop_bits : ∀ a : Vertex 5,
    tailOf (by decide : 3 ≤ 4) (columnDrop a) = tailOf (by decide : 3 ≤ 5) a ∧
    columnDrop a 3 = a 4 := by
  native_decide

theorem column_tail_ne : ∀ a b : Vertex 5, a ≠ b → a 3 = b 3 → a 4 = b 4 →
    tailOf (by decide : 3 ≤ 5) a ≠ tailOf (by decide : 3 ≤ 5) b := by
  native_decide

theorem column_key_internal : ∀ a b : Vertex 5, a 3 = b 3 → a 4 = b 4 →
    key5 0 a b = .internal (normal (diff (tailOf (by decide : 3 ≤ 5) a)
      (tailOf (by decide : 3 ≤ 5) b))) := by
  native_decide

theorem column_key_slice : ∀ a b : Vertex 5, a 3 = b 3 → a 4 = false → b 4 = true →
    key5 0 a b = .slice (diff (tailOf (by decide : 3 ≤ 5) a)
      (tailOf (by decide : 3 ≤ 5) b)) (a 3) := by
  native_decide

theorem normal_in_base : ∀ u v : Tail, u ≠ v →
    ∃ i : Fin 13, normal (diff u v) = baseDirs.getD i.val 0 := by
  native_decide

theorem color5_column {g : ℕ} {f : EdgeKey → Bool}
    (hi : ∀ i : Fin 13, f (.internal (baseDirs.getD i.val 0)) = baseBit g i.val)
    {a b : Vertex 5} (hab : a ≠ b) (hc : a 3 = b 3) :
    color5 0 f a b = color4 g (sliceFromKeys f (a 3)) (columnDrop a) (columnDrop b) := by
  let u := tailOf (by decide : 3 ≤ 5) a
  let v := tailOf (by decide : 3 ≤ 5) b
  have hd (x y : Tail) : profileBit (sliceFromKeys f (a 3)) (diff x y) =
      f (.slice (diff x y) (a 3)) := by
    have hh := index_canonical x y
    simp only [profileBit, hh.1, dite_true, sliceFromKeys, hh.2]
  simp only [color4, (columnDrop_bits a).1, (columnDrop_bits b).1,
    (columnDrop_bits a).2, (columnDrop_bits b).2]
  change color5 0 f a b = if a 4 = b 4 then baseColor g (diff u v)
    else if a 4 = false then profileBit (sliceFromKeys f (a 3)) (diff u v)
    else profileBit (sliceFromKeys f (a 3)) (diff v u)
  cases ha : a 4 <;> cases hb : b 4
  · simp only [↓reduceIte]
    obtain ⟨i,h⟩ := normal_in_base u v (column_tail_ne a b hab hc (ha.trans hb.symm))
    unfold color5
    rw [column_key_internal a b hc (ha.trans hb.symm)]
    change f (.internal (normal (diff u v))) = _
    rw [h, hi]
    exact (baseColor_of_normal g i _ h).symm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold color5
    rw [column_key_slice a b hc ha hb]
    exact (hd u v).symm
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    unfold color5
    rw [key5_symm 0 a b, column_key_slice b a hc.symm hb ha]
    simpa only [← hc] using (hd v u).symm
  · simp only [↓reduceIte]
    obtain ⟨i,h⟩ := normal_in_base u v (column_tail_ne a b hab hc (ha.trans hb.symm))
    unfold color5
    rw [column_key_internal a b hc (ha.trans hb.symm)]
    change f (.internal (normal (diff u v))) = _
    rw [h, hi]
    exact (baseColor_of_normal g i _ h).symm

theorem columns_no_mono {g : ℕ} {f : EdgeKey → Bool}
    (hi : ∀ i : Fin 13, f (.internal (baseDirs.getD i.val 0)) = baseBit g i.val)
    (hg : ∀ s, GoodProfile g (sliceFromKeys f s)) :
    ∀ a b c d : Vertex 5, Rect a b c d → a 3 = b 3 → a 3 = c 3 → a 3 = d 3 →
      ¬ Mono (color5 0 f) a b c d := by
  intro a b c d hr hb hc hd hm
  apply hg (a 3) _ _ _ _ (columnDrop_rect a b c d hr hb hc hd)
  have hab := color5_column hi hr.1 hb
  have hac := color5_column hi hr.2.1 hc
  have had := color5_column hi hr.2.2.1 hd
  have hbc := color5_column hi hr.2.2.2.1 (hb.symm.trans hc)
  have hbd := color5_column hi hr.2.2.2.2.1 (hb.symm.trans hd)
  have hcd := color5_column hi hr.2.2.2.2.2.1 (hc.symm.trans hd)
  rw [← hb] at hbc hbd
  rw [← hc] at hcd
  simpa only [Mono, hab, hac, had, hbc, hbd, hcd] using hm

/-- Embed a four-cube into one of the two fixed-column slices. -/
def columnPut (s : Bool) (a : Vertex 4) : Vertex 5 :=
  Fin.snoc (Fin.snoc (tailOf (by decide : 3 ≤ 4) a) s) (a 3)

theorem columnPut_bits : ∀ (s : Bool) (a : Vertex 4),
    columnPut s a 3 = s ∧ columnDrop (columnPut s a) = a := by
  native_decide

theorem columnPut_rect : ∀ (s : Bool) (a b c d : Vertex 4), Rect a b c d →
    Rect (columnPut s a) (columnPut s b) (columnPut s c) (columnPut s d) := by
  native_decide

theorem local5_slice_good {g : ℕ} {f : EdgeKey → Bool} (hf : Local5 g 0 f)
    (s : Bool) : GoodProfile g (sliceFromKeys f s) := by
  intro a b c d hr hm
  have hp := columnPut_rect s a b c d hr
  apply hf.2 _ _ _ _ hp
  have hc (x y : Vertex 4) (hxy : x ≠ y) :
      color5 0 f (columnPut s x) (columnPut s y) =
      color4 g (sliceFromKeys f s) x y := by
    have hne : columnPut s x ≠ columnPut s y := by
      intro he
      have hh := congrArg columnDrop he
      rw [(columnPut_bits s x).2, (columnPut_bits s y).2] at hh
      exact hxy hh
    have hh := color5_column hf.1 hne
      ((columnPut_bits s x).1.trans (columnPut_bits s y).1.symm)
    simpa only [(columnPut_bits s x).1, (columnPut_bits s x).2,
      (columnPut_bits s y).2] using hh
  simpa only [Mono, hc _ _ hr.1, hc _ _ hr.2.1, hc _ _ hr.2.2.1,
    hc _ _ hr.2.2.2.1, hc _ _ hr.2.2.2.2.1, hc _ _ hr.2.2.2.2.2.1] using hm

/-- Full-support slice replacement with the column condition expressed as
    goodness of the two four-dimensional profiles. -/
theorem local5_replace_full_profiles {g : ℕ} {f f' : EdgeKey → Bool} {e : Bool}
    (hf : Local5 g 0 f)
    (hsame : ∀ k, ¬ FullSliceKey k → f' k = f k)
    (hkeep : ∀ k, FullSliceKey k → f' k = e → f k = e)
    (hflat : ∀ s, f (.horizontal (fun _ => 0) s) = e)
    (hg : ∀ s, GoodProfile g (sliceFromKeys f' s)) : Local5 g 0 f' := by
  have hi : ∀ i : Fin 13, f' (.internal (baseDirs.getD i.val 0)) = baseBit g i.val :=
    fun i => (hsame _ (by simp [FullSliceKey])).trans (hf.1 i)
  exact local5_replace_full hf hsame hkeep hflat (columns_no_mono hi hg)

end Graham
