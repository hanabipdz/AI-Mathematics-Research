import Graham.WordTypes
import Graham.ThreeBlocks

namespace Graham

def TailPick := (i : Fin 3) → Bool → Fin (arity i)

def tailPoint {p : ℕ} (s : ChoiceWords p) (v : TailPick)
    (x : Vertex p) (a : Tail) : Words p (blockLength p) :=
  chosen s x (fun i => v i (a i))

theorem bool_sum_map (f : Bool → Bool) (a b c d : Bool)
    (h : bitZ a + bitZ b = bitZ c + bitZ d) :
    bitZ (f a) + bitZ (f b) = bitZ (f c) + bitZ (f d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [bitZ] <;> omega

private theorem bool_diff_aligned (a b c d : Bool)
    (h : bitZ b - bitZ a = bitZ d - bitZ c) : Aligned a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Aligned, bitZ]

theorem tailPoint_injective {p : ℕ} {s : ChoiceWords p} {v : TailPick}
    (hs : ∀ i, Function.Injective (s i))
    (hv : ∀ i, Function.Injective (v i)) :
    Function.Injective (fun z : Vertex p × Tail => tailPoint s v z.1 z.2) := by
  intro a b h
  apply Prod.ext
  · exact congrArg (fun w : Words p (blockLength p) => w.1) h
  · funext i
    have hh := congrFun (congrArg Prod.snd h) i
    exact hv i (hs i hh)

theorem tailPoint_rect {p : ℕ} {s : ChoiceWords p} {v : TailPick}
    (hs : ∀ i, Function.Injective (s i))
    (hv : ∀ i, Function.Injective (v i))
    {x y z w : Vertex p × Tail}
    (hne : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w)
    (hp : ∀ i, bitZ (x.1 i) + bitZ (y.1 i) = bitZ (z.1 i) + bitZ (w.1 i))
    (ht : ∀ i, bitZ (x.2 i) + bitZ (y.2 i) = bitZ (z.2 i) + bitZ (w.2 i))
    (co : WordCoordinates p) :
    Rect (co.assemble (tailPoint s v x.1 x.2))
      (co.assemble (tailPoint s v y.1 y.2))
      (co.assemble (tailPoint s v z.1 z.2))
      (co.assemble (tailPoint s v w.1 w.2)) := by
  have hi := tailPoint_injective hs hv
  apply co.rect_lift
  · exact hp
  · intro j i
    exact bool_sum_map (fun b => s j (v j b) i) _ _ _ _ (ht j)
  · exact hi.ne hne.1
  · exact hi.ne hne.2.1
  · exact hi.ne hne.2.2.1
  · exact hi.ne hne.2.2.2.1
  · exact hi.ne hne.2.2.2.2.1
  · exact hi.ne hne.2.2.2.2.2

theorem tailPoint_stable {p : ℕ} {co : WordCoordinates p}
    {χ : Vertex (after p 3) → Vertex (after p 3) → Bool}
    {s : ChoiceWords p} (hs : StableWords co χ s) (v : TailPick)
    (x y : Vertex p) (a b c d : Tail) (h : diff a b = diff c d) :
    χ (co.assemble (tailPoint s v x a)) (co.assemble (tailPoint s v y b)) =
      χ (co.assemble (tailPoint s v x c)) (co.assemble (tailPoint s v y d)) := by
  apply hs.2.2 x y (fun i => v i (a i)) (fun i => v i (b i))
    (fun i => v i (c i)) (fun i => v i (d i))
  intro i
  rcases bool_diff_aligned _ _ _ _ (congrFun h i) with h1|h2
  · exact Or.inl ⟨congrArg (v i) h1.1,congrArg (v i) h1.2⟩
  · exact Or.inr ⟨congrArg (v i) h2.1,congrArg (v i) h2.2⟩

end Graham
