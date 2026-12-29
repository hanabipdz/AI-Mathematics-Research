import Graham.CoverSearch

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Graham

def reorderRect (q : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let (a,b,c,d) := q
  [(a,b,c,d),(b,a,c,d),(a,b,d,c),(b,a,d,c),
   (c,d,a,b),(d,c,a,b),(c,d,b,a),(d,c,b,a)]

def allRectCodes := rects4.flatMap reorderRect

theorem vertexNat4_surj : ∀ a : Vertex 4, ∃ i : Fin 16, vertexNat4 i.val = a := by
  native_decide

theorem allRectCodes_complete :
    ∀ a b c d : Fin 16, Rect (vertexNat4 a.val) (vertexNat4 b.val)
      (vertexNat4 c.val) (vertexNat4 d.val) →
      (a.val,b.val,c.val,d.val) ∈ allRectCodes := by
  native_decide

theorem color4_symm (g : ℕ) (x : Profile) : SymColor (color4 g x) := by
  intro a b
  unfold color4
  by_cases h : a 3 = b 3
  · have he : baseColor g (diff (tailOf (by decide) a) (tailOf (by decide) b)) =
        baseColor g (diff (tailOf (by decide) b) (tailOf (by decide) a)) := by
      simp only [baseColor, normal_diff_symm]
    simp [h, he]
  · cases ha : a 3 <;> cases hb : b 3 <;> simp_all

theorem mono_reorder {V : Type*} {χ : V → V → Bool} (hs : SymColor χ)
    (a b c d : V) :
    ∀ q ∈ ([(a,b,c,d),(b,a,c,d),(a,b,d,c),(b,a,d,c),
            (c,d,a,b),(d,c,a,b),(c,d,b,a),(d,c,b,a)] : List (V × V × V × V)),
      Mono χ q.1 q.2.1 q.2.2.1 q.2.2.2 → Mono χ a b c d := by
  have h₁ := hs a b
  have h₂ := hs a c
  have h₃ := hs a d
  have h₄ := hs b c
  have h₅ := hs b d
  have h₆ := hs c d
  intro q hq hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq|hq|hq|hq|hq|hq|hq|hq <;> subst q <;>
    simp only [Mono] at * <;> grind

theorem goodProfile_of_rules {g : ℕ} {x : Profile}
    (h : ∀ q ∈ rects4, ¬ Mono (color4 g x) (vertexNat4 q.1)
      (vertexNat4 q.2.1) (vertexNat4 q.2.2.1) (vertexNat4 q.2.2.2)) :
    GoodProfile g x := by
  intro a b c d hr hm
  obtain ⟨i,rfl⟩ := vertexNat4_surj a
  obtain ⟨j,rfl⟩ := vertexNat4_surj b
  obtain ⟨k,rfl⟩ := vertexNat4_surj c
  obtain ⟨l,rfl⟩ := vertexNat4_surj d
  obtain ⟨q,hq,hrq⟩ := List.mem_flatMap.mp (allRectCodes_complete i j k l hr)
  rcases q with ⟨u,v,w,z⟩
  simp only [reorderRect, List.mem_cons, List.not_mem_nil, or_false] at hrq
  apply h (u,v,w,z) hq
  apply mono_reorder (color4_symm g x) (vertexNat4 u) (vertexNat4 v)
    (vertexNat4 w) (vertexNat4 z)
    (vertexNat4 i.val,vertexNat4 j.val,vertexNat4 k.val,vertexNat4 l.val)
  · rcases hrq with he|he|he|he|he|he|he|he <;>
      simp_all
  · exact hm

theorem goodProfile_iff_rules (g : ℕ) (x : Profile) :
    GoodProfile g x ↔ ∀ q ∈ rects4, ¬ Mono (color4 g x) (vertexNat4 q.1)
      (vertexNat4 q.2.1) (vertexNat4 q.2.2.1) (vertexNat4 q.2.2.2) :=
  ⟨fun h q hq => h _ _ _ _ (rects4_valid q hq), goodProfile_of_rules⟩

end Graham
