import Graham.ProfileBrackets
import Graham.VerticalProfile

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Extract a local witness together with both horizontal and vertical
    profiles of the original colouring. -/
theorem local5_full_of_edges (g : ℕ) (χ : Vertex 5 → Vertex 5 → Bool)
    (hk : ∀ a b c d, a ≠ b → c ≠ d → key5 0 a b = key5 0 c d → χ a b = χ c d)
    (hb : ∀ i : Fin 13, ∀ a b, a ≠ b →
      key5 0 a b = .internal (baseDirs.getD i.val 0) → χ a b = baseBit g i.val)
    (hn : ¬ HasMonoRect χ) :
    ∃ f : EdgeKey → Bool, Local5 g 0 f ∧
      (∀ a b, a ≠ b → f (key5 0 a b) = χ a b) ∧
      (∀ s, horizontalProfile f s = sliceProfile χ s) ∧
      (∀ s, sliceFromKeys f s = verticalProfile χ s) := by
  classical
  let f : EdgeKey → Bool := fun k =>
    if h : ∃ a b, a ≠ b ∧ key5 0 a b = k then
      χ (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    else false
  have hf : ∀ a b, a ≠ b → f (key5 0 a b) = χ a b := by
    intro a b hab
    have h : ∃ x y, x ≠ y ∧ key5 0 x y = key5 0 a b := ⟨a,b,hab,rfl⟩
    dsimp only [f]
    rw [dif_pos h]
    have hh := Classical.choose_spec (Classical.choose_spec h)
    exact hk _ _ _ _ hh.1 hab hh.2
  have hl : Local5 g 0 f := by
    constructor
    · intro i
      obtain ⟨a,b,hab,hk'⟩ := internal_key_witness i
      rw [← hk', hf a b hab]
      exact hb i a b hab hk'
    · intro a b c d hr hm
      apply hn
      refine ⟨a,b,c,d,hr,?_⟩
      simpa only [Mono, color5, hf _ _ hr.1, hf _ _ hr.2.1, hf _ _ hr.2.2.1,
        hf _ _ hr.2.2.2.1, hf _ _ hr.2.2.2.2.1, hf _ _ hr.2.2.2.2.2.1] using hm
  refine ⟨f,hl,hf,fun s => horizontalProfile_of_coloring hf s,?_⟩
  intro s
  funext i
  have hh := hf _ _ (vertical_distinct i s)
  simpa only [vertical_key, sliceFromKeys, verticalProfile] using hh

theorem local5_full_of_internal_uniform (g : ℕ) (χ : Vertex 5 → Vertex 5 → Bool)
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hi : ∀ a b, a ≠ b → prefix5 a = prefix5 b → χ a b = baseColor g (tailDelta a b))
    (ht : ∀ a b c d, prefix5 a ≠ prefix5 b → prefix5 a = prefix5 c →
      prefix5 b = prefix5 d → tailDelta a b = tailDelta c d → χ a b = χ c d) :
    ∃ f : EdgeKey → Bool, Local5 g 0 f ∧
      (∀ a b, a ≠ b → f (key5 0 a b) = χ a b) ∧
      (∀ s, horizontalProfile f s = sliceProfile χ s) ∧
      (∀ s, sliceFromKeys f s = verticalProfile χ s) := by
  apply local5_full_of_edges g χ _ _ hn
  · intro a b c d hab hcd h
    exact key0_edge_colour hs g hi ht hab hcd h
  · intro i a b hab h
    obtain ⟨hp,hd⟩ := internal_key_spec h
    exact (hi a b hab hp).trans (baseColor_of_normal g i _ hd)

end Graham
