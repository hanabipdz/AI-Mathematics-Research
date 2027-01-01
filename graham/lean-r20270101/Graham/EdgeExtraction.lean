import Graham.KeyColour
import Graham.SliceExtraction
import Graham.InternalTables

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The key-colour argument restricted to actual edges. -/
theorem key0_edge_colour {χ : Vertex 5 → Vertex 5 → Bool} (hs : SymColor χ) (g : ℕ)
    (hi : ∀ a b, a ≠ b → prefix5 a = prefix5 b → χ a b = baseColor g (tailDelta a b))
    (ht : ∀ a b c d, prefix5 a ≠ prefix5 b → prefix5 a = prefix5 c →
      prefix5 b = prefix5 d → tailDelta a b = tailDelta c d → χ a b = χ c d)
    {a b c d : Vertex 5} (hab : a ≠ b) (hcd : c ≠ d)
    (h : key5 0 a b = key5 0 c d) : χ a b = χ c d := by
  have he := resolvePair_of_key_eq h
  have hp : prefix5 a = prefix5 b ↔ prefix5 c = prefix5 d := by
    rw [← resolvePair_same, ← resolvePair_same, he]
  by_cases h₁ : prefix5 a = prefix5 b
  · have h₂ := hp.mp h₁
    have hd := congrArg (fun z : ℕ × ℕ × Direction => z.2.2) he
    simp only [resolvePair, h₁, h₂, ↓reduceIte] at hd
    rw [hi a b hab h₁, hi c d hcd h₂]
    unfold baseColor
    change normal (tailDelta a b) = normal (tailDelta c d) at hd
    rw [hd]
  · have h₂ : prefix5 c ≠ prefix5 d := fun hh => h₁ (hp.mpr hh)
    rw [resolvePair_ordered h₁, resolvePair_ordered h₂] at he
    have h₃ := congrArg (fun z : ℕ × ℕ × Direction => z.1) he
    have h₄ := congrArg (fun z : ℕ × ℕ × Direction => z.2.1) he
    have h₅ := congrArg (fun z : ℕ × ℕ × Direction => z.2.2) he
    have h₆ : prefix5 (firstEnd a b) ≠ prefix5 (secondEnd a b) := by
      unfold firstEnd secondEnd
      split_ifs
      · exact h₁
      · exact Ne.symm h₁
    calc
      χ a b = χ (firstEnd a b) (secondEnd a b) := (colour_order hs _ _).symm
      _ = χ (firstEnd c d) (secondEnd c d) := ht _ _ _ _ h₆ h₃ h₄ h₅
      _ = χ c d := colour_order hs _ _

theorem internal_key_spec {a b : Vertex 5} {d : Direction}
    (h : key5 0 a b = .internal d) :
    prefix5 a = prefix5 b ∧ normal (tailDelta a b) = d := by
  have hh := congrArg resolveKey h
  rw [resolveKey_key5] at hh
  change resolvePair a b = (0,0,d) at hh
  have hp : prefix5 a = prefix5 b :=
    (resolvePair_same a b).mp (by rw [hh])
  have hd := congrArg (fun z : ℕ × ℕ × Direction => z.2.2) hh
  simp only [resolvePair, hp, ↓reduceIte] at hd
  exact ⟨hp, hd⟩

theorem baseColor_of_normal (g : ℕ) (i : Fin 13) (d : Direction)
    (h : normal d = baseDirs.getD i.val 0) : baseColor g d = baseBit g i.val := by
  unfold baseColor
  rw [h, baseDirs_index]
  simp only [i.isLt, ↓reduceIte]

theorem internal_key_witness : ∀ i : Fin 13, ∃ a b : Vertex 5,
    a ≠ b ∧ key5 0 a b = .internal (baseDirs.getD i.val 0) := by
  native_decide

/-- The profile extraction theorem only needs stability on distinct edges. -/
theorem local5_of_edges (g : ℕ) (χ : Vertex 5 → Vertex 5 → Bool)
    (hs : SymColor χ)
    (hk : ∀ a b c d, a ≠ b → c ≠ d → key5 0 a b = key5 0 c d → χ a b = χ c d)
    (hb : ∀ i : Fin 13, ∀ a b, a ≠ b →
      key5 0 a b = .internal (baseDirs.getD i.val 0) → χ a b = baseBit g i.val)
    (hn : ¬ HasMonoRect χ) :
    ∃ f : EdgeKey → Bool, Local5 g 0 f ∧
      ∀ s, horizontalProfile f s = sliceProfile χ s := by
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
  refine ⟨f, ⟨?_, ?_⟩, fun s => horizontalProfile_of_coloring hf s⟩
  · intro i
    obtain ⟨a,b,hab,hk'⟩ := internal_key_witness i
    rw [← hk', hf a b hab]
    exact hb i a b hab hk'
  · intro a b c d hr hm
    apply hn
    refine ⟨a,b,c,d,hr,?_⟩
    simpa only [Mono, color5, hf _ _ hr.1, hf _ _ hr.2.1, hf _ _ hr.2.2.1,
      hf _ _ hr.2.2.2.1, hf _ _ hr.2.2.2.2.1, hf _ _ hr.2.2.2.2.2.1] using hm

theorem local5_of_internal_uniform (g : ℕ) (χ : Vertex 5 → Vertex 5 → Bool)
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hi : ∀ a b, a ≠ b → prefix5 a = prefix5 b → χ a b = baseColor g (tailDelta a b))
    (ht : ∀ a b c d, prefix5 a ≠ prefix5 b → prefix5 a = prefix5 c →
      prefix5 b = prefix5 d → tailDelta a b = tailDelta c d → χ a b = χ c d) :
    ∃ f : EdgeKey → Bool, Local5 g 0 f ∧
      ∀ s, horizontalProfile f s = sliceProfile χ s := by
  apply local5_of_edges g χ hs _ _ hn
  · intro a b c d hab hcd h
    exact key0_edge_colour hs g hi ht hab hcd h
  · intro i a b hab h
    obtain ⟨hp,hd⟩ := internal_key_spec h
    exact (hi a b hab hp).trans (baseColor_of_normal g i _ hd)

end Graham
