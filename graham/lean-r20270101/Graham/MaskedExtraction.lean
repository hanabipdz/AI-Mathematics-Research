import Graham.EdgeExtraction
import Graham.MaskTransport

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem mergeKey_eq_cases {m : ℕ} {k l : EdgeKey}
    (h : mergeKey m k = mergeKey m l) :
    k = l ∨ ∃ d s t, maskHas m d = true ∧ k = .slice d s ∧ l = .slice d t := by
  cases k <;> cases l
  all_goals try { exact Or.inl (by simpa only [mergeKey] using h) }
  all_goals try { simp [mergeKey] at h }
  case slice.slice d s e t =>
    have he : d = e := by
      have hh := h
      simp only [mergeKey, EdgeKey.slice.injEq] at hh
      exact hh.1
    subst e
    by_cases hm : maskHas m d = true
    · exact Or.inr ⟨d,s,t,hm,rfl,rfl⟩
    · left
      have hm' := Bool.eq_false_iff.mpr hm
      simpa only [mergeKey, hm', Bool.false_eq_true, ↓reduceIte] using h

theorem key5_internal_mask {m : ℕ} {a b : Vertex 5} {d : Direction}
    (h : key5 0 a b = .internal d) : key5 m a b = .internal d := by
  have hp := internal_key_spec h
  unfold key5
  dsimp only
  rw [hp.1]
  simp only [le_refl, ↓reduceIte, orientedKey]
  change EdgeKey.internal (normal (tailDelta a b)) = .internal d
  rw [hp.2]

theorem internal_key_witness_mask (m : ℕ) (i : Fin 13) :
    ∃ a b : Vertex 5, a ≠ b ∧ key5 m a b = .internal (baseDirs.getD i.val 0) := by
  obtain ⟨a,b,hab,h⟩ := internal_key_witness i
  exact ⟨a,b,hab,key5_internal_mask h⟩

/-- A colouring respecting masked edge keys yields the local certificate. -/
theorem local5_of_masked_edges (g m : ℕ) (χ : Vertex 5 → Vertex 5 → Bool)
    (hk : ∀ a b c d, a ≠ b → c ≠ d → key5 m a b = key5 m c d → χ a b = χ c d)
    (hb : ∀ i : Fin 13, ∀ a b, a ≠ b →
      key5 m a b = .internal (baseDirs.getD i.val 0) → χ a b = baseBit g i.val)
    (hn : ¬ HasMonoRect χ) :
    ∃ f : EdgeKey → Bool, Local5 g m f ∧
      ∀ s, horizontalProfile f s = sliceProfile χ s := by
  classical
  let f : EdgeKey → Bool := fun k =>
    if h : ∃ a b, a ≠ b ∧ key5 m a b = k then
      χ (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    else false
  have hf : ∀ a b, a ≠ b → f (key5 m a b) = χ a b := by
    intro a b hab
    have h : ∃ x y, x ≠ y ∧ key5 m x y = key5 m a b := ⟨a,b,hab,rfl⟩
    dsimp only [f]
    rw [dif_pos h]
    have hh := Classical.choose_spec (Classical.choose_spec h)
    exact hk _ _ _ _ hh.1 hab hh.2
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨a,b,hab,h⟩ := internal_key_witness_mask m i
    rw [← h, hf a b hab]
    exact hb i a b hab h
  · intro a b c d hr hm
    apply hn
    refine ⟨a,b,c,d,hr,?_⟩
    simpa only [Mono, color5, hf _ _ hr.1, hf _ _ hr.2.1, hf _ _ hr.2.2.1,
      hf _ _ hr.2.2.2.1, hf _ _ hr.2.2.2.2.1, hf _ _ hr.2.2.2.2.2.1] using hm
  · exact fun s => horizontalProfile_of_coloring hf s


theorem key5_internal_unmask {m : ℕ} {a b : Vertex 5} {d : Direction}
    (h : key5 m a b = .internal d) : key5 0 a b = .internal d := by
  have hh : mergeKey m (key5 0 a b) = mergeKey m (.internal d) := by
    change mergeKey m (key5 0 a b) = .internal d
    rw [mergeKey_key5]
    exact h
  rcases mergeKey_eq_cases hh with he|⟨e,s,t,hm,he,he'⟩
  · exact he
  · exact (EdgeKey.noConfusion he')

/-- Equality of unmasked edge keys and agreement on merged slices suffice
    for equality of the masked edge colours. -/
theorem key_mask_colour {m : ℕ} {χ : Vertex 5 → Vertex 5 → Bool}
    (hk : ∀ a b c d, a ≠ b → c ≠ d → key5 0 a b = key5 0 c d → χ a b = χ c d)
    (hm : ∀ a b c d e s t, a ≠ b → c ≠ d → maskHas m e = true →
      key5 0 a b = .slice e s → key5 0 c d = .slice e t → χ a b = χ c d)
    {a b c d : Vertex 5} (hab : a ≠ b) (hcd : c ≠ d)
    (h : key5 m a b = key5 m c d) : χ a b = χ c d := by
  have hh : mergeKey m (key5 0 a b) = mergeKey m (key5 0 c d) := by
    simpa only [mergeKey_key5] using h
  rcases mergeKey_eq_cases hh with he|⟨e,s,t,he,ha,hc⟩
  · exact hk _ _ _ _ hab hcd he
  · exact hm _ _ _ _ _ _ _ hab hcd he ha hc

theorem local5_of_masked_uniform (g m : ℕ) (χ : Vertex 5 → Vertex 5 → Bool)
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hi : ∀ a b, a ≠ b → prefix5 a = prefix5 b → χ a b = baseColor g (tailDelta a b))
    (ht : ∀ a b c d, prefix5 a ≠ prefix5 b → prefix5 a = prefix5 c →
      prefix5 b = prefix5 d → tailDelta a b = tailDelta c d → χ a b = χ c d)
    (hm : ∀ a b c d e s t, a ≠ b → c ≠ d → maskHas m e = true →
      key5 0 a b = .slice e s → key5 0 c d = .slice e t → χ a b = χ c d) :
    ∃ f : EdgeKey → Bool, Local5 g m f ∧
      ∀ s, horizontalProfile f s = sliceProfile χ s := by
  apply local5_of_masked_edges g m χ _ _ hn
  · intro a b c d hab hcd h
    exact key_mask_colour
      (fun a b c d hab hcd h => key0_edge_colour hs g hi ht hab hcd h) hm hab hcd h
  · intro i a b hab h
    obtain ⟨hp,hd⟩ := internal_key_spec (key5_internal_unmask h)
    exact (hi a b hab hp).trans (baseColor_of_normal g i _ hd)

end Graham
