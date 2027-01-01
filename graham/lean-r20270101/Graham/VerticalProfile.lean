import Graham.MaskedExtraction

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def verticalLeft (i : Fin 27) (s : Bool) : Vertex 5 :=
  layerVertex5 (minusTail (tailDirs.getD i.val 0)) s false

def verticalRight (i : Fin 27) (s : Bool) : Vertex 5 :=
  layerVertex5 (plusTail (tailDirs.getD i.val 0)) s true

def verticalProfile (χ : Vertex 5 → Vertex 5 → Bool) (s : Bool) (i : Fin 27) : Bool :=
  χ (verticalLeft i s) (verticalRight i s)

theorem vertical_distinct : ∀ i s, verticalLeft i s ≠ verticalRight i s := by
  native_decide

theorem vertical_key : ∀ i s,
    key5 0 (verticalLeft i s) (verticalRight i s) =
      .slice (tailDirs.getD i.val 0) s := by
  native_decide

def ValidSliceKey : EdgeKey → Prop
  | .slice d _ => dirIndex d < 27 ∧ tailDirs.getD (dirIndex d) 0 = d
  | _ => True

instance validSliceKeyDecidable (k : EdgeKey) : Decidable (ValidSliceKey k) := by
  cases k <;> unfold ValidSliceKey <;> infer_instance

theorem key5_valid_slice : ∀ a b : Vertex 5, ValidSliceKey (key5 0 a b) := by
  native_decide

def VerticalAgreement (m : ℕ) (χ : Vertex 5 → Vertex 5 → Bool) : Prop :=
  ∀ i : Fin 27, m.testBit i.val = true →
    verticalProfile χ false i = verticalProfile χ true i

/-- Agreement of the two actual vertical profiles is enough to merge the
    corresponding slice keys. -/
theorem masked_colour_of_vertical {m : ℕ} {χ : Vertex 5 → Vertex 5 → Bool}
    (hk : ∀ a b c d, a ≠ b → c ≠ d → key5 0 a b = key5 0 c d → χ a b = χ c d)
    (hv : VerticalAgreement m χ) :
    ∀ a b c d, a ≠ b → c ≠ d → key5 m a b = key5 m c d → χ a b = χ c d := by
  intro a b c d hab hcd h
  apply key_mask_colour hk _ hab hcd h
  intro x y z w e s t hxy hzw he h1 h2
  have he' : dirIndex e < 27 ∧ tailDirs.getD (dirIndex e) 0 = e := by
    have hh := key5_valid_slice x y
    rwa [h1] at hh
  let i : Fin 27 := ⟨dirIndex e, he'.1⟩
  have hi : m.testBit i.val = true := he
  have hkey (u : Bool) :
      key5 0 (verticalLeft i u) (verticalRight i u) = .slice e u := by
    rw [vertical_key]
    change EdgeKey.slice (tailDirs.getD (dirIndex e) 0) u = .slice e u
    rw [he'.2]
  have ha : χ x y = verticalProfile χ s i :=
    hk _ _ _ _ hxy (vertical_distinct i s) (h1.trans (hkey s).symm)
  have hb : χ z w = verticalProfile χ t i :=
    hk _ _ _ _ hzw (vertical_distinct i t) (h2.trans (hkey t).symm)
  rw [ha, hb]
  have hh := hv i hi
  cases s <;> cases t
  · rfl
  · exact hh
  · exact hh.symm
  · rfl

theorem local5_of_vertical (g m : ℕ) (χ : Vertex 5 → Vertex 5 → Bool)
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hi : ∀ a b, a ≠ b → prefix5 a = prefix5 b → χ a b = baseColor g (tailDelta a b))
    (ht : ∀ a b c d, prefix5 a ≠ prefix5 b → prefix5 a = prefix5 c →
      prefix5 b = prefix5 d → tailDelta a b = tailDelta c d → χ a b = χ c d)
    (hv : VerticalAgreement m χ) :
    ∃ f : EdgeKey → Bool, Local5 g m f ∧
      ∀ s, horizontalProfile f s = sliceProfile χ s := by
  apply local5_of_masked_edges g m χ _ _ hn
  · exact masked_colour_of_vertical
      (fun a b c d hab hcd h => key0_edge_colour hs g hi ht hab hcd h) hv
  · intro i a b hab h
    obtain ⟨hp,hd⟩ := internal_key_spec (key5_internal_unmask h)
    exact (hi a b hab hp).trans (baseColor_of_normal g i _ hd)

end Graham
