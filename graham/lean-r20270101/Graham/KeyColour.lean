import Graham.KeyResolution

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def firstEnd (a b : Vertex 5) : Vertex 5 :=
  if prefix5 a ≤ prefix5 b then a else b

def secondEnd (a b : Vertex 5) : Vertex 5 :=
  if prefix5 a ≤ prefix5 b then b else a

def tailDelta (a b : Vertex 5) : Direction :=
  diff (tailOf (by decide : 3 ≤ 5) a) (tailOf (by decide : 3 ≤ 5) b)

theorem resolvePair_same (a b : Vertex 5) :
    (resolvePair a b).1 = (resolvePair a b).2.1 ↔ prefix5 a = prefix5 b := by
  unfold resolvePair
  dsimp only
  split_ifs <;> simp_all <;> omega

theorem resolvePair_ordered {a b : Vertex 5} (h : prefix5 a ≠ prefix5 b) :
    resolvePair a b = (prefix5 (firstEnd a b), prefix5 (secondEnd a b),
      tailDelta (firstEnd a b) (secondEnd a b)) := by
  unfold resolvePair firstEnd secondEnd tailDelta
  dsimp only
  by_cases hh : prefix5 a ≤ prefix5 b <;> simp [h, hh]

theorem colour_order {χ : Vertex 5 → Vertex 5 → Bool} (hs : SymColor χ)
    (a b : Vertex 5) : χ (firstEnd a b) (secondEnd a b) = χ a b := by
  unfold firstEnd secondEnd
  split_ifs
  · rfl
  · exact hs _ _

/-- Equal keys give equal colours if internal edges use one base code and
    cross-prefix edges are stable under equal oriented tail differences. -/
theorem key0_colour {χ : Vertex 5 → Vertex 5 → Bool} (hs : SymColor χ) (g : ℕ)
    (hi : ∀ a b, prefix5 a = prefix5 b → χ a b = baseColor g (tailDelta a b))
    (ht : ∀ a b c d, prefix5 a = prefix5 c → prefix5 b = prefix5 d →
      tailDelta a b = tailDelta c d → χ a b = χ c d)
    {a b c d : Vertex 5} (h : key5 0 a b = key5 0 c d) : χ a b = χ c d := by
  have he := resolvePair_of_key_eq h
  have hp : prefix5 a = prefix5 b ↔ prefix5 c = prefix5 d := by
    rw [← resolvePair_same, ← resolvePair_same, he]
  by_cases hab : prefix5 a = prefix5 b
  · have hcd := hp.mp hab
    have hd := congrArg (fun z : ℕ × ℕ × Direction => z.2.2) he
    simp only [resolvePair, hab, hcd, ↓reduceIte] at hd
    rw [hi a b hab, hi c d hcd]
    unfold baseColor
    change normal (tailDelta a b) = normal (tailDelta c d) at hd
    rw [hd]
  · have hcd : prefix5 c ≠ prefix5 d := fun hh => hab (hp.mpr hh)
    rw [resolvePair_ordered hab, resolvePair_ordered hcd] at he
    have h₁ := congrArg (fun z : ℕ × ℕ × Direction => z.1) he
    have h₂ := congrArg (fun z : ℕ × ℕ × Direction => z.2.1) he
    have h₃ := congrArg (fun z : ℕ × ℕ × Direction => z.2.2) he
    calc
      χ a b = χ (firstEnd a b) (secondEnd a b) := (colour_order hs _ _).symm
      _ = χ (firstEnd c d) (secondEnd c d) := ht _ _ _ _ h₁ h₂ h₃
      _ = χ c d := colour_order hs _ _

end Graham
