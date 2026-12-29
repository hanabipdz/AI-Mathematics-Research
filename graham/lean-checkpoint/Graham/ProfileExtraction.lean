import Graham.Profiles

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Graham

def layerVertex (u : Tail) (s : Bool) : Vertex 4 := Fin.snoc u s

theorem layerVertex_eta (a : Vertex 4) :
    layerVertex (tailOf (by decide : 3 ≤ 4) a) (a 3) = a := by
  funext i
  fin_cases i <;> rfl

theorem layerVertex_tail (u : Tail) (s : Bool) :
    tailOf (by decide : 3 ≤ 4) (layerVertex u s) = u := by
  funext i
  fin_cases i <;> rfl

def minusTail (d : Direction) : Tail := fun i => decide (d i < 0)
def plusTail (d : Direction) : Tail := fun i => decide (0 < d i)

theorem diff_canonical : ∀ u v : Tail,
    diff (minusTail (diff u v)) (plusTail (diff u v)) = diff u v := by
  native_decide

theorem index_canonical : ∀ u v : Tail,
    dirIndex (diff u v) < 27 ∧
      tailDirs.getD (dirIndex (diff u v)) 0 = diff u v := by
  native_decide

def extractedProfile {V : Type*} (χ : V → V → Bool) (f : Vertex 4 → V) :
    Profile := fun i =>
  let d := tailDirs.getD i.val 0
  χ (f (layerVertex (minusTail d) false)) (f (layerVertex (plusTail d) true))

/-- Stable cross-layer colours determine the profile on every tail difference. -/
theorem extractedProfile_at {V : Type*} (χ : V → V → Bool) (f : Vertex 4 → V)
    (h : ∀ u v u' v' : Tail, diff u v = diff u' v' →
      χ (f (layerVertex u false)) (f (layerVertex v true)) =
        χ (f (layerVertex u' false)) (f (layerVertex v' true)))
    (u v : Tail) :
    profileBit (extractedProfile χ f) (diff u v) =
      χ (f (layerVertex u false)) (f (layerVertex v true)) := by
  have hi := index_canonical u v
  simp only [profileBit, hi.1, dite_true, extractedProfile, hi.2]
  exact h _ _ _ _ (diff_canonical u v)

theorem color4_extracted {V : Type*} (g : ℕ) (χ : V → V → Bool)
    (f : Vertex 4 → V) (hs : SymColor χ)
    (hb : ∀ a b : Vertex 4, a 3 = b 3 → a ≠ b →
      χ (f a) (f b) = baseColor g
        (diff (tailOf (by decide : 3 ≤ 4) a) (tailOf (by decide : 3 ≤ 4) b)))
    (hc : ∀ u v u' v' : Tail, diff u v = diff u' v' →
      χ (f (layerVertex u false)) (f (layerVertex v true)) =
        χ (f (layerVertex u' false)) (f (layerVertex v' true)))
    (a b : Vertex 4) (hab : a ≠ b) :
    color4 g (extractedProfile χ f) a b = χ (f a) (f b) := by
  unfold color4
  by_cases he : a 3 = b 3
  · simp only [he, ↓reduceIte]
    exact (hb a b he hab).symm
  · simp only [he, ↓reduceIte]
    have ha := layerVertex_eta a
    have hb' := layerVertex_eta b
    cases h₁ : a 3 <;> cases h₂ : b 3
    · exact (he (h₁.trans h₂.symm)).elim
    · simp only [h₁] at ha
      simp only [h₂] at hb'
      simp only [↓reduceIte]
      rw [extractedProfile_at χ f hc, ha, hb']
    · simp only [h₁] at ha
      simp only [h₂] at hb'
      simp only [Bool.true_eq_false, ↓reduceIte]
      rw [extractedProfile_at χ f hc, hb', ha, hs]
    · exact (he (h₁.trans h₂.symm)).elim

theorem goodProfile_extracted {n : ℕ} (g : ℕ) (χ : Vertex n → Vertex n → Bool)
    (f : Vertex 4 → Vertex n) (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hr : ∀ a b c d, Rect a b c d → Rect (f a) (f b) (f c) (f d))
    (hb : ∀ a b : Vertex 4, a 3 = b 3 → a ≠ b →
      χ (f a) (f b) = baseColor g
        (diff (tailOf (by decide : 3 ≤ 4) a) (tailOf (by decide : 3 ≤ 4) b)))
    (hc : ∀ u v u' v' : Tail, diff u v = diff u' v' →
      χ (f (layerVertex u false)) (f (layerVertex v true)) =
        χ (f (layerVertex u' false)) (f (layerVertex v' true))) :
    GoodProfile g (extractedProfile χ f) := by
  intro a b c d hrect hmono
  have hab := color4_extracted g χ f hs hb hc
  apply hn
  refine ⟨f a, f b, f c, f d, hr _ _ _ _ hrect, ?_⟩
  simpa only [Mono, hab _ _ hrect.1, hab _ _ hrect.2.1, hab _ _ hrect.2.2.1,
    hab _ _ hrect.2.2.2.1, hab _ _ hrect.2.2.2.2.1, hab _ _ hrect.2.2.2.2.2.1] using hmono

end Graham
