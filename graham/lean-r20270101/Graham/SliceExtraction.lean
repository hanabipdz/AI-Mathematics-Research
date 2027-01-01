import Graham.ProfileExtraction
import Graham.Profiles

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

def layerVertex5 (u : Tail) (h s : Bool) : Vertex 5 := Fin.snoc (Fin.snoc u h) s

theorem layerVertex5_key (m : ℕ) (u v : Tail) (s : Bool) :
    key5 m (layerVertex5 u false s) (layerVertex5 v true s) =
      .horizontal (diff u v) s := by
  have ht (w : Tail) (a b : Bool) :
      tailOf (by decide : 3 ≤ 5) (layerVertex5 w a b) = w := by
    funext i
    fin_cases i <;> rfl
  have hp (w : Tail) (a b : Bool) :
      prefix5 (layerVertex5 w a b) = (if a then 1 else 0) + (if b then 2 else 0) := by
    cases a <;> cases b <;> rfl
  cases s <;> simp [key5, orientedKey, hp, ht]

theorem layerVertex5_distinct (u v : Tail) (s : Bool) :
    layerVertex5 u false s ≠ layerVertex5 v true s := by
  intro h
  have hh := congrFun h 3
  exact Bool.noConfusion hh

theorem directions_canonical : ∀ i : Fin 27,
    diff (minusTail (tailDirs.getD i.val 0)) (plusTail (tailDirs.getD i.val 0)) =
      tailDirs.getD i.val 0 := by
  native_decide

def sliceProfile (χ : Vertex 5 → Vertex 5 → Bool) (s : Bool) : Profile :=
  fun i => χ (layerVertex5 (minusTail (tailDirs.getD i.val 0)) false s)
    (layerVertex5 (plusTail (tailDirs.getD i.val 0)) true s)

theorem horizontalProfile_of_coloring {m : ℕ} {f : EdgeKey → Bool}
    {χ : Vertex 5 → Vertex 5 → Bool}
    (hf : ∀ a b, a ≠ b → f (key5 m a b) = χ a b) (s : Bool) :
    horizontalProfile f s = sliceProfile χ s := by
  funext i
  have h := hf
    (layerVertex5 (minusTail (tailDirs.getD i.val 0)) false s)
    (layerVertex5 (plusTail (tailDirs.getD i.val 0)) true s)
    (layerVertex5_distinct _ _ _)
  simpa only [horizontalProfile, sliceProfile, layerVertex5_key, directions_canonical] using h

/-- A colouring with stable keys yields a local certificate with its actual profiles. -/
theorem local5_with_profiles (g m : ℕ) (χ : Vertex 5 → Vertex 5 → Bool)
    (hs : SymColor χ)
    (hk : ∀ a b c d, key5 m a b = key5 m c d → χ a b = χ c d)
    (hb : ∀ i : Fin 13, ∀ a b, key5 m a b =
      .internal (baseDirs.getD i.val 0) → χ a b = baseBit g i.val)
    (hr : ¬ HasMonoRect χ) :
    ∃ f : EdgeKey → Bool, Local5 g m f ∧
      ∀ s, horizontalProfile f s = sliceProfile χ s := by
  obtain ⟨f,hf,he⟩ := local5_of_coloring g m χ hs hk hb hr
  exact ⟨f,hf,fun s => horizontalProfile_of_coloring he s⟩

end Graham
