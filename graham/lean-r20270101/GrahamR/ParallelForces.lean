import GrahamR.ParallelNormalize

namespace GrahamR.ParallelFinite
open Graham
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
attribute [local irreducible] axisSize

/-- A balance-preserving injection sends a monochromatic rectangle to one
    in the physical cube. Keeping the ambient dimension variable avoids
    reducing the very large selected dimension. -/
theorem image_mono {n : ℕ} (χ : Vertex n → Vertex n → Bool)
    (f : Vertex 6 → Vertex n) (hf : Function.Injective f)
    (hbal : ∀ a b c d, Balance a b c d → Balance (f a) (f b) (f c) (f d))
    (hm : HasMonoRect (fun a b => χ (f a) (f b))) : HasMonoRect χ := by
  obtain ⟨a,b,c,d,hr,hm⟩ := hm
  refine ⟨f a,f b,f c,f d,?_,?_⟩
  · exact ⟨hf.ne hr.1, hf.ne hr.2.1, hf.ne hr.2.2.1, hf.ne hr.2.2.2.1,
      hf.ne hr.2.2.2.2.1, hf.ne hr.2.2.2.2.2.1, hbal _ _ _ _ hr.2.2.2.2.2.2⟩
  · exact hm

/-- A finite certificate for the parallel-edge lemma yields a forcing dimension. -/
theorem forces_of_parallel (hu : Unsat formula) : Forces (axisSize 6 1) := by
  intro χ hs
  apply (monoPlane_iff_monoRect hs).mpr
  obtain ⟨f,hf,hbal,hal⟩ := select_axes 6 1 (X := Unit) (by decide)
    (fun _ a _ b => χ a b)
  have hs' : SymColor (fun a b => χ (f a) (f b)) := fun a b => hs _ _
  have ha' : ∀ a b c d, aligned a b c d → χ (f a) (f b) = χ (f c) (f d) :=
    fun a b c d h => hal () () a b c d h
  exact image_mono χ f hf hbal (parallel_of_unsat hu _ hs' ha')

theorem nstar_of_parallel (hu : Unsat formula) : Nstar ≤ axisSize 6 1 :=
  Nat.sInf_le (forces_of_parallel hu)

end GrahamR.ParallelFinite
