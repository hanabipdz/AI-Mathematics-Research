import GrahamR.ParallelFinite
import GrahamR.ParallelWitnessData

namespace GrahamR.ParallelFinite
open Graham
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def vertexNum (n : ℕ) : Vertex 6 := fun i => n.testBit (5-i.val)

instance (a b c d : Vertex 6) : Decidable (Rect a b c d) := by
  unfold Rect
  infer_instance

def witnessRect (w : ℕ × ℕ × ℕ × ℕ) : Prop :=
  Rect (vertexNum w.1) (vertexNum w.2.1) (vertexNum w.2.2.1) (vertexNum w.2.2.2)

instance (w : ℕ × ℕ × ℕ × ℕ) : Decidable (witnessRect w) := by
  unfold witnessRect
  infer_instance

theorem witnesses_valid : ∀ w ∈ witnesses, witnessRect w := by native_decide

theorem witnesses_codes :
    witnesses.map (fun w => clauseIds (vertexNum w.1) (vertexNum w.2.1)
      (vertexNum w.2.2.1) (vertexNum w.2.2.2)) = codes := by native_decide

theorem codes_realized {ns : List ℕ} (hn : ns ∈ codes) :
    ∃ a b c d : Vertex 6, Rect a b c d ∧ clauseIds a b c d = ns := by
  rw [← witnesses_codes] at hn
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hn
  exact ⟨_,_,_,_,witnesses_valid w hw,he⟩

def first3 (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩

/-- The checked finite formula excludes every normalized parallel colouring. -/
theorem fixed_parallel (hu : Unsat formula)
    (χ : Vertex 6 → Vertex 6 → Bool) (hs : SymColor χ)
    (ha : ∀ a b c d, aligned a b c d → χ a b = χ c d)
    (hz : ∀ i : Fin 3, χ (fun _ => false) (axis (first3 i)) = false) :
    HasMonoRect χ := by
  classical
  by_contra hn
  let σ : ℕ → Bool := fun n =>
    if h : ∃ a b, edgeId a b = n then χ h.choose h.choose_spec.choose else false
  have hσ (a b : Vertex 6) : σ (edgeId a b) = χ a b := by
    have hex : ∃ c d, edgeId c d = edgeId a b := ⟨a,b,rfl⟩
    dsimp only [σ]
    rw [dif_pos hex]
    rcases edgeId_aligned _ _ _ _ hex.choose_spec.choose_spec with hh|hh
    · exact ha _ _ _ _ hh
    · exact (ha _ _ _ _ hh).trans (hs _ _)
  have hcol (a b c d : Vertex 6) (hr : Rect a b c d) (v : Bool) :
      ∃ n ∈ clauseIds a b c d, σ n = v := by
    by_contra hh
    have h (x y : Vertex 6) (hm : edgeId x y ∈ clauseIds a b c d) :
        χ x y = !v := by
      have he : σ (edgeId x y) ≠ v := fun he => hh ⟨_,hm,he⟩
      rw [hσ] at he
      cases v <;> cases hx : χ x y <;> simp_all
    have hm : ∀ n, n ∈ [edgeId a b, edgeId a c, edgeId a d,
        edgeId b c, edgeId b d, edgeId c d] → n ∈ clauseIds a b c d := by
      intro n hn
      simpa only [clauseIds, List.mem_mergeSort, List.mem_dedup] using hn
    apply hn
    refine ⟨a,b,c,d,hr,?_⟩
    unfold Mono
    have h₁ := h a b (hm _ (by simp))
    have h₂ := h a c (hm _ (by simp))
    have h₃ := h a d (hm _ (by simp))
    have h₄ := h b c (hm _ (by simp))
    have h₅ := h b d (hm _ (by simp))
    have h₆ := h c d (hm _ (by simp))
    exact ⟨h₁.trans h₂.symm,h₁.trans h₃.symm,h₁.trans h₄.symm,
      h₁.trans h₅.symm,h₁.trans h₆.symm⟩
  have hz' (i : Fin 3) : σ (edgeId (fun _ => false) (axis (first3 i))) = false :=
    (hσ _ _).trans (hz i)
  have h122 : σ 122 = false := by
    have he : edgeId (fun _ => false) (axis (first3 0)) = 122 := by decide
    simpa only [he] using hz' 0
  have h284 : σ 284 = false := by
    have he : edgeId (fun _ => false) (axis (first3 1)) = 284 := by decide
    simpa only [he] using hz' 1
  have h338 : σ 338 = false := by
    have he : edgeId (fun _ => false) (axis (first3 2)) = 338 := by decide
    simpa only [he] using hz' 2
  apply hu σ
  intro cl hcl
  rcases List.mem_append.mp hcl with hcl|hcl
  · obtain ⟨ns,hns,hcl⟩ := List.mem_flatMap.mp hcl
    obtain ⟨a,b,c,d,hr,he⟩ := codes_realized hns
    subst ns
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with hcl|hcl
    · subst cl
      obtain ⟨n,hn,he⟩ := hcol a b c d hr true
      exact ⟨(n,true),List.mem_map.mpr ⟨n,hn,rfl⟩,he⟩
    · subst cl
      obtain ⟨n,hn,he⟩ := hcol a b c d hr false
      exact ⟨(n,false),List.mem_map.mpr ⟨n,hn,rfl⟩,he⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with hcl|hcl|hcl
    · subst cl; exact ⟨(122,false),by simp,h122⟩
    · subst cl; exact ⟨(284,false),by simp,h284⟩
    · subst cl; exact ⟨(338,false),by simp,h338⟩

end GrahamR.ParallelFinite
