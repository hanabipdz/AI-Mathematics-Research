import Graham.RUP

namespace Graham

def subCNF (f : CNF) (indices : List ℕ) : CNF :=
  indices.map (fun i => f.getD i [])

theorem sat_subCNF {σ : ℕ → Bool} {f : CNF} {indices : List ℕ}
    (hi : ∀ i ∈ indices, i < f.length) (hs : Sat σ f) : Sat σ (subCNF f indices) := by
  intro c hc
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hc
  have hil := hi i hi'
  rw [List.getD_eq_getElem _ _ hil]
  exact hs _ (List.getElem_mem hil)

theorem noDouble_of_sub_replay {b : BaseData} {c : Cover} {j fuel : ℕ}
    (hc : Corresponds b) (indices : List ℕ) (trace : List Clause)
    (hi : ∀ i ∈ indices, i < (augmented b c j).length)
    (hr : replay fuel (subCNF (augmented b c j) indices) trace = true) : NoDouble b c j := by
  intro f hf h0 h1 ha hb
  obtain ⟨σ,hσ⟩ := augmented_realized hc f hf h0 h1 ha hb
  exact replay_sound hr σ (sat_subCNF hi hσ)

end Graham
