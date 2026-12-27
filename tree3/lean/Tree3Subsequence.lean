import Tree3SpineBound

/-! Order-preserving subsequences obtained by deleting marked terms. -/
namespace WeakTree3

theorem filter_card_add {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => ¬ P i)).card +
      (Finset.univ.filter P).card = n := by
  classical
  have hd : Disjoint (Finset.univ.filter (fun i : Fin n => ¬ P i))
      (Finset.univ.filter P) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hu : (Finset.univ.filter (fun i : Fin n => ¬ P i)) ∪
      (Finset.univ.filter P) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (em (P i)).symm
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]

/-- Delete the indices satisfying `P` from a sequence.  If at most `E`
terms are deleted, the kept indices shift by at most `E`. -/
theorem exists_kept_subsequence {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    ∃ (k : Nat) (f : Fin k → Fin n),
      StrictMono f ∧ (∀ i, ¬ P (f i)) ∧
      k + (Finset.univ.filter P).card = n ∧
      ∀ i, (f i).val ≤ i.val + (Finset.univ.filter P).card := by
  classical
  let K : Finset (Fin n) := Finset.univ.filter (fun i => ¬ P i)
  have hk : K.card + (Finset.univ.filter P).card = n := filter_card_add P
  let f : Fin K.card → Fin n := fun i => ((K.orderIsoOfFin rfl) i).val
  have hf : StrictMono f := fun i j hij => (K.orderIsoOfFin rfl).strictMono hij
  refine ⟨K.card, f, hf, ?_, hk, ?_⟩
  · intro i
    have hmem := ((K.orderIsoOfFin rfl) i).property
    exact (Finset.mem_filter.mp hmem).2
  · intro i
    have h := strictMono_val_bound f hf i
    have hk' : n - K.card = (Finset.univ.filter P).card := by omega
    omega

end WeakTree3
