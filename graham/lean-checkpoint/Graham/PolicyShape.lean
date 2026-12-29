import Graham.CountingBase

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Graham

def policyRow (a : ℕ) : List (ℕ × ℕ × Mode) :=
  policy.filter fun q => q.1 == a

def policyRowKeys (a : ℕ) : List ℕ := (policyRow a).map fun q => q.2.1

theorem policyRowKeys_nodup : ∀ a ∈ rawBases, (policyRowKeys a.code).Nodup := by
  have h : rawBases.all (fun a => decide (policyRowKeys a.code).Nodup) = true := by
    native_decide
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

theorem policy_mode_unique {a b : ℕ} {m n : Mode}
    (ha : ∃ x ∈ rawBases, x.code = a)
    (hm : (a,b,m) ∈ policy) (hn : (a,b,n) ∈ policy) : m = n := by
  obtain ⟨x,hx,hxa⟩ := ha
  have hd : ((policyRow a).map fun q => q.2.1).Nodup := by
    simpa [policyRowKeys, hxa] using policyRowKeys_nodup x hx
  have hm' : (a,b,m) ∈ policyRow a := List.mem_filter.mpr ⟨hm, by simp⟩
  have hn' : (a,b,n) ∈ policyRow a := List.mem_filter.mpr ⟨hn, by simp⟩
  have he : (a,b,m) = (a,b,n) := List.inj_on_of_nodup_map hd hm' hn' rfl
  exact congrArg (fun q : ℕ × ℕ × Mode => q.2.2) he

end Graham
