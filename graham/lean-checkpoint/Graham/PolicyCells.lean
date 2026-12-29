import Graham.PolicyReady
import Graham.TagAudit

set_option maxRecDepth 100000
set_option maxHeartbeats 400000
namespace Graham

/-- A nonexceptional cell with its geometric tag and chosen policy entry. -/
structure PolicyCell where
  tag : Fin 72
  left : RawBase
  right : RawBase
  mode : Mode
  left_mem : left ∈ rawBases
  right_mem : right ∈ rawBases
  entry : (left.code,right.code,mode) ∈ policy

def PolicyCell.group (c : PolicyCell) : ↥selectedGroups := by
  classical
  refine ⟨(c.tag,groupKey c.mode c.left.code c.right.code), ?_⟩
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(c.left.code,c.right.code,c.mode), c.entry, rfl⟩)

theorem raw_code_injective {a b : RawBase} (ha : a ∈ rawBases)
    (hb : b ∈ rawBases) (he : a.code = b.code) : a = b := by
  have hn : (rawBases.map RawBase.code).Nodup := by native_decide
  exact List.inj_on_of_nodup_map hn ha hb he

theorem groupKey_mode {m n : Mode} {a b c d : ℕ}
    (h : groupKey m a b = groupKey n c d) : m = n := by
  cases m <;> cases n <;> simp_all [groupKey]

/-- Single-table modes deliberately forget the other table. -/
theorem PolicyCell.same_group {c d : PolicyCell} (h : c.group = d.group) :
    c.tag = d.tag ∧ c.mode = d.mode ∧
      (match c.mode with
      | .AB => c.left = d.left ∧ c.right = d.right
      | .A => c.left = d.left
      | .B => c.right = d.right) := by
  have ht : c.tag = d.tag := congrArg (fun q : ↥selectedGroups => q.val.1) h
  have hk : groupKey c.mode c.left.code c.right.code =
      groupKey d.mode d.left.code d.right.code :=
    congrArg (fun q : ↥selectedGroups => q.val.2) h
  have hm := groupKey_mode hk
  refine ⟨ht,hm,?_⟩
  cases hc : c.mode <;> have hd : d.mode = _ := hm.symm <;>
    simp only [hc] at hd <;>
    simp only [hc, hd, groupKey, Prod.mk.injEq, true_and] at hk ⊢
  · exact raw_code_injective c.left_mem d.left_mem hk.1
  · exact raw_code_injective c.right_mem d.right_mem hk
  · exact ⟨raw_code_injective c.left_mem d.left_mem hk.1,
      raw_code_injective c.right_mem d.right_mem hk.2⟩

end Graham
