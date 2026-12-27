import Tree3Brooms

/-! A controlled sequence of brooms is a sequence of pairs. After the
first pair, the remaining pairs lie in finitely many decreasing chains. -/
namespace WeakTree3

theorem firstBound_f021 : FirstBound (.fork 0 2 1) := by
  classical
  intro len seq hb hl h0
  by_cases h2 : 2 ≤ len
  swap
  · unfold TargetBound
    omega
  let k : Fin len := ⟨1,by omega⟩
  let f : Fin (len-2) → Fin len := fun i => ⟨i.val+2,by have := i.isLt; omega⟩
  have hno (i : Fin len) (hi : 0 < i.val) :
      ¬ Embeds (Shape.fork 0 2 1).tree (seq i) := by
    intro he
    apply hb.2 ⟨0,hl⟩ i (by change 0 < i.val; exact hi)
    simpa only [h0] using he
  let P (i : Fin (len-2)) : RootedTree.BroomPartition (seq (f i)) :=
    (seq (f i)).broomPartitionOfNoF021 (hno _ (by change 0 < i.val+2; omega))
  let P0 : RootedTree.BroomPartition (seq k) :=
    (seq k).broomPartitionOfNoF021 (hno k (by change 0 < 1; omega))
  let p0 : ForkCode := ⟨P0.C.card,P0.L.card,0⟩
  let p : Fin (len-2) → ForkCode := fun i => ⟨(P i).C.card,(P i).L.card,0⟩
  have hcost (i : Fin (len-2)) : (p i).cost = (seq (f i)).n+1 := by
    have hh := (P i).size_eq
    change 1+(P i).C.card+(P i).L.card+0 = (seq (f i)).n+1
    omega
  have h0cost : p0.h+p0.a ≤ 5 := by
    have hh := P0.size_eq
    have hn := hb.1 k
    change (seq k).n ≤ 1+4 at hn
    change P0.C.card+P0.L.card ≤ 5
    omega
  have href (i j : Fin (len-2)) (h : (p i).le (p j)) :
      Embeds (seq (f i)) (seq (f j)) := by
    exact (P i).embeds_of_counts (P j) h.1 h.2.1
  have href0 (i : Fin (len-2)) (h : p0.le (p i)) :
      Embeds (seq k) (seq (f i)) :=
    P0.embeds_of_counts (P i) h.1 h.2.1
  have hstrip (i : Fin (len-2)) : (p i).h < p0.h ∨ (p i).a < p0.a := by
    by_contra hn
    have he : p0.le (p i) := ⟨by omega,by omega,by change 0 ≤ 0; omega⟩
    exact hb.2 k (f i) (by change 1 < i.val+2; omega) (href0 i he)
  let ps := List.ofFn p
  have hf : ForkCode.Fits 7 ps := by
    apply ForkCode.fits_ofFn
    intro i
    have hh := hb.1 (f i)
    change (seq (f i)).n ≤ i.val+2+4 at hh
    rw [hcost]
    omega
  have hbad : ForkCode.TupleBad ps := by
    apply List.pairwise_ofFn.mpr
    intro i j hij he
    exact hb.2 (f i) (f j) (by
      change i.val+2 < j.val+2
      have hh : i.val < j.val := hij
      omega) (href i j he)
  let label : ForkCode → Nat := fun q => if q.h < p0.h then q.h else p0.h+q.a
  let level : ForkCode → Nat := fun q => if q.h < p0.h then q.a else q.h
  have hlabel : ∀ q ∈ ps, label q < 5 := by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    have hh := hstrip i
    simp only [label]
    split_ifs <;> omega
  have hlevel : ∀ q ∈ ps, label q+level q ≤ q.cost+5 := by
    intro q _
    have hh := h0cost
    simp only [label,level,ForkCode.cost]
    split_ifs <;> omega
  have hreflect : ∀ q ∈ ps, ∀ r ∈ ps,
      label q=label r → level q≤level r → q.le r := by
    intro q hq r hr he hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    change (p i).h ≤ (p j).h ∧ (p i).a ≤ (p j).a ∧ (p i).b ≤ (p j).b
    have hi : (p i).b = 0 := rfl
    have hj : (p j).b = 0 := rfl
    simp only [label,level] at he hl
    split_ifs at he hl <;> omega
  have hh := ForkCode.chain_partition_bound_shift ps 7 5 5 hf hbad label level
    hlabel hlevel hreflect
  have hlen : ps.length = len-2 := by simp [ps]
  have hn : (7+5+1)*2^(5 : Nat) ≤ TargetBound := by unfold TargetBound; norm_num
  omega

end WeakTree3
