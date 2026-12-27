import Tree3BranchHeight

/-! Count a bad sequence consisting of chains and bounded nonchains.
The first chain bounds the sizes of all subsequent chains. -/
namespace WeakTree3
namespace RootedTree

def ChainTree (T : RootedTree) : Prop :=
  ∀ u v, Ancestor T u v ∨ Ancestor T v u

theorem chainTree_covers (T : RootedTree) (h : T.ChainTree) :
    ∃ x, ∀ u, Ancestor T u x := by
  obtain ⟨x,hx,_⟩ := T.leaf_above T.root
  refine ⟨x,?_⟩
  intro u
  rcases h u x with hu|hu
  · exact hu
  · have he := hx u hu
    rw [he]
    exact T.ancestor_refl _

theorem chainTree_embeds_of_size {S T : RootedTree}
    (hs : S.ChainTree) (ht : T.ChainTree) (hn : S.n ≤ T.n) : Embeds S T := by
  obtain ⟨x,hx⟩ := S.chainTree_covers hs
  obtain ⟨y,hy⟩ := T.chainTree_covers ht
  have hs' : Embeds S (Shape.path (S.n-1)).tree := by
    simpa [ForkCode.shape] using (S.path_representation x hx).2.2.1
  have ht' : Embeds (Shape.path (T.n-1)).tree T := by
    simpa [ForkCode.shape] using (T.path_representation y hy).2.2.2
  exact embeds_trans hs' (embeds_trans
    (Shape.path_into_path (by omega : S.n-1 ≤ T.n-1)) ht')

end RootedTree

namespace Openings

theorem chain_small_bad_length {n t N : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad t seq)
    (hs : ∀ i, ¬ (seq i).ChainTree → (seq i).n ≤ N) :
    n ≤ t + 2*((N+1)*N.factorial) + 1 := by
  classical
  let M := (N+1)*N.factorial
  let r : Finset (Fin n) := Finset.univ.filter (fun i => (seq i).ChainTree)
  let s : Finset (Fin n) := Finset.univ.filter (fun i => ¬ (seq i).ChainTree)
  have hr (i : Fin n) : i ∈ r ↔ (seq i).ChainTree := by simp [r]
  have hs' (i : Fin n) : i ∈ s ↔ ¬ (seq i).ChainTree := by simp [s]
  have hsum : r.card+s.card=n := by
    have hd : Disjoint r s := Finset.disjoint_left.mpr (by
      intro i hi hj
      exact (hs' i).mp hj ((hr i).mp hi))
    have hu : r ∪ s = Finset.univ := by
      ext i
      simp only [Finset.mem_union,Finset.mem_univ,iff_true,hr,hs']
      exact em _
    rw [← Finset.card_union_of_disjoint hd,hu,Finset.card_univ,Fintype.card_fin]
  have hsmall : s.card ≤ M := by
    let f : ↥s → BoundedCode N := fun i =>
      boundedEncode N (seq i.val) (hs i.val ((hs' i.val).mp i.property))
    have hi : Function.Injective f := by
      intro i j he
      have hh : seq i.val = seq j.val := by
        have h := congrArg boundedDecode he
        simpa only [f,boundedDecode_encode] using h
      apply Subtype.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with hij|hji
      · exact hb.2 _ _ hij (by rw [hh]; exact embeds_refl _)
      · exact hb.2 _ _ hji (by rw [hh]; exact embeds_refl _)
    have hh := Fintype.card_le_of_injective f hi
    rw [Fintype.card_coe] at hh
    exact hh.trans (boundedCode_card N)
  by_cases he : r.Nonempty
  · let k := r.min' he
    have hk : k ∈ r := Finset.min'_mem r he
    have hk' : (seq k).ChainTree := (hr k).mp hk
    have hbefore (i : Fin n) (hi : i < k) : i ∈ s := by
      apply (hs' i).mpr
      intro hc
      have hh := Finset.min'_le r i ((hr i).mpr hc)
      exact (not_le_of_gt hi) hh
    have hkM : k.val ≤ M := by
      let f : Fin k.val → ↥s := fun i =>
        ⟨⟨i.val,by have := i.isLt; have := k.isLt; omega⟩,
          hbefore _ (by change i.val < k.val; exact i.isLt)⟩
      have hi : Function.Injective f := by
        intro i j h
        apply Fin.ext
        exact congrArg (fun x : ↥s => x.val.val) h
      have hh := Fintype.card_le_of_injective f hi
      rw [Fintype.card_fin,Fintype.card_coe] at hh
      exact hh.trans hsmall
    have hsize (i : ↥r) : (seq i.val).n ≤ t+M := by
      have hki : k ≤ i.val := Finset.min'_le r i.val i.property
      have hbound : (seq k).n ≤ t+M := by
        have := hb.1 k
        omega
      rcases lt_or_eq_of_le hki with hlt|heq
      · by_contra hn
        have hn' : (seq k).n ≤ (seq i.val).n := by omega
        exact hb.2 k i.val hlt (RootedTree.chainTree_embeds_of_size hk' ((hr _).mp i.property) hn')
      · simpa only [← heq] using hbound
    let g : ↥r → Fin (t+M+1) := fun i => ⟨(seq i.val).n,by have := hsize i; omega⟩
    have hg : Function.Injective g := by
      intro i j heq
      apply Subtype.ext
      by_contra hn
      have hn' : (seq i.val).n = (seq j.val).n := congrArg Fin.val heq
      rcases lt_or_gt_of_ne hn with hij|hji
      · exact hb.2 _ _ hij (RootedTree.chainTree_embeds_of_size
          ((hr _).mp i.property) ((hr _).mp j.property) (by omega))
      · exact hb.2 _ _ hji (RootedTree.chainTree_embeds_of_size
          ((hr _).mp j.property) ((hr _).mp i.property) (by omega))
    have hh := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe,Fintype.card_fin] at hh
    change n ≤ t + 2*M + 1
    omega
  · have hh := Finset.not_nonempty_iff_eq_empty.mp he
    change n ≤ t + 2*M + 1
    rw [hh,Finset.card_empty] at hsum
    omega

end Openings

theorem starForkThirdBound_f041 : StarForkThirdBound .f041 := by
  intro len seq hb hl h0 h1 h2
  let f : Fin (len-3) → Fin len := fun i => ⟨i.val+3,by have := i.isLt; omega⟩
  let tail : Fin (len-3) → RootedTree := seq ∘ f
  have ht : BudgetBad 7 tail := by
    constructor
    · intro i
      have hh := hb.1 (f i)
      change (seq (f i)).n ≤ i.val+3+4 at hh
      change (seq (f i)).n ≤ 7+i.val
      omega
    · intro i j hij
      exact hb.2 (f i) (f j) (by
        change i.val+3 < j.val+3
        have hh : i.val < j.val := hij
        omega)
  have hs (i : Fin (len-3)) : ¬ Embeds Shape.star3.tree (tail i) := by
    intro hi
    apply hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h0] using hi
  have hf (i : Fin (len-3)) : ¬ Embeds (Shape.fork 2 1 1).tree (tail i) := by
    intro hi
    apply hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h1] using hi
  have hg (i : Fin (len-3)) : ¬ Embeds (Shape.fork 0 4 1).tree (tail i) := by
    intro hi
    apply hb.2 ⟨2,by omega⟩ (f i) (by change 2 < i.val+3; omega)
    simpa only [tail, Function.comp_apply, h2,Openings.ThirdPattern.tree] using hi
  have hh := Openings.chain_small_bad_length tail ht
    (fun i hi => (tail i).nonchain_small (hs i) (hf i) (hg i) hi)
  have hn : 7 + 2*((16+1)*(16 : Nat).factorial) + 1 + 3 ≤ TargetBound := by
    unfold TargetBound
    norm_num
  omega

end WeakTree3
