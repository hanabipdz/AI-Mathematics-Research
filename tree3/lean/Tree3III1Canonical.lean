import Tree3III1Structure

/-! Canonical representation of the three-leaf case. The partition is
obtained from the structural cover, not from enumeration. -/
namespace WeakTree3.RootedTree

structure DoublePartition (T : RootedTree) where
  w : Fin T.n
  z : Fin T.n
  L : Finset (Fin T.n)
  R : Finset (Fin T.n)
  nw : w ≠ T.root
  nz : z ≠ T.root
  wz : T.Incomp w z
  Lpos : 0 < L.card
  Rpos : 0 < R.card
  sorted : R.card ≤ L.card
  cover : ∀ u, u = T.root ∨ u = z ∨ u = w ∨ u ∈ L ∨ u ∈ R
  Lbelow : ∀ u ∈ L, Ancestor T w u ∧ w ≠ u
  Rbelow : ∀ u ∈ R, Ancestor T w u ∧ w ≠ u
  Lchain : ∀ u v, u ∈ L → v ∈ L → (Ancestor T u v ↔ u.val ≤ v.val)
  Rchain : ∀ u v, u ∈ R → v ∈ R → (Ancestor T u v ↔ u.val ≤ v.val)
  armsIncomp : ∀ u v, u ∈ L → v ∈ R → T.Incomp u v

namespace DoublePartition
variable {T : RootedTree}

theorem arm_not_root (D : DoublePartition T) {u : Fin T.n}
    (h : Ancestor T D.w u ∧ D.w ≠ u) : u ≠ T.root := by
  intro e
  have hh : Ancestor T D.w T.root := by simpa [e] using h.1
  exact D.nw (T.ancestor_antisymm hh (T.root_ancestor D.w))

theorem arm_incomp_side (D : DoublePartition T) {u : Fin T.n}
    (hu : Ancestor T D.w u) : T.Incomp D.z u := by
  constructor
  · intro h
    rcases T.common_ancestors_comparable hu h with h'|h'
    · exact D.wz.1 h'
    · exact D.wz.2 h'
  · intro h
    exact D.wz.1 (T.ancestor_trans hu h)

theorem arm_not_side (D : DoublePartition T) {u : Fin T.n}
    (h : Ancestor T D.w u) : u ≠ D.z := by
  intro e; exact D.wz.1 (by simpa [e] using h)

theorem L_not_R (D : DoublePartition T) {u : Fin T.n} (hu : u ∈ D.L) : u ∉ D.R := by
  intro h; exact (D.armsIncomp u u hu h).1 (T.ancestor_refl u)

noncomputable def number (D : DoublePartition T) (u : Fin T.n) : Nat := by
  classical
  exact if hr : u = T.root then 0 else if hz : u = D.z then 1 else if hw : u = D.w then 2
    else if hl : u ∈ D.L then 3 + rankIn D.L u hl
    else 3 + D.L.card + rankIn D.R u (by
      rcases D.cover u with h|h|h|h|h
      · exact False.elim (hr h)
      · exact False.elim (hz h)
      · exact False.elim (hw h)
      · exact False.elim (hl h)
      · exact h)

theorem number_root (D : DoublePartition T) : D.number T.root = 0 := by
  classical
  simp [number]
theorem number_z (D : DoublePartition T) : D.number D.z = 1 := by
  classical
  simp [number,D.nz]
theorem number_w (D : DoublePartition T) : D.number D.w = 2 := by
  classical
  simp [number,D.nw,incomp_ne D.wz]
theorem number_L (D : DoublePartition T) {u : Fin T.n} (hu : u ∈ D.L) :
    D.number u = 3+rankIn D.L u hu := by
  classical
  have h := D.Lbelow u hu
  simp [number,D.arm_not_root h,D.arm_not_side h.1,Ne.symm h.2,hu]
theorem number_R (D : DoublePartition T) {u : Fin T.n} (hu : u ∈ D.R) :
    D.number u = 3+D.L.card+rankIn D.R u hu := by
  classical
  have h := D.Rbelow u hu
  have hL : u ∉ D.L := fun hl => D.L_not_R hl hu
  simp [number,D.arm_not_root h,D.arm_not_side h.1,Ne.symm h.2,hL]

theorem number_lt (D : DoublePartition T) (u : Fin T.n) : D.number u < Double.size D.L.card D.R.card 1 := by
  unfold Double.size
  rcases D.cover u with rfl|rfl|rfl|hl|hr
  · rw [D.number_root]; omega
  · rw [D.number_z]; omega
  · rw [D.number_w]; omega
  · rw [D.number_L hl]; have := rankIn_lt D.L u hl; omega
  · rw [D.number_R hr]; have := rankIn_lt D.R u hr; omega

-- All ancestor comparisons follow from the five-block order. The two
-- non-singleton blocks use their rank order, as in ForkPartition.
theorem rel_number (D : DoublePartition T) (u v : Fin T.n) :
    Ancestor T u v ↔ Double.rel D.L.card 1 (D.number u) (D.number v) := by
  classical
  have noRoot (x : Fin T.n) (hx : x ≠ T.root) : ¬ Ancestor T x T.root := by
    intro h; exact hx (T.ancestor_antisymm h (T.root_ancestor x))
  have noW (x : Fin T.n) (hx : Ancestor T D.w x ∧ D.w ≠ x) : ¬ Ancestor T x D.w := by
    intro h; exact hx.2 (T.ancestor_antisymm hx.1 h)
  rcases D.cover u with rfl|rfl|rfl|hu|hu <;> rcases D.cover v with rfl|rfl|rfl|hv|hv
  · simp [D.number_root,Double.rel,T.ancestor_refl]
  · simp [D.number_root,D.number_z,Double.rel,T.root_ancestor]
  · simp [D.number_root,D.number_w,Double.rel,T.root_ancestor]
  · simp [D.number_root,Double.rel,T.root_ancestor]
  · simp [D.number_root,Double.rel,T.root_ancestor]
  · simp [D.number_z,D.number_root,Double.rel,noRoot _ D.nz]
  · simp [D.number_z,Double.rel,T.ancestor_refl]
  · simp [D.number_z,D.number_w,Double.rel,D.wz.2]
  · have h := D.Lbelow v hv
    have hl := rankIn_lt D.L v hv
    simp [D.number_z,D.number_L hv,Double.rel,(D.arm_incomp_side h.1).1] <;> omega
  · have h := D.Rbelow v hv
    have hl := rankIn_lt D.R v hv
    simp [D.number_z,D.number_R hv,Double.rel,(D.arm_incomp_side h.1).1] <;> omega
  · simp [D.number_w,D.number_root,Double.rel,noRoot _ D.nw]
  · simp [D.number_w,D.number_z,Double.rel,D.wz.1]
  · simp [D.number_w,Double.rel,T.ancestor_refl]
  · have h := D.Lbelow v hv
    have hl := rankIn_lt D.L v hv
    simp [D.number_w,D.number_L hv,Double.rel,h.1] <;> omega
  · have h := D.Rbelow v hv
    have hl := rankIn_lt D.R v hv
    simp [D.number_w,D.number_R hv,Double.rel,h.1] <;> omega
  · have h := D.Lbelow u hu
    simp [D.number_L hu,D.number_root,Double.rel,noRoot u (D.arm_not_root h)] <;> omega
  · have h := D.Lbelow u hu
    simp [D.number_L hu,D.number_z,Double.rel,(D.arm_incomp_side h.1).2] <;> omega
  · have h := D.Lbelow u hu
    simp [D.number_L hu,D.number_w,Double.rel,noW u h] <;> omega
  · rw [D.number_L hu,D.number_L hv,D.Lchain u v hu hv,← rankIn_le_iff D.L u v hu hv]
    have h₁ := rankIn_lt D.L u hu; have h₂ := rankIn_lt D.L v hv
    unfold Double.rel; omega
  · rw [D.number_L hu,D.number_R hv]
    have h₁ := rankIn_lt D.L u hu; have h₂ := rankIn_lt D.R v hv
    simp only [(D.armsIncomp u v hu hv).1,false_iff]; unfold Double.rel; omega
  · have h := D.Rbelow u hu
    simp [D.number_R hu,D.number_root,Double.rel,noRoot u (D.arm_not_root h)] <;> omega
  · have h := D.Rbelow u hu
    simp [D.number_R hu,D.number_z,Double.rel,(D.arm_incomp_side h.1).2] <;> omega
  · have h := D.Rbelow u hu
    simp [D.number_R hu,D.number_w,Double.rel,noW u h] <;> omega
  · rw [D.number_R hu,D.number_L hv]
    have h₁ := rankIn_lt D.R u hu; have h₂ := rankIn_lt D.L v hv
    simp only [(D.armsIncomp v u hv hu).2,false_iff]; unfold Double.rel; omega
  · rw [D.number_R hu,D.number_R hv,D.Rchain u v hu hv,← rankIn_le_iff D.R u v hu hv]
    have h₁ := rankIn_lt D.R u hu; have h₂ := rankIn_lt D.R v hv
    unfold Double.rel; omega

noncomputable def toFin (D : DoublePartition T) (u : Fin T.n) : Fin (Double.size D.L.card D.R.card 1) :=
  ⟨D.number u,D.number_lt u⟩

theorem toFin_injective (D : DoublePartition T) : Function.Injective D.toFin := by
  intro u v he
  have h : D.number u = D.number v := congrArg Fin.val he
  apply T.ancestor_antisymm
  · apply (D.rel_number u v).mpr; rw [h]; exact Double.rel_refl _ _ _
  · apply (D.rel_number v u).mpr; rw [h]; exact Double.rel_refl _ _ _

theorem toFin_surjective (D : DoublePartition T) : Function.Surjective D.toFin := by
  intro i
  have hi := i.isLt
  unfold Double.size at hi
  by_cases h0 : i.val = 0
  · exact ⟨T.root,Fin.ext (D.number_root.trans h0.symm)⟩
  by_cases h1 : i.val = 1
  · exact ⟨D.z,Fin.ext (D.number_z.trans h1.symm)⟩
  by_cases h2 : i.val = 2
  · exact ⟨D.w,Fin.ext (D.number_w.trans h2.symm)⟩
  by_cases hL : i.val < 3+D.L.card
  · obtain ⟨u,hu,he⟩ := rankIn_surj D.L (i.val-3) (by omega)
    refine ⟨u,Fin.ext ?_⟩; change D.number u = i.val; rw [D.number_L hu,he]; omega
  · obtain ⟨u,hu,he⟩ := rankIn_surj D.R (i.val-(3+D.L.card)) (by omega)
    refine ⟨u,Fin.ext ?_⟩; change D.number u = i.val; rw [D.number_R hu,he]; omega

theorem represents (D : DoublePartition T) : ∃ p, T.III1Represents p := by
  classical
  let p : ForkCode := ⟨2,D.L.card,D.R.card⟩
  let e : Fin T.n ≃ Fin (Double.tree D.L.card D.R.card 1).n :=
    Equiv.ofBijective D.toFin ⟨D.toFin_injective,D.toFin_surjective⟩
  have he : ∀ u v, Ancestor T u v ↔ Ancestor (Double.tree D.L.card D.R.card 1) (e u) (e v) := by
    intro u v; rw [Double.ancestor_iff]; exact D.rel_number u v
  have hm := mutual_of_ancestor_equiv e he
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin] at hcard
  have hp : p.III1Valid := by
    refine ⟨⟨D.sorted,?_⟩,le_rfl⟩
    intro h; have := D.Rpos; change D.R.card = 0 at h; omega
  refine ⟨p,hp,?_,?_⟩
  · change 1+2+D.L.card+D.R.card = T.n
    unfold Double.size at hcard; omega
  · simpa [ForkCode.III1Tree,p] using hm

end DoublePartition

-- Build the partition using the LCA cover, sorting the two inner arms.
theorem double_partition (T : RootedTree) (w x y z : Fin T.n)
    (hw0 : w ≠ T.root) (hz : T.Incomp w z)
    (hx : T.Leaf x) (hy : T.Leaf y) (hxy : x ≠ y) (hl : IsLCA T w x y)
    (hanc : ∀ v, Ancestor T v w → v = T.root ∨ v = w)
    (hcov : ∀ v, v = z ∨ Ancestor T v x ∨ Ancestor T v y)
    (hsort : (T.arm w y).card ≤ (T.arm w x).card) : Nonempty (DoublePartition T) := by
  classical
  have hp := lca_proper_of_incomp hl (distinct_leaves_incomp hx hy hxy)
  have below {a u : Fin T.n} (hwa : Ancestor T w a) (hu : u ∈ T.arm w a) :
      Ancestor T w u ∧ w ≠ u := by
    have h := (T.mem_arm w a u).mp hu
    rcases T.common_ancestors_comparable hwa h.1 with h'|h'
    · refine ⟨h',?_⟩; intro e; exact h.2 (by rw [← e]; exact T.ancestor_refl _)
    · exact False.elim (h.2 h')
  refine ⟨{ w:=w,z:=z,L:=T.arm w x,R:=T.arm w y,nw:=hw0,nz:=?_,wz:=hz, Lpos:=?_,Rpos:=?_,sorted:=hsort,cover:=?_,Lbelow:=?_,Rbelow:=?_,Lchain:=?_,Rchain:=?_,armsIncomp:=?_ }⟩
  · intro e; exact hz.2 (by rw [e]; exact T.root_ancestor w)
  · apply Finset.card_pos.mpr
    refine ⟨x,(T.mem_arm w x x).mpr ⟨T.ancestor_refl _,?_⟩⟩
    intro h; exact hp.1 (T.ancestor_antisymm hl.1 h)
  · apply Finset.card_pos.mpr
    refine ⟨y,(T.mem_arm w y y).mpr ⟨T.ancestor_refl _,?_⟩⟩
    intro h; exact hp.2 (T.ancestor_antisymm hl.2.1 h)
  · intro u
    by_cases ha : Ancestor T u w
    · rcases hanc u ha with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases hcov u with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((T.mem_arm w x u).mpr ⟨h,ha⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((T.mem_arm w y u).mpr ⟨h,ha⟩))))
  · intro u hu; exact below hl.1 hu
  · intro u hu; exact below hl.2.1 hu
  · intro u v hu hv; exact ancestor_iff_le_of_common ((T.mem_arm w x u).mp hu).1 ((T.mem_arm w x v).mp hv).1
  · intro u v hu hv; exact ancestor_iff_le_of_common ((T.mem_arm w y u).mp hu).1 ((T.mem_arm w y v).mp hv).1
  · intro u v hu hv
    have h := (T.mem_arm w x u).mp hu; have h' := (T.mem_arm w y v).mp hv
    exact ⟨fun huv => h.2 (hl.2.2 u h.1 (T.ancestor_trans huv h'.1)),
      fun hvu => h'.2 (hl.2.2 v (T.ancestor_trans hvu h.1) h'.1)⟩

-- No classification hypothesis appears in this candidate theorem.
theorem III1_classification : III1Classification := by
  classical
  intro T hs hf hd
  by_cases hq : Embeds Shape.q.tree T
  · obtain ⟨w,x,y,z,hw0,hz,_,hx,hy,hxy,hl,hanc,hcov⟩ := III1_double_cover T hs hf hd hq
    by_cases hsort : (T.arm w y).card ≤ (T.arm w x).card
    · obtain ⟨D⟩ := double_partition T w x y z hw0 hz hx hy hxy hl hanc hcov hsort
      exact D.represents
    · obtain ⟨D⟩ := double_partition T w y x z hw0 hz hy hx (Ne.symm hxy) (lca_symm hl)
        hanc (fun u => by
          rcases hcov u with h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)) (by omega)
      exact D.represents
  · exact III1_representation_noQ T hs hq hf

end WeakTree3.RootedTree

namespace WeakTree3

theorem rowIII1_suffix_bound {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 7 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 2 1 1).tree (seq i))
    (hd : ∀ i, ¬ Embeds (Double.tree 1 1 2) (seq i)) :
    3+n ≤ 844424930131960 :=
  rowIII1_suffix_bound_of_classification RootedTree.III1_classification seq hb hs hf hd

-- Transfer exact prefix constraints to the suffix, by transitivity.
theorem rowIII1_prefix_bound {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3 ≤ len)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hf : Embeds (seq ⟨1,by omega⟩) (Shape.fork 2 1 1).tree)
    (hd : Embeds (seq ⟨2,by omega⟩) (Double.tree 1 1 2)) :
    len ≤ 844424930131960 := by
  let f : Fin (len-3) → Fin len := fun i => ⟨i.val+3,by have hi := i.isLt; omega⟩
  let tail : Fin (len-3) → RootedTree := seq ∘ f
  have htail : BudgetBad 7 tail := by
    constructor
    · intro i; have hi := hb.1 (f i)
      change (seq (f i)).n ≤ 7+i.val
      change (seq (f i)).n ≤ i.val+3+4 at hi; omega
    · intro i j hij
      exact hb.2 (f i) (f j) (by change i.val+3 < j.val+3; have hi : i.val < j.val := hij; omega)
  have hstar : ∀ i, ¬ Embeds Shape.star3.tree (tail i) := by
    intro i hi; exact hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+3; omega) (embeds_trans hs hi)
  have hfork : ∀ i, ¬ Embeds (Shape.fork 2 1 1).tree (tail i) := by
    intro i hi; exact hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+3; omega) (embeds_trans hf hi)
  have hdouble : ∀ i, ¬ Embeds (Double.tree 1 1 2) (tail i) := by
    intro i hi; exact hb.2 ⟨2,by omega⟩ (f i) (by change 2 < i.val+3; omega) (embeds_trans hd hi)
  have h := rowIII1_suffix_bound tail htail hstar hfork hdouble
  omega

end WeakTree3
