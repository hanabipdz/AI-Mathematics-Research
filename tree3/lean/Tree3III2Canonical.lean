import Tree3III2Structure

/-! Canonical representation for the minimal-inner-fork case. -/
set_option maxHeartbeats 2000000

namespace WeakTree3.RootedTree

structure SidePartition (T : RootedTree) where
  w : Fin T.n
  x : Fin T.n
  y : Fin T.n
  side : Finset (Fin T.n)
  nw : w ≠ T.root
  lx : T.Leaf x
  ly : T.Leaf y
  nxy : x ≠ y
  lca : IsLCA T w x y
  pos : 0 < side.card
  outside : ∀ u ∈ side, T.Incomp w u
  chain : ∀ u v, u ∈ side → v ∈ side → (Ancestor T u v ↔ u.val ≤ v.val)
  cover : ∀ u, u=T.root ∨ u=w ∨ u=x ∨ u=y ∨ u∈side

namespace SidePartition
variable {T : RootedTree}

theorem wx (D : SidePartition T) : D.w ≠ D.x :=
  (lca_proper_of_incomp D.lca (distinct_leaves_incomp D.lx D.ly D.nxy)).1
theorem wy (D : SidePartition T) : D.w ≠ D.y :=
  (lca_proper_of_incomp D.lca (distinct_leaves_incomp D.lx D.ly D.nxy)).2
theorem nx (D : SidePartition T) : D.x ≠ T.root := by
  intro he; exact D.nw (T.ancestor_antisymm (by simpa [he] using D.lca.1) (T.root_ancestor _))
theorem ny (D : SidePartition T) : D.y ≠ T.root := by
  intro he; exact D.nw (T.ancestor_antisymm (by simpa [he] using D.lca.2.1) (T.root_ancestor _))
theorem side_nr (D : SidePartition T) {u : Fin T.n} (hu : u∈D.side) : u ≠ T.root := by
  intro he; exact (D.outside u hu).2 (by rw [he]; exact T.root_ancestor _)
theorem side_nw (D : SidePartition T) {u : Fin T.n} (hu : u∈D.side) : u ≠ D.w :=
  Ne.symm (incomp_ne (D.outside u hu))
theorem side_nx (D : SidePartition T) {u : Fin T.n} (hu : u∈D.side) : u ≠ D.x :=
  incomp_ne (incomp_desc_right (incomp_symm (D.outside u hu)) D.lca.1)
theorem side_ny (D : SidePartition T) {u : Fin T.n} (hu : u∈D.side) : u ≠ D.y :=
  incomp_ne (incomp_desc_right (incomp_symm (D.outside u hu)) D.lca.2.1)

noncomputable def number (D : SidePartition T) (u : Fin T.n) : Nat := by
  classical
  exact if hr : u=T.root then 0 else if hw : u=D.w then D.side.card+1
    else if hx : u=D.x then D.side.card+2 else if hy : u=D.y then D.side.card+3
    else 1+rankIn D.side u (by
      rcases D.cover u with h|h|h|h|h
      · exact False.elim (hr h)
      · exact False.elim (hw h)
      · exact False.elim (hx h)
      · exact False.elim (hy h)
      · exact h)

theorem num_root (D : SidePartition T) : D.number T.root=0 := by
  classical
  simp [number]
theorem num_w (D : SidePartition T) : D.number D.w=D.side.card+1 := by
  classical
  simp [number,D.nw]
theorem num_x (D : SidePartition T) : D.number D.x=D.side.card+2 := by
  classical
  simp [number,D.nx,Ne.symm D.wx]
theorem num_y (D : SidePartition T) : D.number D.y=D.side.card+3 := by
  classical
  simp [number,D.ny,Ne.symm D.wy,Ne.symm D.nxy]
theorem num_side (D : SidePartition T) {u : Fin T.n} (hu : u∈D.side) :
    D.number u=1+rankIn D.side u hu := by
  classical
  simp [number,D.side_nr hu,D.side_nw hu,D.side_nx hu,D.side_ny hu]

theorem number_lt (D : SidePartition T) (u : Fin T.n) : D.number u<Double.size 1 1 D.side.card := by
  unfold Double.size
  rcases D.cover u with rfl|rfl|rfl|rfl|hu
  · rw [D.num_root]; omega
  · rw [D.num_w]; omega
  · rw [D.num_x]; omega
  · rw [D.num_y]; omega
  · rw [D.num_side hu]; have := rankIn_lt D.side u hu; omega

theorem rel_number (D : SidePartition T) (u v : Fin T.n) :
    Ancestor T u v ↔ Double.rel 1 D.side.card (D.number u) (D.number v) := by
  have noRoot (z : Fin T.n) (hz : z≠T.root) : ¬ Ancestor T z T.root := by
    intro h; exact hz (T.ancestor_antisymm h (T.root_ancestor z))
  have leaf_no {a b : Fin T.n} (ha : T.Leaf a) (hne : a≠b) : ¬ Ancestor T a b := by
    intro h; exact hne (ha b h).symm
  rcases D.cover u with rfl|rfl|rfl|rfl|hu <;> rcases D.cover v with rfl|rfl|rfl|rfl|hv
  · simp [D.num_root,Double.rel,T.ancestor_refl] <;> omega
  · simp [D.num_root,D.num_w,Double.rel,T.root_ancestor] <;> omega
  · simp [D.num_root,D.num_x,Double.rel,T.root_ancestor] <;> omega
  · simp [D.num_root,D.num_y,Double.rel,T.root_ancestor] <;> omega
  · simp [D.num_root,Double.rel,T.root_ancestor] <;> omega
  · simp [D.num_w,D.num_root,Double.rel,noRoot _ D.nw] <;> omega
  · simp [D.num_w,Double.rel,T.ancestor_refl] <;> omega
  · simp [D.num_w,D.num_x,Double.rel,D.lca.1] <;> omega
  · simp [D.num_w,D.num_y,Double.rel,D.lca.2.1] <;> omega
  · rw [D.num_w,D.num_side hv]; have hh := rankIn_lt D.side v hv
    simp only [(D.outside v hv).1,false_iff]; unfold Double.rel; omega
  · simp [D.num_x,D.num_root,Double.rel,noRoot _ D.nx] <;> omega
  · simp [D.num_x,D.num_w,Double.rel,leaf_no D.lx (Ne.symm D.wx)] <;> omega
  · simp [D.num_x,Double.rel,T.ancestor_refl] <;> omega
  · simp [D.num_x,D.num_y,Double.rel,leaf_no D.lx D.nxy] <;> omega
  · rw [D.num_x,D.num_side hv]; have hh := rankIn_lt D.side v hv
    simp only [leaf_no D.lx (Ne.symm (D.side_nx hv)),false_iff]; unfold Double.rel; omega
  · simp [D.num_y,D.num_root,Double.rel,noRoot _ D.ny] <;> omega
  · simp [D.num_y,D.num_w,Double.rel,leaf_no D.ly (Ne.symm D.wy)] <;> omega
  · simp [D.num_y,D.num_x,Double.rel,leaf_no D.ly (Ne.symm D.nxy)] <;> omega
  · simp [D.num_y,Double.rel,T.ancestor_refl] <;> omega
  · rw [D.num_y,D.num_side hv]; have hh := rankIn_lt D.side v hv
    simp only [leaf_no D.ly (Ne.symm (D.side_ny hv)),false_iff]; unfold Double.rel; omega
  · rw [D.num_side hu,D.num_root]; simp [noRoot u (D.side_nr hu),Double.rel]
  · rw [D.num_side hu,D.num_w]; have hh := rankIn_lt D.side u hu
    simp only [(D.outside u hu).2,false_iff]; unfold Double.rel; omega
  · rw [D.num_side hu,D.num_x]; have hh := rankIn_lt D.side u hu
    have hi := incomp_desc_right (incomp_symm (D.outside u hu)) D.lca.1
    simp only [hi.1,false_iff]; unfold Double.rel; omega
  · rw [D.num_side hu,D.num_y]; have hh := rankIn_lt D.side u hu
    have hi := incomp_desc_right (incomp_symm (D.outside u hu)) D.lca.2.1
    simp only [hi.1,false_iff]; unfold Double.rel; omega
  · rw [D.num_side hu,D.num_side hv,D.chain u v hu hv,←rankIn_le_iff D.side u v hu hv]
    have h₁ := rankIn_lt D.side u hu; have h₂ := rankIn_lt D.side v hv
    unfold Double.rel; omega

noncomputable def toFin (D : SidePartition T) (u : Fin T.n) : Fin (Double.size 1 1 D.side.card) :=
  ⟨D.number u,D.number_lt u⟩

theorem toFin_injective (D : SidePartition T) : Function.Injective D.toFin := by
  intro u v he
  have hh : D.number u=D.number v := congrArg Fin.val he
  apply T.ancestor_antisymm
  · apply (D.rel_number u v).mpr; rw [hh]; exact Double.rel_refl _ _ _
  · apply (D.rel_number v u).mpr; rw [hh]; exact Double.rel_refl _ _ _

theorem toFin_surjective (D : SidePartition T) : Function.Surjective D.toFin := by
  intro i
  have hi := i.isLt; unfold Double.size at hi
  by_cases h0 : i.val=0
  · exact ⟨T.root,Fin.ext (D.num_root.trans h0.symm)⟩
  by_cases h1 : i.val≤D.side.card
  · obtain ⟨u,hu,he⟩ := rankIn_surj D.side (i.val-1) (by omega)
    refine ⟨u,Fin.ext ?_⟩; change D.number u=i.val; rw [D.num_side hu,he]; omega
  by_cases hw : i.val=D.side.card+1
  · exact ⟨D.w,Fin.ext (D.num_w.trans hw.symm)⟩
  by_cases hx : i.val=D.side.card+2
  · exact ⟨D.x,Fin.ext (D.num_x.trans hx.symm)⟩
  exact ⟨D.y,Fin.ext (D.num_y.trans (by omega))⟩

theorem represents (D : SidePartition T) : ∃ c : Nat, 1≤c ∧ T.n=4+c ∧
    Embeds T (Double.tree 1 1 c) ∧ Embeds (Double.tree 1 1 c) T := by
  classical
  let e : Fin T.n ≃ Fin (Double.size 1 1 D.side.card) :=
    Equiv.ofBijective D.toFin ⟨D.toFin_injective,D.toFin_surjective⟩
  have hm := mutual_of_ancestor_equiv (S:=T) (T:=Double.tree 1 1 D.side.card) e
    (by intro u v; rw [Double.ancestor_iff]; exact D.rel_number u v)
  have hc := Fintype.card_congr e
  simp only [Fintype.card_fin,Double.size] at hc
  exact ⟨D.side.card,by have := D.pos; omega,by omega,hm⟩

end SidePartition

-- Obtain the side chain directly from the exhaustive structural cover.
theorem III2_side_partition (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) (w x y : Fin T.n)
    (hw0 : w≠T.root) (hx : T.Leaf x) (hy : T.Leaf y) (hxy : x≠y)
    (hl : IsLCA T w x y) (hcov : ∀ u, Ancestor T w u → u=w ∨ u=x ∨ u=y)
    (hne : ∃ s, T.Incomp w s)
    (hc : ∀ a b, T.Incomp w a → T.Incomp w b → Ancestor T a b ∨ Ancestor T b a) :
    Nonempty (SidePartition T) := by
  classical
  let S : Finset (Fin T.n) := Finset.univ.filter (fun u => T.Incomp w u)
  have hS : ∀ u, u∈S ↔ T.Incomp w u := by intro u; simp [S]
  have hp := lca_proper_of_incomp hl (distinct_leaves_incomp hx hy hxy)
  have hw : T.Branch w := ⟨x,y,hp.1,hp.2,hl⟩
  refine ⟨{w:=w,x:=x,y:=y,side:=S,nw:=hw0,lx:=hx,ly:=hy,nxy:=hxy,lca:=hl, pos:=?_,outside:=fun u hu => (hS u).mp hu,chain:=?_,cover:=?_}⟩
  · obtain ⟨s,hs⟩ := hne; exact Finset.card_pos.mpr ⟨s,(hS s).mpr hs⟩
  · intro u v hu hv
    constructor
    · exact T.ancestor_le
    · intro h
      rcases hc u v ((hS u).mp hu) ((hS v).mp hv) with huv|hvu
      · exact huv
      · have he : u=v := Fin.ext (Nat.le_antisymm h (T.ancestor_le hvu))
        rw [he]; exact T.ancestor_refl _
  · intro u
    rcases III1_cover T hf hw u with hr|hu|hi
    · exact Or.inl hr
    · rcases hcov u hu with he|he|he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((hS u).mpr hi))))

-- A single seven-vertex exceptional ancestor order, independent of any
-- vertex numbering in the input tree.
def DRel (i j : Fin 7) : Prop :=
  i.val=0 ∨ i=j ∨ (i.val=1 ∧ (j.val=2 ∨ j.val=3)) ∨
    (i.val=4 ∧ (j.val=5 ∨ j.val=6))

def Exceptional (T : RootedTree) : Prop :=
  ∃ e : Fin 7 ≃ Fin T.n, ∀ i j, Ancestor T (e i) (e j) ↔ DRel i j

theorem exceptional_size {T : RootedTree} (h : T.Exceptional) : T.n=7 := by
  obtain ⟨e,_⟩ := h
  have hc := Fintype.card_congr e
  simpa only [Fintype.card_fin] using hc.symm

theorem exceptional_embeds {S T : RootedTree} (hs : S.Exceptional) (ht : T.Exceptional) : Embeds S T := by
  obtain ⟨e,he⟩ := hs; obtain ⟨f,hf⟩ := ht
  apply embeds_of_ancestor_equiv (e.symm.trans f)
  intro u v
  have h₁ := he (e.symm u) (e.symm v)
  have h₂ := hf (e.symm u) (e.symm v)
  simpa using h₁.trans h₂.symm

-- Both forks have exactly two leaf children; the seven listed vertices
-- exhaust the target. Construct the common seven-point order explicitly.
theorem III2_exceptional (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) (w x y z u v : Fin T.n)
    (hw0 : w≠T.root) (hz0 : z≠T.root) (hwz : T.Incomp w z)
    (hx : T.Leaf x) (hy : T.Leaf y) (hxy : x≠y) (hl : IsLCA T w x y)
    (hu : T.Leaf u) (hv : T.Leaf v) (huv : u≠v) (hm : IsLCA T z u v)
    (hwcov : ∀ q, Ancestor T w q → q=w ∨ q=x ∨ q=y)
    (hzcov : ∀ q, Ancestor T z q → q=z ∨ q=u ∨ q=v)
    (hout : ∀ q, T.Incomp w q → Ancestor T z q) : T.Exceptional := by
  classical
  have hp := lca_proper_of_incomp hl (distinct_leaves_incomp hx hy hxy)
  have hq := lca_proper_of_incomp hm (distinct_leaves_incomp hu hv huv)
  have hw : T.Branch w := ⟨x,y,hp.1,hp.2,hl⟩
  have hcover : ∀ q, q=T.root ∨ q=w ∨ q=x ∨ q=y ∨ q=z ∨ q=u ∨ q=v := by
    intro q
    rcases III1_cover T hf hw q with hr|ha|hi
    · exact Or.inl hr
    · rcases hwcov q ha with he|he|he <;> simp [he]
    · rcases hzcov q (hout q hi) with he|he|he <;> simp [he]
  have hx0 := strict_ancestor_val T hl.1 hp.1; have hy0 := strict_ancestor_val T hl.2.1 hp.2
  have hu0 := strict_ancestor_val T hm.1 hq.1; have hv0 := strict_ancestor_val T hm.2.1 hq.2
  have hwval : 0 < w.val := by
    have hh := strict_ancestor_val T (T.root_ancestor w) (Ne.symm hw0)
    simpa [RootedTree.root] using hh
  have hzval : 0 < z.val := by
    have hh := strict_ancestor_val T (T.root_ancestor z) (Ne.symm hz0)
    simpa [RootedTree.root] using hh
  have hcross {a b : Fin T.n} (ha : Ancestor T w a) (hb : Ancestor T z b) : T.Incomp a b :=
    incomp_symm (incomp_desc_right (incomp_symm (incomp_desc_right hwz hb)) ha)
  have hwz' := hcross (T.ancestor_refl w) (T.ancestor_refl z)
  have hwu := hcross (T.ancestor_refl w) hm.1
  have hwv := hcross (T.ancestor_refl w) hm.2.1
  have hxz := hcross hl.1 (T.ancestor_refl z)
  have hyz := hcross hl.2.1 (T.ancestor_refl z)
  have hxu := hcross hl.1 hm.1; have hxv := hcross hl.1 hm.2.1
  have hyu := hcross hl.2.1 hm.1; have hyv := hcross hl.2.1 hm.2.1
  have hxroot : x≠T.root := by intro h; have := congrArg Fin.val h; simp [RootedTree.root] at this; omega
  have hyroot : y≠T.root := by intro h; have := congrArg Fin.val h; simp [RootedTree.root] at this; omega
  have huroot : u≠T.root := by intro h; have := congrArg Fin.val h; simp [RootedTree.root] at this; omega
  have hvroot : v≠T.root := by intro h; have := congrArg Fin.val h; simp [RootedTree.root] at this; omega
  let f : Fin 7 → Fin T.n := ![T.root,w,x,y,z,u,v]
  have hi : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have heq := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f,RootedTree.root,ne_comm,
      Ne.symm hw0,Ne.symm hz0,hxroot.symm,hyroot.symm,huroot.symm,hvroot.symm,
      hp,hp.1,hp.2,hp.1.symm,hp.2.symm,hq,hq.1,hq.2,hq.1.symm,hq.2.symm,
      hxy,hxy.symm,huv,huv.symm,hwz,hwz.1,hwz.2,
      (incomp_ne hwz').symm,(incomp_ne hwu).symm,(incomp_ne hwv).symm,
      (incomp_ne hxz).symm,(incomp_ne hyz).symm,(incomp_ne hxu).symm,(incomp_ne hxv).symm,
      (incomp_ne hyu).symm,(incomp_ne hyv).symm,
      incomp_ne hwz',incomp_ne hwu,incomp_ne hwv,incomp_ne hxz,incomp_ne hyz,
      incomp_ne hxu,incomp_ne hxv,incomp_ne hyu,incomp_ne hyv] <;> omega
  have hsurj : Function.Surjective f := by
    intro q
    rcases hcover q with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨6,rfl⟩
  have noRev {a b : Fin T.n} (ha : Ancestor T a b) (hn : a≠b) : ¬ Ancestor T b a :=
    fun hh => hn (T.ancestor_antisymm ha hh)
  have hxyi := distinct_leaves_incomp hx hy hxy
  have huvi := distinct_leaves_incomp hu hv huv
  let e : Fin 7 ≃ Fin T.n := Equiv.ofBijective f ⟨hi,hsurj⟩
  refine ⟨e,?_⟩
  intro i j
  change Ancestor T (f i) (f j) ↔ DRel i j
  fin_cases i <;> fin_cases j <;>
    simp [DRel,f,T.root_ancestor,T.ancestor_refl,hl.1,hl.2.1,hm.1,hm.2.1,
      noRev (T.root_ancestor w) (Ne.symm hw0),noRev (T.root_ancestor z) (Ne.symm hz0),
      noRev (T.root_ancestor x) (Ne.symm hxroot),noRev (T.root_ancestor y) (Ne.symm hyroot),
      noRev (T.root_ancestor u) (Ne.symm huroot),noRev (T.root_ancestor v) (Ne.symm hvroot),
      noRev hl.1 hp.1,noRev hl.2.1 hp.2,noRev hm.1 hq.1,noRev hm.2.1 hq.2,
      hwz'.1,hwz'.2,hwu.1,hwu.2,hwv.1,hwv.2,hxz.1,hxz.2,hyz.1,hyz.2,
      hxu.1,hxu.2,hxv.1,hxv.2,hyu.1,hyu.2,hyv.1,hyv.2,hxyi.1,hxyi.2,huvi.1,huvi.2]

-- All three output alternatives, without a classification assumption.
theorem III2_classification (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hd : ¬ Embeds (Double.tree 2 1 1) T) :
    (∃ p : ForkCode, T.Represents p ∧ p.h≤1) ∨
    (∃ c : Nat, 1≤c ∧ T.n=4+c ∧ Embeds T (Double.tree 1 1 c) ∧ Embeds (Double.tree 1 1 c) T) ∨
    T.Exceptional := by
  classical
  by_cases hq : Embeds Shape.q.tree T
  · obtain ⟨w,x,y,hw0,hx,hy,hxy,hl,hcov,hne,hside⟩ := III2_cover T hs hf hd hq
    rcases hside with hc|⟨z,u,v,hz0,hwz,hu,hv,huv,hm,hzc,hout⟩
    · obtain ⟨D⟩ := III2_side_partition T hf w x y hw0 hx hy hxy hl hcov hne hc
      exact Or.inr (Or.inl D.represents)
    · exact Or.inr (Or.inr (III2_exceptional T hf w x y z u v hw0 hz0 hwz hx hy hxy hl hu hv huv hm hcov hzc hout))
  · obtain ⟨p,hp⟩ := T.forbidden_star_q_representation hs hq
    have hh : p.h≤1 := by
      by_cases hb : p.b=0
      · have he := hp.1.2 hb; omega
      · by_contra h
        have ha := hp.1.1
        have he : Embeds (Shape.fork 2 1 1).tree p.shape.tree := by
          simpa [ForkCode.shape,hb] using
            (Shape.fork_embedding_sufficient (by omega : 2≤p.h) (by omega : 1≤p.a) (by omega : 1≤p.b))
        exact hf (embeds_trans he hp.2.2.2)
    exact Or.inl ⟨p,hp,hh⟩

end WeakTree3.RootedTree
