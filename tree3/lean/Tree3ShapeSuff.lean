import Tree3UpperTools

/-! Candidate proofs of the comparisons actually used in row II-1.
Unlike the lower-bound necessities, these construct concrete LCA embeddings. -/
namespace WeakTree3
namespace Shape

-- The LCA index in a fork is either one of the comparable vertices,
-- or the unique branch point when the vertices are incomparable.
theorem fork_lca_cases {h a b : Nat} (w u v : Fin (Shape.fork h a b).size)
    (hl : IsLCA (Shape.fork h a b).tree w u v) :
    (w = u ∧ (Shape.fork h a b).rel u.val v.val) ∨
    (w = v ∧ (Shape.fork h a b).rel v.val u.val) ∨
    (w.val = h ∧ ¬ (Shape.fork h a b).rel u.val v.val ∧
      ¬ (Shape.fork h a b).rel v.val u.val) := by
  let s := Shape.fork h a b
  have hl' := (s.lca_iff w u v).mp hl
  by_cases huv : s.rel u.val v.val
  · exact Or.inl ⟨s.tree.lca_unique hl (s.lca_of_rel u v huv),huv⟩
  by_cases hvu : s.rel v.val u.val
  · have hv : IsLCA s.tree v u v := by
      exact (s.lca_iff v u v).mpr ⟨hvu,s.rel_refl _,fun _ _ hz => hz⟩
    exact Or.inr (Or.inl ⟨s.tree.lca_unique hl hv,hvu⟩)
  · right; right
    let z : Fin s.size := ⟨h,by simp [s,size]; omega⟩
    have hzu : s.rel z.val u.val := by
      simp only [s,z,rel] at huv hvu ⊢
      omega
    have hzv : s.rel z.val v.val := by
      simp only [s,z,rel] at huv hvu ⊢
      omega
    have hzw := hl'.2.2 z hzu hzv
    have hwu := hl'.1
    have hwv := hl'.2.1
    refine ⟨?_,huv,hvu⟩
    simp only [s,z,rel] at huv hvu hzw hwu hwv
    omega

-- Align the branch points, map each arm by its distance from that point,
-- and map the handle into the final h+1 vertices of the target handle.
def forkMap (h a H A v : Nat) : Nat :=
  if v ≤ h+a then H-h+v else H+A+(v-(h+a))

theorem forkMap_rel {h a b H A B : Nat} (hh : h ≤ H) (ha : a ≤ A)
    (u v : Nat) :
    (Shape.fork H A B).rel (forkMap h a H A u) (forkMap h a H A v) ↔
      (Shape.fork h a b).rel u v := by
  simp only [forkMap,rel]
  split_ifs <;> omega

theorem forkMap_injective {h a H A : Nat} (hh : h ≤ H) (ha : a ≤ A) :
    Function.Injective (forkMap h a H A) := by
  intro u v he
  simp only [forkMap] at he
  split_ifs at he <;> omega

theorem fork_embedding_sufficient {h a b H A B : Nat}
    (hh : h ≤ H) (ha : a ≤ A) (hb : b ≤ B) :
    Embeds (Shape.fork h a b).tree (Shape.fork H A B).tree := by
  let s := Shape.fork h a b
  let t := Shape.fork H A B
  let f : Fin s.size → Fin t.size := fun v => ⟨forkMap h a H A v.val,by
    have hv := v.isLt
    simp only [s,size] at hv
    simp only [t,size,forkMap]
    split_ifs <;> omega⟩
  refine ⟨f,?_,?_⟩
  · intro u v he
    apply Fin.ext
    exact forkMap_injective hh ha (congrArg Fin.val he)
  · intro w u v hl
    have hrel (x y : Fin s.size) : t.rel (f x).val (f y).val ↔ s.rel x.val y.val :=
      forkMap_rel hh ha x.val y.val
    rcases fork_lca_cases w u v hl with ⟨rfl,huv⟩ | ⟨rfl,hvu⟩ | ⟨hw,huv,hvu⟩
    · exact t.lca_of_rel _ _ ((hrel w v).mpr huv)
    · exact (t.lca_iff _ _ _).mpr ⟨(hrel w u).mpr hvu,t.rel_refl _,fun _ _ hz => hz⟩
    · have hfW : (f w).val = H := by
        change forkMap h a H A w.val = H
        simp [forkMap,hw] <;> omega
      have hnu : ¬ t.rel (f u).val (f v).val := fun he => huv ((hrel u v).mp he)
      have hnv : ¬ t.rel (f v).val (f u).val := fun he => hvu ((hrel v u).mp he)
      apply (t.lca_iff _ _ _).mpr
      refine ⟨(hrel w u).mpr ((s.lca_iff _ _ _).mp hl).1,
        (hrel w v).mpr ((s.lca_iff _ _ _).mp hl).2.1,?_⟩
      intro z hzu hzv
      simp only [t,rel] at hnu hnv hzu hzv ⊢
      rw [hfW]
      omega

theorem fork_embedding_iff {h a b H A B : Nat}
    (hs : (Shape.fork h a b).valid) (ht : (Shape.fork H A B).valid) :
    Embeds (Shape.fork h a b).tree (Shape.fork H A B).tree ↔
      h ≤ H ∧ a ≤ A ∧ b ≤ B := by
  constructor
  · exact fork_embedding_necessary hs ht
  · rintro ⟨hh,ha,hb⟩
    exact fork_embedding_sufficient hh ha hb

-- A path embeds in any concrete fork with a sufficiently long first arm.
theorem path_into_fork {k h a b : Nat} (hk : k ≤ h+a) :
    Embeds (Shape.path k).tree (Shape.fork h a b).tree := by
  let s := Shape.path k
  let t := Shape.fork h a b
  let f : Fin s.size → Fin t.size := fun v => ⟨v.val,by
    have hv := v.isLt
    simp only [s,t,size] at hv ⊢
    omega⟩
  refine ⟨f,fun u v he => Fin.ext (by simpa using congrArg (fun z : Fin t.size => z.val) he),?_⟩
  intro w u v hl
  have hu := u.isLt
  have hv := v.isLt
  simp only [s,size] at hu hv
  have hh := (s.lca_iff _ _ _).mp hl
  by_cases huv : u.val ≤ v.val
  · have hw : w = u := s.tree.lca_unique hl (s.lca_of_rel u v huv)
    subst w
    apply t.lca_of_rel
    change t.rel u.val v.val
    simp only [t,rel]
    omega
  · have hvu : s.rel v.val u.val := by simp only [s,rel]; omega
    have hvl : IsLCA s.tree v u v := (s.lca_iff _ _ _).mpr
      ⟨hvu,s.rel_refl _,fun _ _ hz => hz⟩
    have hw : w = v := s.tree.lca_unique hl hvl
    subst w
    apply (t.lca_iff _ _ _).mpr
    refine ⟨?_,t.rel_refl _,fun _ _ hz => hz⟩
    change t.rel v.val u.val
    simp only [t,rel]
    omega

theorem path_into_path {k K : Nat} (hk : k ≤ K) :
    Embeds (Shape.path k).tree (Shape.path K).tree := by
  let s := Shape.path k
  let t := Shape.path K
  let f : Fin s.size → Fin t.size := fun v => ⟨v.val,by
    have hv := v.isLt
    simp only [s,t,size] at hv ⊢
    omega⟩
  refine ⟨f,fun _ _ he => Fin.ext (by simpa using congrArg (fun z : Fin t.size => z.val) he),?_⟩
  intro w u v hl
  by_cases huv : u.val ≤ v.val
  · have hw : w = u := s.tree.lca_unique hl (s.lca_of_rel u v huv)
    subst w
    exact t.lca_of_rel _ _ huv
  · have hvu : s.rel v.val u.val := by simp only [s,rel]; omega
    have hvl : IsLCA s.tree v u v := (s.lca_iff _ _ _).mpr
      ⟨hvu,s.rel_refl _,fun _ _ hz => hz⟩
    have hw : w = v := s.tree.lca_unique hl hvl
    subst w
    exact (t.lca_iff _ _ _).mpr ⟨hvu,t.rel_refl _,fun _ _ hz => hz⟩

end Shape

namespace ForkCode

-- b=0 is reserved for the path layer h=0.
def genuine (p : ForkCode) : Prop := p.b ≤ p.a ∧ (p.b = 0 → p.h = 0)

abbrev shape (p : ForkCode) : Shape := if p.b = 0 then .path p.a else .fork p.h p.a p.b

theorem shape_cost (p : ForkCode) (hp : p.genuine) : p.shape.size = p.cost := by
  unfold genuine at hp
  unfold shape cost
  split_ifs with hb
  · simp [Shape.size,hb,hp.2 hb]; omega
  · rfl

theorem le_embeds {p q : ForkCode} (hp : p.genuine) (hq : q.genuine)
    (hle : p.le q) : Embeds p.shape.tree q.shape.tree := by
  obtain ⟨hh,ha,hb⟩ := hle
  by_cases hp0 : p.b = 0 <;> by_cases hq0 : q.b = 0
  · simpa [shape,hp0,hq0] using (Shape.path_into_path ha)
  · simpa [shape,hp0,hq0] using (Shape.path_into_fork (h := q.h) (b := q.b) (by omega : p.a ≤ q.h+q.a))
  · omega
  · simpa [shape,hp0,hq0] using (Shape.fork_embedding_sufficient hh ha hb)

end ForkCode
end WeakTree3
