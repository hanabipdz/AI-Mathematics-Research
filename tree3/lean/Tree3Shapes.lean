import Tree3Target

/-!
Concrete parent-numbered trees for the weak tree(3) lower construction.
The numbering is topological, not a prescribed ordering on children.
This file is an uncompiled Lean draft; no project axioms or sorry.
-/
namespace WeakTree3

inductive Shape where
  | path (edges : Nat)
  | fork (h a b : Nat)
  | star3
  | q
  deriving DecidableEq, Repr

namespace Shape

def size : Shape → Nat
  | .path n => n+1
  | .fork h a b => 1+h+a+b
  | .star3 => 4
  | .q => 5

def valid : Shape → Prop
  | .fork _ a b => 1 ≤ b ∧ b ≤ a
  | _ => True

def parentIndex : Shape → Nat → Nat
  | .path _, v => v-1
  | .fork h a _, v => if v = h+a+1 then h else v-1
  | .star3, _ => 0
  | .q, v => if v ≤ 2 then 0 else 2

theorem size_pos (s : Shape) : 0 < s.size := by
  cases s <;> simp [size] <;> omega

theorem parent_le (s : Shape) (v : Nat) : s.parentIndex v ≤ v := by
  cases s <;> simp only [parentIndex] <;> (try split_ifs) <;> omega

theorem parent_lt (s : Shape) {v : Nat} (hv : v ≠ 0) : s.parentIndex v < v := by
  cases s <;> simp only [parentIndex] <;> (try split_ifs) <;> omega

abbrev tree (s : Shape) : RootedTree where
  n := s.size
  nonempty := s.size_pos
  parent := fun v => ⟨s.parentIndex v.val, lt_of_le_of_lt (s.parent_le v.val) v.isLt⟩
  root_fixed := by
    intro v hv
    apply Fin.ext
    change s.parentIndex v.val = v.val
    have h := s.parent_le v.val
    omega
  decreases := by intro v hv; exact s.parent_lt hv

def vec {α : Type} (n : Nat) (s : Shape) (hs : s.size = n) (a : Fin n → α) :
    Fin s.size → α :=
  fun i => a ⟨i.val, by have := i.isLt; omega⟩

@[simp] theorem vec_apply {α : Type} (n : Nat) (s : Shape) (hs : s.size = n)
    (a : Fin n → α) (i : Fin s.size) :
    vec n s hs a i = a ⟨i.val, by have := i.isLt; omega⟩ := rfl

-- Explicit ancestor relation, including equality. Fork indices are:
-- handle 0..h; long arm h+1..h+a; short arm h+a+1..h+a+b.
def rel : Shape → Nat → Nat → Prop
  | .path _, u, v => u ≤ v
  | .fork h a _, u, v => u ≤ v ∧ (u ≤ h ∨ v ≤ h+a ∨ h+a < u)
  | .star3, u, v => u = 0 ∨ u = v
  | .q, u, v => u = 0 ∨ u = v ∨ (u = 2 ∧ 3 ≤ v)

theorem rel_refl (s : Shape) (v : Nat) : s.rel v v := by
  cases s <;> simp [rel] <;> omega

theorem rel_le (s : Shape) {u v : Nat} (h : s.rel u v) : u ≤ v := by
  cases s <;> simp only [rel] at h <;> omega

theorem rel_step (s : Shape) {u v : Nat} (huv : u ≠ v) :
    s.rel u v ↔ s.rel u (s.parentIndex v) := by
  cases s <;> simp only [rel, parentIndex] <;> (try split_ifs) <;> omega

theorem rel_iter (s : Shape) (k : Nat) (v : Fin s.size) :
    s.rel (((s.tree.parent^[k]) v).val) v.val := by
  induction k generalizing v with
  | zero => exact s.rel_refl v.val
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      by_cases he : (((s.tree.parent^[k]) (s.tree.parent v)).val) = v.val
      · rw [he]; exact s.rel_refl v.val
      · exact (s.rel_step he).mpr (ih (s.tree.parent v))

-- The bound on k is important: Tree3Target.Ancestor restricts k ≤ n.
theorem rel_reaches_aux (s : Shape) (u : Fin s.size) (fuel : Nat) :
    ∀ v : Fin s.size, v.val ≤ fuel → s.rel u.val v.val →
      ∃ k : Nat, k ≤ v.val ∧ (s.tree.parent^[k]) v = u := by
  induction fuel with
  | zero =>
      intro v hv hr
      have hl := s.rel_le hr
      have he : v = u := Fin.ext (by omega)
      exact ⟨0, Nat.zero_le _, by simpa using he⟩
  | succ fuel ih =>
      intro v hv hr
      by_cases he : u = v
      · exact ⟨0, Nat.zero_le _, by simpa using he.symm⟩
      have hne : u.val ≠ v.val := fun h => he (Fin.ext h)
      have hl := s.rel_le hr
      have hv0 : v.val ≠ 0 := by omega
      let p := s.tree.parent v
      have hp : p.val < v.val := s.parent_lt hv0
      have hrp : s.rel u.val p.val := (s.rel_step hne).mp hr
      obtain ⟨k,hk,heq⟩ := ih p (by omega) hrp
      exact ⟨k+1, by omega, by rw [Function.iterate_succ_apply]; exact heq⟩

theorem ancestor_iff (s : Shape) (u v : Fin s.size) :
    Ancestor s.tree u v ↔ s.rel u.val v.val := by
  constructor
  · rintro ⟨k,_,hk⟩
    have hh := s.rel_iter k v
    rwa [hk] at hh
  · intro hr
    obtain ⟨k,hk,he⟩ := s.rel_reaches_aux u v.val v (Nat.le_refl _) hr
    exact ⟨k, by have h := v.isLt; have hsn : s.tree.n = s.size := rfl; omega, he⟩

-- Characterize LCA via the explicit arithmetic relation.
theorem lca_iff (s : Shape) (w x y : Fin s.size) :
    IsLCA s.tree w x y ↔ s.rel w.val x.val ∧ s.rel w.val y.val ∧
      ∀ z : Fin s.size, s.rel z.val x.val → s.rel z.val y.val → s.rel z.val w.val := by
  unfold IsLCA
  simp only [ancestor_iff]

theorem lca_of_rel (s : Shape) (u v : Fin s.size) (h : s.rel u.val v.val) :
    IsLCA s.tree u u v :=
  (s.lca_iff u u v).mpr ⟨s.rel_refl _, h, fun _ hx _ => hx⟩

-- Use this to turn LCA-preservation into preservation of strict ancestor chains.
theorem image_rel {s t : Shape} {f : Fin s.size → Fin t.size}
    (hf : ∀ w u v, IsLCA s.tree w u v → IsLCA t.tree (f w) (f u) (f v))
    {u v : Fin s.size} (h : s.rel u.val v.val) : t.rel (f u).val (f v).val :=
  ((t.lca_iff (f u) (f u) (f v)).mp (hf u u v (s.lca_of_rel u v h))).2.1

theorem image_lt {s t : Shape} {f : Fin s.size → Fin t.size}
    (hi : Function.Injective f)
    (hf : ∀ w u v, IsLCA s.tree w u v → IsLCA t.tree (f w) (f u) (f v))
    {u v : Fin s.size} (hne : u ≠ v) (h : s.rel u.val v.val) : (f u).val < (f v).val := by
  have hl := t.rel_le (image_rel hf h)
  have hn : (f u).val ≠ (f v).val := fun he => hne (hi (Fin.ext he))
  omega

-- A branching witness: two strictly descending branches with their LCA at w.
def BranchAt (s : Shape) (w : Fin s.size) : Prop :=
  ∃ x y : Fin s.size, w ≠ x ∧ w ≠ y ∧ IsLCA s.tree w x y

theorem branch_image {s t : Shape} {f : Fin s.size → Fin t.size}
    (hi : Function.Injective f)
    (hf : ∀ w u v, IsLCA s.tree w u v → IsLCA t.tree (f w) (f u) (f v))
    {w : Fin s.size} (hw : s.BranchAt w) : t.BranchAt (f w) := by
  obtain ⟨x,y,hx,hy,hl⟩ := hw
  exact ⟨f x,f y,fun he => hx (hi he),fun he => hy (hi he),hf w x y hl⟩

theorem incomparable_of_lca (s : Shape) {w x y : Fin s.size}
    (hx : w ≠ x) (hy : w ≠ y) (hl : IsLCA s.tree w x y) :
    ¬ s.rel x.val y.val ∧ ¬ s.rel y.val x.val := by
  have ⟨hwx,hwy,hm⟩ := (s.lca_iff w x y).mp hl
  constructor
  · intro hxy
    have hl := s.rel_le (hm x (s.rel_refl _) hxy)
    have hr := s.rel_le hwx
    exact hx (Fin.ext (by omega))
  · intro hyx
    have hl := s.rel_le (hm y hyx (s.rel_refl _))
    have hr := s.rel_le hwy
    exact hy (Fin.ext (by omega))

theorem path_no_branch (n : Nat) (w : Fin (Shape.path n).size) :
    ¬ (Shape.path n).BranchAt w := by
  rintro ⟨x,y,hx,hy,hl⟩
  have ⟨hxy,hyx⟩ := (Shape.path n).incomparable_of_lca hx hy hl
  simp only [rel] at hxy hyx
  omega

theorem fork_branch (h a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (Shape.fork h a b).BranchAt ⟨h, by simp [size] <;> omega⟩ := by
  let s := Shape.fork h a b
  let w : Fin s.size := ⟨h, by simp [s,size] <;> omega⟩
  let x : Fin s.size := ⟨h+1, by simp [s,size] <;> omega⟩
  let y : Fin s.size := ⟨h+a+1, by simp [s,size] <;> omega⟩
  change s.BranchAt w
  refine ⟨x,y,?_,?_,(s.lca_iff w x y).mpr ?_⟩
  · intro he; have := congrArg Fin.val he; simp [w,x] at this
  · intro he; have := congrArg Fin.val he; simp [w,y] at this <;> omega
  · refine ⟨?_,?_,?_⟩
    · simp [s,w,x,rel] <;> omega
    · simp [s,w,y,rel] <;> omega
    · intro z hz₁ hz₂
      simp only [s,w,x,y,rel] at hz₁ hz₂ ⊢
      omega

theorem fork_branch_unique (h a b : Nat) {w : Fin (Shape.fork h a b).size}
    (hw : (Shape.fork h a b).BranchAt w) : w.val = h := by
  let s := Shape.fork h a b
  obtain ⟨x,y,hx,hy,hl⟩ := hw
  have ⟨hxy,hyx⟩ := s.incomparable_of_lca hx hy hl
  have ⟨hwx,hwy,hm⟩ := (s.lca_iff w x y).mp hl
  have hh : h < s.size := by simp [s,size] <;> omega
  let z : Fin s.size := ⟨h,hh⟩
  have hz₁ : s.rel z.val x.val := by
    simp only [s,z,rel] at hxy hyx ⊢ <;> omega
  have hz₂ : s.rel z.val y.val := by
    simp only [s,z,rel] at hxy hyx ⊢ <;> omega
  have hzw := hm z hz₁ hz₂
  simp only [s,z,rel] at hxy hyx hwx hwy hzw
  omega

theorem q_branch_zero : Shape.q.BranchAt ⟨0, by decide⟩ := by
  let w : Fin Shape.q.size := ⟨0, by decide⟩
  let x : Fin Shape.q.size := ⟨1, by decide⟩
  let y : Fin Shape.q.size := ⟨2, by decide⟩
  change Shape.q.BranchAt w
  refine ⟨x,y,by decide,by decide,(Shape.q.lca_iff w x y).mpr ?_⟩
  refine ⟨?_,?_,?_⟩
  · simp [w,x,rel]
  · simp [w,y,rel]
  · intro z hx hy
    simp only [w,x,y,rel] at hx hy ⊢
    omega

theorem q_branch_two : Shape.q.BranchAt ⟨2, by decide⟩ := by
  let w : Fin Shape.q.size := ⟨2, by decide⟩
  let x : Fin Shape.q.size := ⟨3, by decide⟩
  let y : Fin Shape.q.size := ⟨4, by decide⟩
  change Shape.q.BranchAt w
  refine ⟨x,y,by decide,by decide,(Shape.q.lca_iff w x y).mpr ?_⟩
  refine ⟨?_,?_,?_⟩
  · simp [w,x,rel]
  · simp [w,y,rel]
  · intro z hx hy
    simp only [w,x,y,rel] at hx hy ⊢
    omega

-- Three distinct branches at one point, expressed solely by LCA.
def TripleAt (s : Shape) (w : Fin s.size) : Prop :=
  ∃ x y z : Fin s.size, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
    IsLCA s.tree w x y ∧ IsLCA s.tree w x z ∧ IsLCA s.tree w y z

theorem star_triple : Shape.star3.TripleAt ⟨0, by decide⟩ := by
  let w : Fin Shape.star3.size := ⟨0, by decide⟩
  let x : Fin Shape.star3.size := ⟨1, by decide⟩
  let y : Fin Shape.star3.size := ⟨2, by decide⟩
  let z : Fin Shape.star3.size := ⟨3, by decide⟩
  change Shape.star3.TripleAt w
  have hpair (u v : Fin Shape.star3.size) (huv : u.val ≠ v.val) :
      IsLCA Shape.star3.tree w u v := by
    apply (Shape.star3.lca_iff w u v).mpr
    refine ⟨?_,?_,?_⟩
    · simp [w,rel]
    · simp [w,rel]
    · intro p h₁ h₂
      simp only [w,rel] at h₁ h₂ ⊢
      omega
  exact ⟨x,y,z,by decide,by decide,by decide,
    hpair x y (by decide),hpair x z (by decide),hpair y z (by decide)⟩

theorem triple_image {s t : Shape} {f : Fin s.size → Fin t.size}
    (hi : Function.Injective f)
    (hf : ∀ w u v, IsLCA s.tree w u v → IsLCA t.tree (f w) (f u) (f v))
    {w : Fin s.size} (hw : s.TripleAt w) : t.TripleAt (f w) := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := hw
  exact ⟨f x,f y,f z,fun he => hx (hi he),fun he => hy (hi he),fun he => hz (hi he),
    hf w x y hxy,hf w x z hxz,hf w y z hyz⟩

theorem fork_no_triple (h a b : Nat) (w : Fin (Shape.fork h a b).size) :
    ¬ (Shape.fork h a b).TripleAt w := by
  let s := Shape.fork h a b
  rintro ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩
  have ⟨h₁,h₂⟩ := s.incomparable_of_lca hx hy hxy
  have ⟨h₃,h₄⟩ := s.incomparable_of_lca hx hz hxz
  have ⟨h₅,h₆⟩ := s.incomparable_of_lca hy hz hyz
  simp only [s,rel] at h₁ h₂ h₃ h₄ h₅ h₆
  omega

theorem q_no_triple (w : Fin Shape.q.size) : ¬ Shape.q.TripleAt w := by
  rintro ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩
  have n1 := Shape.q.incomparable_of_lca hx hy hxy
  have n2 := Shape.q.incomparable_of_lca hx hz hxz
  have n3 := Shape.q.incomparable_of_lca hy hz hyz
  have rel2 : ∀ t : Fin Shape.q.size,
      Shape.q.rel 2 t.val ↔ (t.val = 2 ∨ 3 ≤ t.val) := by
    intro t
    change (2 = 0 ∨ 2 = t.val ∨ (2 = 2 ∧ 3 ≤ t.val)) ↔ (t.val = 2 ∨ 3 ≤ t.val)
    constructor
    · rintro (h|h|⟨_,h⟩) <;> omega
    · rintro (h|h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr ⟨rfl,h⟩)
  have h1 := (Shape.q.lca_iff w x y).mp hxy
  have h2 := (Shape.q.lca_iff w x z).mp hxz
  have h3 := (Shape.q.lca_iff w y z).mp hyz
  have m1 := h1.2.2 ⟨2,by decide⟩
  have m2 := h2.2.2 ⟨2,by decide⟩
  have m3 := h3.2.2 ⟨2,by decide⟩
  simp only [rel2] at m1 m2 m3
  have d1 : Shape.q.rel w.val x.val := h1.1
  have d2 : Shape.q.rel w.val y.val := h1.2.1
  have d3 : Shape.q.rel w.val z.val := h2.2.1
  simp only [Shape.rel] at d1 d2 d3 n1 n2 n3
  have hsz : Shape.q.size = 5 := rfl
  have hxlt : x.val < 5 := by have := x.isLt; omega
  have hylt : y.val < 5 := by have := y.isLt; omega
  have hzlt : z.val < 5 := by have := z.isLt; omega
  have hwlt : w.val < 5 := by have := w.isLt; omega
  omega

end Shape
end WeakTree3
