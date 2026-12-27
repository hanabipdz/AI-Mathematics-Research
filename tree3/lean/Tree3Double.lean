import Tree3RowII1

/-! Double-fork shapes C(a,b,c): root, a side path of c vertices,
then an inner fork with two arms a,b. All source is a candidate until built. -/
namespace WeakTree3
namespace Double

abbrev size (a b c : Nat) : Nat := 2+a+b+c

def parentIndex (a c v : Nat) : Nat :=
  if v = c+1 then 0 else if v = c+a+2 then c+1 else v-1

def rel (a c u v : Nat) : Prop :=
  u = 0 ∨ (u ≤ v ∧ ((v ≤ c) ∨ (c < u ∧
    (u ≤ c+1 ∨ v ≤ c+a+1 ∨ c+a+1 < u))))

theorem parent_le (a c v : Nat) : parentIndex a c v ≤ v := by
  unfold parentIndex; split_ifs <;> omega

theorem parent_lt (a c v : Nat) (hv : v ≠ 0) : parentIndex a c v < v := by
  unfold parentIndex; split_ifs <;> omega

abbrev tree (a b c : Nat) : RootedTree where
  n := size a b c
  nonempty := by unfold size; omega
  parent := fun v => ⟨parentIndex a c v.val,lt_of_le_of_lt (parent_le a c v.val) v.isLt⟩
  root_fixed := by intro v hv; apply Fin.ext; change parentIndex a c v.val = v.val; rw [hv]; unfold parentIndex; split_ifs <;> omega
  decreases := fun v hv => parent_lt a c v.val hv

theorem rel_refl (a c v : Nat) : rel a c v v := by unfold rel; omega

theorem rel_le {a c u v : Nat} (h : rel a c u v) : u ≤ v := by unfold rel at h; omega

theorem rel_step {a c u v : Nat} (hne : u ≠ v) :
    rel a c u v ↔ rel a c u (parentIndex a c v) := by
  unfold rel parentIndex; split_ifs <;> omega

theorem rel_iter (a b c k : Nat) (v : Fin (size a b c)) :
    rel a c (((tree a b c).parent^[k]) v).val v.val := by
  induction k generalizing v with
  | zero => exact rel_refl a c v.val
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases he : (((tree a b c).parent^[k]) ((tree a b c).parent v)).val = v.val
    · rw [he]; exact rel_refl a c v.val
    · exact (rel_step he).mpr (ih ((tree a b c).parent v))

theorem rel_reaches (a b c : Nat) (u : Fin (size a b c)) (fuel : Nat) :
    ∀ v : Fin (size a b c), v.val ≤ fuel → rel a c u.val v.val →
      ∃ k : Nat, k ≤ v.val ∧ ((tree a b c).parent^[k]) v = u := by
  induction fuel with
  | zero =>
    intro v hv hr
    have hl := rel_le hr
    have he : v = u := Fin.ext (by omega)
    exact ⟨0,Nat.zero_le _,by simpa using he⟩
  | succ fuel ih =>
    intro v hv hr
    by_cases he : u = v
    · exact ⟨0,Nat.zero_le _,by simpa using he.symm⟩
    have hne : u.val ≠ v.val := fun h => he (Fin.ext h)
    have hl := rel_le hr
    have hv0 : v.val ≠ 0 := by omega
    let p := (tree a b c).parent v
    have hp : p.val < v.val := parent_lt a c v.val hv0
    obtain ⟨k,hk,hkp⟩ := ih p (by omega) ((rel_step hne).mp hr)
    exact ⟨k+1,by omega,by rw [Function.iterate_succ_apply]; exact hkp⟩

theorem ancestor_iff (a b c : Nat) (u v : Fin (size a b c)) :
    Ancestor (tree a b c) u v ↔ rel a c u.val v.val := by
  constructor
  · rintro ⟨k,_,hk⟩; have hh := rel_iter a b c k v; rwa [hk] at hh
  · intro hr
    obtain ⟨k,hk,h⟩ := rel_reaches a b c u v.val v le_rfl hr
    exact ⟨k,by have hv := v.isLt; have hsn : (tree a b c).n = size a b c := rfl; omega,h⟩

theorem lca_iff (a b c : Nat) (w x y : Fin (size a b c)) :
    IsLCA (tree a b c) w x y ↔ rel a c w.val x.val ∧ rel a c w.val y.val ∧
      ∀ z : Fin (size a b c), rel a c z.val x.val → rel a c z.val y.val → rel a c z.val w.val := by
  unfold IsLCA; simp only [ancestor_iff]

-- Comparable pairs have one endpoint as LCA; incomparable pairs separate
-- either at root 0 or at the inner fork c+1.
theorem lca_incomp (a b c : Nat) (w x y : Fin (size a b c))
    (hw : IsLCA (tree a b c) w x y) (hn : (tree a b c).Incomp x y) :
    (w.val = 0 ∧ (0 < x.val ∧ x.val ≤ c ∧ c < y.val ∨ 0 < y.val ∧ y.val ≤ c ∧ c < x.val)) ∨
    (w.val = c+1 ∧ (c+1 < x.val ∧ x.val ≤ c+a+1 ∧ c+a+1 < y.val ∨
       c+1 < y.val ∧ y.val ≤ c+a+1 ∧ c+a+1 < x.val)) := by
  have h := (lca_iff a b c w x y).mp hw
  have hn1 := hn.1; have hn2 := hn.2
  rw [ancestor_iff] at hn1 hn2
  let z : Fin (size a b c) := ⟨c+1,by unfold size; omega⟩
  have hz := h.2.2 z
  change rel a c (c+1) x.val → rel a c (c+1) y.val → rel a c (c+1) w.val at hz
  have hx := h.1; have hy := h.2.1
  unfold rel at hx hy hn1 hn2 hz
  omega

-- Explicit cross-layer map: F(h,a,b), h=0 or 1, embeds into C(A,B,c)
-- by aligning its branch point with the inner fork. In the h=1 case
-- the source handle root maps to the outer root.
def forkMap (h a A c v : Nat) : Nat :=
  if v ≤ h then (if h = 1 ∧ v = 0 then 0 else c+1)
  else if v ≤ h+a then c+1+v-h else c+1+A+(v-(h+a))

theorem fork_into_double {h a b A B c : Nat} (hh : h ≤ 1) (ha : a ≤ A) (hb : b ≤ B) :
    Embeds (Shape.fork h a b).tree (tree A B c) := by
  have hsn : (Shape.fork h a b).tree.n = (Shape.fork h a b).size := rfl
  let s := Shape.fork h a b
  let f : Fin s.size → Fin (size A B c) := fun v => ⟨forkMap h a A c v.val,by
    have hv := v.isLt; simp only [s,Shape.size] at hv
    unfold forkMap size; split_ifs <;> omega⟩
  apply RootedTree.embeds_of_order_and_incomp f
  · intro u v he
    apply Fin.ext
    have heq := congrArg Fin.val he
    change forkMap h a A c u.val = forkMap h a A c v.val at heq
    unfold forkMap at heq; split_ifs at heq <;> omega
  · intro u v he
    rw [Shape.ancestor_iff] at he
    rw [ancestor_iff]
    change rel A c (forkMap h a A c u.val) (forkMap h a A c v.val)
    change h ≤ 1 at hh
    simp only [s,Shape.rel] at he
    unfold rel forkMap; split_ifs <;> omega
  · intro w u v hl hn
    have hc := Shape.fork_lca_cases w u v hl
    have hn1 := hn.1; have hn2 := hn.2
    rw [Shape.ancestor_iff] at hn1 hn2
    rcases hc with ⟨rfl,hc⟩ | ⟨rfl,hc⟩ | ⟨hw,huv,hvu⟩
    · exact False.elim (hn1 hc)
    · exact False.elim (hn2 hc)
    · apply (lca_iff A B c _ _ _).mpr
      change rel A c (forkMap h a A c w.val) (forkMap h a A c u.val) ∧
        rel A c (forkMap h a A c w.val) (forkMap h a A c v.val) ∧ _
      simp only [Shape.rel] at huv hvu
      have hfw : forkMap h a A c w.val = c+1 := by unfold forkMap; split_ifs <;> omega
      rw [hfw]
      refine ⟨?_,?_,?_⟩
      · unfold rel forkMap; split_ifs <;> omega
      · unfold rel forkMap; split_ifs <;> omega
      · intro z hzu hzv
        change rel A c z.val (forkMap h a A c u.val) at hzu
        change rel A c z.val (forkMap h a A c v.val) at hzv
        change rel A c z.val (forkMap h a A c w.val)
        rw [hfw]
        unfold rel forkMap at hzu hzv
        unfold rel at ⊢
        split_ifs at hzu hzv <;> omega

-- C(a,b,c) into C(A,B,C) by matching the outer and inner branch points.
def doubleMap (a c A C v : Nat) : Nat :=
  if v ≤ c then v else if v ≤ c+a+1 then v+(C-c) else v+(C-c)+(A-a)

theorem double_embedding {a b c A B C : Nat} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    Embeds (tree a b c) (tree A B C) := by
  have hdn : (tree a b c).n = size a b c := rfl
  let f : Fin (size a b c) → Fin (size A B C) := fun v => ⟨doubleMap a c A C v.val,by
    have hv := v.isLt; unfold size at hv ⊢
    unfold doubleMap; split_ifs <;> omega⟩
  apply RootedTree.embeds_of_order_and_incomp f
  · intro u v he; apply Fin.ext
    have h := congrArg Fin.val he
    change doubleMap a c A C u.val = doubleMap a c A C v.val at h
    unfold doubleMap at h; split_ifs at h <;> omega
  · intro u v he; rw [ancestor_iff] at he; rw [ancestor_iff]
    change rel A C (doubleMap a c A C u.val) (doubleMap a c A C v.val)
    unfold rel at he ⊢; unfold doubleMap; split_ifs <;> omega
  · intro w u v hl hn
    rcases lca_incomp a b c w u v hl hn with ⟨hw,hh⟩ | ⟨hw,hh⟩
    · have hfw : doubleMap a c A C w.val = 0 := by unfold doubleMap; split_ifs <;> omega
      apply (lca_iff A B C _ _ _).mpr
      change rel A C (doubleMap a c A C w.val) (doubleMap a c A C u.val) ∧
        rel A C (doubleMap a c A C w.val) (doubleMap a c A C v.val) ∧ _
      rw [hfw]; refine ⟨by simp [rel],by simp [rel],?_⟩
      intro z hzu hzv
      change rel A C z.val (doubleMap a c A C u.val) at hzu
      change rel A C z.val (doubleMap a c A C v.val) at hzv
      change rel A C z.val (doubleMap a c A C w.val)
      rw [hfw]
      unfold rel doubleMap at hzu hzv
      unfold rel at ⊢
      split_ifs at hzu hzv <;> omega
    · have hfw : doubleMap a c A C w.val = C+1 := by unfold doubleMap; split_ifs <;> omega
      apply (lca_iff A B C _ _ _).mpr
      change rel A C (doubleMap a c A C w.val) (doubleMap a c A C u.val) ∧
        rel A C (doubleMap a c A C w.val) (doubleMap a c A C v.val) ∧ _
      rw [hfw]; refine ⟨?_,?_,?_⟩
      · unfold rel doubleMap; split_ifs <;> omega
      · unfold rel doubleMap; split_ifs <;> omega
      · intro z hzu hzv
        change rel A C z.val (doubleMap a c A C u.val) at hzu
        change rel A C z.val (doubleMap a c A C v.val) at hzv
        change rel A C z.val (doubleMap a c A C w.val)
        rw [hfw]
        unfold rel doubleMap at hzu hzv
        unfold rel at ⊢
        split_ifs at hzu hzv <;> omega

end Double
end WeakTree3
