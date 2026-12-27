import Tree3Shapes

/-!
Necessary embedding conditions for the four shapes used in the lower bound.
Only necessity is needed: no converse embedding claim is assumed.
-/
namespace WeakTree3
namespace Shape

def imageNat {s t : Shape} (f : Fin s.size → Fin t.size) (i : Nat) : Nat :=
  if hi : i < s.size then (f ⟨i,hi⟩).val else 0

theorem imageNat_eq {s t : Shape} (f : Fin s.size → Fin t.size) {i : Nat}
    (hi : i < s.size) : imageNat f i = (f ⟨i,hi⟩).val := by
  simp [imageNat,hi]

theorem imageNat_bound {s t : Shape} (f : Fin s.size → Fin t.size) {i : Nat}
    (hi : i < s.size) : imageNat f i < t.size := by
  rw [imageNat_eq f hi]
  exact (f ⟨i,hi⟩).isLt

theorem imageNat_rel {s t : Shape} {f : Fin s.size → Fin t.size}
    (hf : ∀ w u v, IsLCA s.tree w u v → IsLCA t.tree (f w) (f u) (f v))
    {u v : Nat} (hu : u < s.size) (hv : v < s.size) (hr : s.rel u v) :
    t.rel (imageNat f u) (imageNat f v) := by
  rw [imageNat_eq f hu, imageNat_eq f hv]
  exact image_rel hf hr

theorem imageNat_lt {s t : Shape} {f : Fin s.size → Fin t.size}
    (hi : Function.Injective f)
    (hf : ∀ w u v, IsLCA s.tree w u v → IsLCA t.tree (f w) (f u) (f v))
    {u v : Nat} (hu : u < s.size) (hv : v < s.size) (hne : u ≠ v) (hr : s.rel u v) :
    imageNat f u < imageNat f v := by
  rw [imageNat_eq f hu, imageNat_eq f hv]
  exact image_lt hi hf (fun he => hne (congrArg Fin.val he)) hr

-- A strictly increasing integer-valued chain has at least unit increments.
theorem chain_growth (g : Nat → Nat) (lo n : Nat)
    (hs : ∀ i : Nat, i < n → g (lo+i) < g (lo+i+1)) :
    g lo + n ≤ g (lo+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h₁ := ih (fun i hi => hs i (by omega))
      have h₂ := hs n (by omega)
      have he : lo + (n+1) = lo+n+1 := by omega
      rw [he]
      omega

-- A contiguous chain of k vertices mapped strictly below the target fork
-- root must fit in the target arm containing its first image.
theorem arm_capacity {s : Shape} {H A B : Nat}
    {f : Fin s.size → Fin (Shape.fork H A B).size}
    (hi : Function.Injective f)
    (hf : ∀ w u v, IsLCA s.tree w u v →
      IsLCA (Shape.fork H A B).tree (f w) (f u) (f v))
    (lo k : Nat) (hk : 0 < k) (hv : lo+(k-1) < s.size)
    (hr : ∀ i : Nat, i < k-1 → s.rel (lo+i) (lo+i+1))
    (he : s.rel lo (lo+(k-1))) (hd : H < imageNat f lo) :
    (imageNat f lo ≤ H+A → k ≤ A) ∧ (H+A < imageNat f lo → k ≤ B) := by
  have hstart : lo < s.size := by omega
  have hg := chain_growth (imageNat f) lo (k-1) (fun i hj =>
    imageNat_lt hi hf (by omega) (by omega) (by omega) (hr i hj))
  have hend := imageNat_bound f hv
  have hrel := imageNat_rel hf hstart hv he
  simp only [rel] at hrel
  simp only [size] at hend
  constructor <;> intro hh <;> omega

theorem fork_lca_children (h a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    IsLCA (Shape.fork h a b).tree
      ⟨h, by simp [size] <;> omega⟩
      ⟨h+1, by simp [size] <;> omega⟩
      ⟨h+a+1, by simp [size] <;> omega⟩ := by
  apply ((Shape.fork h a b).lca_iff _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · simp [rel] <;> omega
  · simp [rel] <;> omega
  · intro z h₁ h₂
    simp only [rel] at h₁ h₂ ⊢
    omega

/-- The necessary coordinatewise inequality for embedding one fork in another. -/
theorem fork_embedding_necessary {h a b H A B : Nat}
    (hs : (Shape.fork h a b).valid) (ht : (Shape.fork H A B).valid)
    (hemb : Embeds (Shape.fork h a b).tree (Shape.fork H A B).tree) :
    h ≤ H ∧ a ≤ A ∧ b ≤ B := by
  simp only [valid] at hs ht
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  let s := Shape.fork h a b
  let t := Shape.fork H A B
  change Embeds s.tree t.tree at hemb
  obtain ⟨f,hi,hf⟩ := hemb
  let f' : Fin s.size → Fin t.size := f
  have hi' : Function.Injective f' := hi
  have hf' : ∀ w u v : Fin s.size, IsLCA s.tree w u v → IsLCA t.tree (f' w) (f' u) (f' v) := hf
  let w : Fin s.size := ⟨h, by simp [s,size] <;> omega⟩
  let x : Fin s.size := ⟨h+1, by simp [s,size] <;> omega⟩
  let y : Fin s.size := ⟨h+a+1, by simp [s,size] <;> omega⟩
  have hw : s.BranchAt w := fork_branch h a b ha hb
  have hw' : (f' w).val = H := fork_branch_unique H A B (branch_image hi' hf' hw)
  have hl : IsLCA s.tree w x y := fork_lca_children h a b ha hb
  have hx : w ≠ x := by intro hh; have := congrArg Fin.val hh; simp [w,x] at this
  have hy : w ≠ y := by intro hh; have := congrArg Fin.val hh; simp [w,y] at this <;> omega
  have hxy := hf' w x y hl
  have ⟨hnxy,hnyx⟩ := t.incomparable_of_lca
    (fun he => hx (hi' he)) (fun he => hy (hi' he)) hxy
  have ⟨hfx,hfy,_⟩ := (t.lca_iff (f' w) (f' x) (f' y)).mp hxy
  have hxlt := t.rel_le hfx
  have hylt := t.rel_le hfy
  have hneqx : (f' w).val ≠ (f' x).val := fun he => hx (hi' (Fin.ext he))
  have hneqy : (f' w).val ≠ (f' y).val := fun he => hy (hi' (Fin.ext he))
  have hgW : imageNat f' h = (f' w).val := by
    have hlt : h < s.size := by simp only [s,size]; omega
    rw [imageNat_eq f' (i := h) hlt]
  have hgX : imageNat f' (h+1) = (f' x).val := by
    have hlt : h+1 < s.size := by simp only [s,size]; omega
    rw [imageNat_eq f' (i := h+1) hlt]
  have hgY : imageNat f' (h+a+1) = (f' y).val := by
    have hlt : h+a+1 < s.size := by simp only [s,size]; omega
    rw [imageNat_eq f' (i := h+a+1) hlt]
  have hhandle := chain_growth (imageNat f') 0 h (by
    intro i hj
    apply imageNat_lt hi' hf'
    · simp [s,size] <;> omega
    · simp [s,size] <;> omega
    · omega
    · simp only [Nat.zero_add,s,rel] <;> omega)
  have hh : h ≤ H := by simp only [Nat.zero_add,hgW,hw'] at hhandle <;> omega
  have hlcap : (imageNat f' (h+1) ≤ H+A → a ≤ A) ∧
      (H+A < imageNat f' (h+1) → a ≤ B) := by
    apply arm_capacity hi' hf' (h+1) a ha
    · simp [s,size] <;> omega
    · intro i hj; simp only [s,rel] <;> omega
    · simp only [s,rel] <;> omega
    · rw [hgX] <;> omega
  have hrcap : (imageNat f' (h+a+1) ≤ H+A → b ≤ A) ∧
      (H+A < imageNat f' (h+a+1) → b ≤ B) := by
    apply arm_capacity hi' hf' (h+a+1) b hb
    · simp [s,size] <;> omega
    · intro i hj; simp only [s,rel] <;> omega
    · simp only [s,rel] <;> omega
    · rw [hgY] <;> omega
  rw [hgX] at hlcap
  rw [hgY] at hrcap
  simp only [t,rel] at hnxy hnyx
  refine ⟨hh,?_,?_⟩ <;> omega

theorem fork_not_path {h a b n : Nat} (hs : (Shape.fork h a b).valid) :
    ¬ Embeds (Shape.fork h a b).tree (Shape.path n).tree := by
  rintro ⟨f,hi,hf⟩
  simp only [valid] at hs
  exact path_no_branch n _ (branch_image hi hf (fork_branch h a b (by omega) (by omega)))

theorem q_not_path (n : Nat) : ¬ Embeds Shape.q.tree (Shape.path n).tree := by
  rintro ⟨f,hi,hf⟩
  exact path_no_branch n _ (branch_image hi hf q_branch_zero)

theorem q_not_fork (h a b : Nat) : ¬ Embeds Shape.q.tree (Shape.fork h a b).tree := by
  rintro ⟨f,hi,hf⟩
  have h₁ := fork_branch_unique h a b (branch_image hi hf q_branch_zero)
  have h₂ := fork_branch_unique h a b (branch_image hi hf q_branch_two)
  have he := hi (Fin.ext (h₁.trans h₂.symm))
  exact (by decide : (⟨0,by decide⟩ : Fin Shape.q.size) ≠ ⟨2,by decide⟩) he

theorem star_not_path (n : Nat) : ¬ Embeds Shape.star3.tree (Shape.path n).tree := by
  rintro ⟨f,hi,hf⟩
  -- Use the first pair of distinct branches.
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := triple_image hi hf star_triple
  exact path_no_branch n _ ⟨u,v,hu,hv,huv⟩

theorem star_not_fork (h a b : Nat) : ¬ Embeds Shape.star3.tree (Shape.fork h a b).tree := by
  rintro ⟨f,hi,hf⟩
  exact fork_no_triple h a b _ (triple_image hi hf star_triple)

theorem star_not_q : ¬ Embeds Shape.star3.tree Shape.q.tree := by
  rintro ⟨f,hi,hf⟩
  exact q_no_triple _ (triple_image hi hf star_triple)

-- The construction only uses vertices below 10^15. A single decreasing
-- integer key combines category, handle, short arm, and long arm.
def rank : Shape → Nat
  | .path n => n
  | .fork h a b => 1000000000000000000000000000000000000000000000 +
      h * 1000000000000000000000000000000 + b * 1000000000000000 + a
  | .q => 2000000000000000000000000000000000000000000000
  | .star3 => 3000000000000000000000000000000000000000000000

theorem rank_of_embedding {s t : Shape}
    (hs : s.valid) (ht : t.valid)
    (hss : s.size ≤ 1000000000000000) (hst : t.size ≤ 1000000000000000)
    (he : Embeds s.tree t.tree) : s.rank ≤ t.rank := by
  cases s with
  | path n =>
      cases t with
      | path m =>
          obtain ⟨f,hf,_⟩ := he
          have hh := Fintype.card_le_of_injective f hf
          have hh' : (Shape.path n).size ≤ (Shape.path m).size := by simpa using hh
          simp only [Shape.size] at hh'
          simp only [rank]
          omega
      | fork H A B =>
          have hss' : n+1 ≤ 1000000000000000 := by simpa [Shape.size] using hss
          simp only [rank]
          omega
      | star3 =>
          have hss' : n+1 ≤ 1000000000000000 := by simpa [Shape.size] using hss
          simp only [rank]
          omega
      | q =>
          have hss' : n+1 ≤ 1000000000000000 := by simpa [Shape.size] using hss
          simp only [rank]
          omega
  | fork h a b =>
      cases t with
      | path n => exact False.elim (fork_not_path hs he)
      | fork H A B =>
          have ⟨hh,ha,hb⟩ := fork_embedding_necessary hs ht he
          simp only [rank]
          omega
      | star3 =>
          have hss' : 1+h+a+b ≤ 1000000000000000 := by simpa [Shape.size] using hss
          simp only [rank]
          omega
      | q =>
          have hss' : 1+h+a+b ≤ 1000000000000000 := by simpa [Shape.size] using hss
          simp only [rank]
          omega
  | star3 =>
      cases t with
      | path n => exact False.elim (star_not_path n he)
      | fork h a b => exact False.elim (star_not_fork h a b he)
      | star3 => exact le_rfl
      | q => exact False.elim (star_not_q he)
  | q =>
      cases t with
      | path n => exact False.elim (q_not_path n he)
      | fork h a b => exact False.elim (q_not_fork h a b he)
      | star3 => decide
      | q => exact le_rfl

end Shape
end WeakTree3
