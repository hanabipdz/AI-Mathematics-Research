import Tree3Shallow

/-! Convert the size bound for shallow binary trees into an upper bound
on bad sequences. Parent codes include the original topological numbering.
Different codes may represent isomorphic trees, which only weakens the
count. -/
open scoped BigOperators
namespace WeakTree3
namespace Openings

theorem parentCode_card_le (n : Nat) : Fintype.card (ParentCode n) ≤ n.factorial := by
  classical
  have hp : ∀ m : Nat, (∏ i : Fin m, max 1 i.val) ≤ m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]
      change (∏ i : Fin m, max 1 i.val) * max 1 m ≤ (m+1).factorial
      calc
        _ ≤ m.factorial * (m+1) := Nat.mul_le_mul ih (by omega)
        _ = (m+1).factorial := by rw [Nat.factorial_succ]; ac_rfl
  simpa only [ParentCode,Fintype.card_pi,Fintype.card_fin] using hp n

abbrev BoundedCode (N : Nat) := (n : Fin (N+1)) × ParentCode n.val

theorem boundedCode_card (N : Nat) :
    Fintype.card (BoundedCode N) ≤ (N+1) * N.factorial := by
  classical
  change Fintype.card ((n : Fin (N+1)) × ParentCode n.val) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (N+1), N.factorial := by
      apply Finset.sum_le_sum
      intro n _
      exact (parentCode_card_le n.val).trans (Nat.factorial_le (by have := n.isLt; omega))
    _ = _ := by simp

def boundedEncode (N : Nat) (T : RootedTree) (h : T.n ≤ N) : BoundedCode N :=
  ⟨⟨T.n,by omega⟩,codeOf T⟩

def boundedDecode {N : Nat} (c : BoundedCode N) : RootedTree :=
  if h : 0 < c.1.val then fromCode c.1.val h c.2 else Shape.star3.tree

theorem boundedDecode_encode (N : Nat) (T : RootedTree) (h : T.n ≤ N) :
    boundedDecode (boundedEncode N T h) = T := by
  change (if hh : 0 < T.n then fromCode T.n hh (codeOf T) else Shape.star3.tree) = T
  rw [dif_pos T.nonempty]
  exact fromCode_codeOf T

theorem bounded_bad_length {n N : Nat} (seq : Fin n → RootedTree)
    (hb : ∀ i j, i < j → ¬ Embeds (seq i) (seq j))
    (hs : ∀ i, (seq i).n ≤ N) : n ≤ (N+1) * N.factorial := by
  classical
  let f : Fin n → BoundedCode N := fun i => boundedEncode N (seq i) (hs i)
  have hi : Function.Injective f := by
    intro i j he
    have ht : seq i = seq j := by
      have hh := congrArg boundedDecode he
      simpa only [f,boundedDecode_encode] using hh
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij|hji
    · apply hb i j hij
      rw [ht]
      exact embeds_refl _
    · apply hb j i hji
      rw [ht]
      exact embeds_refl _
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at hh
  exact hh.trans (boundedCode_card N)

end Openings

-- S3 followed by the five-vertex path leaves only binary trees
-- of height at most three in the suffix.
theorem starPairBound_path : StarPairBound (.path 4) := by
  intro len seq hb hl h0 h1
  let f : Fin (len-2) → Fin len := fun i => ⟨i.val+2,by have := i.isLt; omega⟩
  let tail : Fin (len-2) → RootedTree := seq ∘ f
  have hs : ∀ i, ¬ Embeds Shape.star3.tree (tail i) := by
    intro i hi
    apply hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+2; omega)
    simpa [tail, h0] using hi
  have hp : ∀ i, ¬ Embeds (Shape.path 4).tree (tail i) := by
    intro i hi
    apply hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+2; omega)
    simpa [tail, h1] using hi
  have hh := Openings.bounded_bad_length tail
    (fun i j hij => hb.2 (f i) (f j) (by
      change i.val+2 < j.val+2
      have h : i.val < j.val := hij
      omega))
    (fun i => (tail i).shallow_binary_size (hs i) (hp i))
  have hnum : 16 * (15 : Nat).factorial + 2 ≤ TargetBound := by
    unfold TargetBound
    norm_num
  omega

end WeakTree3
