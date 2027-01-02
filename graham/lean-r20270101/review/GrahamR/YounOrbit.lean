import GrahamR.YounPermCheck
namespace GrahamR.Youn2026
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def Good (u v : Vertex 13) : Prop :=
  ¬ (dot (L u) v = 0 ∧ dot (L v) u = 0 ∧ dot (L (vx u v)) u = 0 ∧
    (L u = L v → S u = S v) ∧ (L u = L (vx u v) → S u = S (vx u v)) ∧
    (L v = L (vx u v) → S v = S (vx u v)))

theorem parity_false_of_dot (x y : Vertex 13) (h : dot (L x) y = 0) :
    parity (ell (encode x).val &&& (encode y).val) = false := by
  apply bit_inj
  rw [dot_L, h]
  rfl

theorem unequal_test (x y : Vertex 13) (h : L x = L y → S x = S y) :
    ((ell (encode x).val == ell (encode y).val) &&
      (sign (encode x).val != sign (encode y).val)) = false := by
  by_cases he : ell (encode x).val = ell (encode y).val
  · have hs : sign (encode x).val = sign (encode y).val := h (congrArg decode he)
    simp [he, hs]
  · simp [he]

theorem good_of_testPair (u v : Vertex 13)
    (ht : testPair (encode u).val (encode v).val = true) : Good u v := by
  rintro ⟨h1,h2,h3,hs1,hs2,hs3⟩
  change (parity (ell (encode u).val &&& (encode v).val) ||
    parity (ell (encode v).val &&& (encode u).val) ||
    parity (ell ((encode u).val ^^^ (encode v).val) &&& (encode u).val) ||
    ((ell (encode u).val == ell (encode v).val) && (sign (encode u).val != sign (encode v).val)) ||
    ((ell (encode u).val == ell ((encode u).val ^^^ (encode v).val)) &&
      (sign (encode u).val != sign ((encode u).val ^^^ (encode v).val))) ||
    ((ell (encode v).val == ell ((encode u).val ^^^ (encode v).val)) &&
      (sign (encode v).val != sign ((encode u).val ^^^ (encode v).val)))) = true at ht
  rw [← encode_vx u v] at ht
  simp only [parity_false_of_dot _ _ h1, parity_false_of_dot _ _ h2,
    parity_false_of_dot _ _ h3, unequal_test _ _ hs1, unequal_test _ _ hs2,
    unequal_test _ _ hs3, Bool.false_or] at ht
  exact Bool.noConfusion ht

theorem good_perm (j : Fin 5) {u v : Vertex 13} (h : Good u v) :
    Good (permV j u) (permV j v) := by
  intro hb
  apply h
  simpa only [← permV_vx, L_perm, dot_permV, S_perm, (permV_inj j).eq_iff] using hb

def RowGood (u : Vertex 13) : Prop :=
  ∀ v : Vertex 13, u ≠ vz → v ≠ vz → (∀ i, (u i && v i) = false) → Good u v

theorem row_perm (j : Fin 5) (u : Vertex 13) (h : RowGood u) : RowGood (permV j u) := by
  intro v hu hv hd
  obtain ⟨v', he⟩ := permV_surj j v
  subst v
  exact good_perm j (h v' (permV_nonzero_reflect j hu)
    (permV_nonzero_reflect j hv) (permV_disjoint_reflect j u v' hd))

theorem row_root (k : Fin 8192) (i : Fin 192)
    (he : representatives.getD i.val 0 = k.val) : RowGood (decode k.val) := by
  intro v hu hv hd
  have hk : (encode (decode k.val)).val = k.val := congrArg Fin.val (encode_decode k)
  have hu' : k.val ≠ 0 := by simpa only [hk] using encode_nonzero hu
  have ht := rep_pair_ok i (encode v) (by rw [he]; exact hu') (encode_nonzero hv)
    (by rw [he]; simpa only [hk] using encode_disjoint (decode k.val) v hd)
  apply good_of_testPair
  simpa only [encode_decode, he] using ht

theorem row_all (k : Fin 8192) : RowGood (decode k.val) := by
  have hh : ∀ d : ℕ, ∀ k : Fin 8192, depth k.val = d → RowGood (decode k.val) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro k hk
      have rv := route_valid k
      change (if depth k.val = 0 then parent k.val < 192 ∧
        representatives.getD (parent k.val) 0 = k.val
        else parent k.val < 8192 ∧ depth (parent k.val) < depth k.val ∧
          permV (which k.val) (decode (parent k.val)) = decode k.val) at rv
      by_cases hz : depth k.val = 0
      · rw [if_pos hz] at rv
        exact row_root k ⟨parent k.val, rv.1⟩ rv.2
      · rw [if_neg hz] at rv
        obtain ⟨hp, hd, he⟩ := rv
        have hlt : depth (parent k.val) < d := by simpa only [hk] using hd
        have hr := ih _ hlt (⟨parent k.val, hp⟩ : Fin 8192) rfl
        rw [← he]
        exact row_perm _ _ hr
  exact hh _ k rfl

theorem good_all (u v : Vertex 13) (hu : u ≠ vz) (hv : v ≠ vz)
    (hd : ∀ i, (u i && v i) = false) : Good u v := by
  have h := row_all (encode u)
  rw [decode_encode] at h
  exact h v hu hv hd

end GrahamR.Youn2026
