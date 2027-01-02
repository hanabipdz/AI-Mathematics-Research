import GrahamR.YounBase
namespace GrahamR.Youn2026
def L (w : Vertex 13) : Vertex 13 := decode (ell (encode w).val)
def S (w : Vertex 13) : Bool := sign (encode w).val

theorem dot_L (x y : Vertex 13) :
    bit (parity (ell (encode x).val &&& (encode y).val)) = dot (L x) y := by
  have h := parity_dot (⟨ell (encode x).val, ell_lt (encode x)⟩ : Fin 8192) (encode y)
  simpa only [L, decode_encode] using h

theorem encode_inj : Function.Injective encode :=
  (show Function.LeftInverse (fun k : Fin 8192 => decode k.val) encode from decode_encode).injective

theorem encode_vz : (encode (vz : Vertex 13)).val = 0 := by native_decide

theorem encode_nonzero {x : Vertex 13} (hx : x ≠ vz) : (encode x).val ≠ 0 := by
  intro h
  apply hx
  apply encode_inj
  apply Fin.ext
  simpa only [encode_vz] using h

theorem encode_disjoint (u v : Vertex 13) (h : ∀ i, (u i && v i) = false) :
    (encode u).val &&& (encode v).val = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.zero_testBit]
  by_cases hi : i < 13
  · have hu := congrFun (decode_encode u) (⟨i,hi⟩ : Fin 13)
    have hv := congrFun (decode_encode v) (⟨i,hi⟩ : Fin 13)
    change ((encode u).val.testBit i && (encode v).val.testBit i) = false
    rw [show (encode u).val.testBit i = u ⟨i,hi⟩ from hu,
        show (encode v).val.testBit i = v ⟨i,hi⟩ from hv]
    exact h _
  · have hp : 8192 ≤ 2^i := by
      change (2:ℕ)^13 ≤ 2^i
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hu : (encode u).val.testBit i = false :=
      Nat.testBit_lt_two_pow ((encode u).isLt.trans_le hp)
    simp [hu]

end GrahamR.Youn2026
