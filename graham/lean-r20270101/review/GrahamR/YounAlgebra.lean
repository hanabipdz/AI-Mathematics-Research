import GrahamR.Geometry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
namespace GrahamR.Youn2026
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def vx {n : ℕ} (x y : Vertex n) : Vertex n := fun i => x i ^^ y i
def vz {n : ℕ} : Vertex n := fun _ => false
def bit (b : Bool) : ZMod 2 := if b then 1 else 0
def dot {n : ℕ} (x y : Vertex n) : ZMod 2 := ∑ i, bit (x i && y i)

theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp [bit] at *

theorem vx_assoc {n : ℕ} (a b c : Vertex n) : vx (vx a b) c = vx a (vx b c) := by
  funext i
  exact Bool.xor_assoc _ _ _

theorem vx_comm {n : ℕ} (a b : Vertex n) : vx a b = vx b a := by
  funext i
  exact Bool.xor_comm _ _

theorem vx_self {n : ℕ} (a : Vertex n) : vx a a = vz := by
  funext i
  exact Bool.xor_self _

theorem vx_zero {n : ℕ} (a : Vertex n) : vx a vz = a := by
  funext i
  exact Bool.xor_false _

theorem vx_cancel {n : ℕ} (a b : Vertex n) : vx a (vx a b) = b := by
  rw [← vx_assoc, vx_self, vx_comm (vz : Vertex n), vx_zero]

theorem dot_symm {n : ℕ} (a b : Vertex n) : dot a b = dot b a := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  rw [Bool.and_comm]

theorem dot_vx_left {n : ℕ} (a b c : Vertex n) :
    dot (vx a b) c = dot a c + dot b c := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change bit ((a i ^^ b i) && c i) = bit (a i && c i) + bit (b i && c i)
  cases a i <;> cases b i <;> cases c i <;> decide

theorem dot_vx_right {n : ℕ} (a b c : Vertex n) :
    dot a (vx b c) = dot a b + dot a c := by
  rw [dot_symm a, dot_vx_left, dot_symm b a, dot_symm c a]

def encode (x : Vertex 13) : Fin 8192 :=
  finFunctionFinEquiv (fun i => finTwoEquiv.symm (x i))

def decode (k : ℕ) : Vertex 13 := fun i => k.testBit i.val

theorem decode_encode : ∀ x : Vertex 13, decode (encode x).val = x := by
  native_decide

theorem encode_decode : ∀ k : Fin 8192, encode (decode k.val) = k := by
  native_decide

theorem encode_vx (x y : Vertex 13) :
    (encode (vx x y)).val = (encode x).val ^^^ (encode y).val := by
  let k : Fin 8192 := ⟨(encode x).val ^^^ (encode y).val,
    Nat.xor_lt_two_pow (n := 13) (encode x).isLt (encode y).isLt⟩
  have hk : decode k.val = vx x y := by
    funext i
    have hx := congrFun (decode_encode x) i
    have hy := congrFun (decode_encode y) i
    change ((encode x).val ^^^ (encode y).val).testBit i.val = _
    rw [Nat.testBit_xor]
    exact congrArg₂ Bool.xor hx hy
  have hh := encode_decode k
  rw [hk] at hh
  exact congrArg Fin.val hh

def parity (k : ℕ) : Bool :=
  let a := k ^^^ (k >>> 8)
  let b := a ^^^ (a >>> 4)
  let c := b ^^^ (b >>> 2)
  (c ^^^ (c >>> 1)).bodd

theorem parity_decode : ∀ k : Fin 8192,
    bit (parity k.val) = dot (decode k.val) (fun _ => true) := by
  native_decide

theorem parity_dot (a b : Fin 8192) :
    bit (parity (a.val &&& b.val)) = dot (decode a.val) (decode b.val) := by
  have hlt : a.val &&& b.val < 8192 := Nat.and_lt_two_pow _ (n := 13) b.isLt
  rw [parity_decode ⟨_, hlt⟩]
  unfold dot decode
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_land, Bool.and_true]

theorem parity_encoded (a b : Fin 8192) :
    bit (parity (a.val &&& b.val)) = dot (decode a.val) (decode b.val) :=
  parity_dot a b

end GrahamR.Youn2026
