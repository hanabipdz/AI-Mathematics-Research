import GrahamR.YounPermCore
import GrahamR.YounData
import GrahamR.YounRoutesData
namespace GrahamR.Youn2026
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def GenValid (ls : Array ℕ) (j : Fin 5) (k : ℕ) : Prop :=
  let x := decode k
  let y := permV j x
  decode (ls.getD (encode y).val 0 / 2) =
      permV j (decode (ls.getD k 0 / 2)) ∧
    ls.getD (encode y).val 0 % 2 = ls.getD k 0 % 2

instance (ls : Array ℕ) (j : Fin 5) (k : ℕ) : Decidable (GenValid ls j k) := by
  unfold GenValid
  infer_instance

def genCheck (ls : Array ℕ) : Bool :=
  (List.range 5).all fun j =>
    (List.range 8192).all fun k => decide (GenValid ls ⟨j % 5, by omega⟩ k)

private theorem gen_ok : genCheck labels = true := by native_decide

theorem gen_valid (j : Fin 5) (k : Fin 8192) : GenValid labels j k.val := by
  have h := (List.all_eq_true.mp gen_ok) j.val (List.mem_range.mpr j.isLt)
  have hh := (List.all_eq_true.mp h) k.val (List.mem_range.mpr k.isLt)
  have hh' := of_decide_eq_true hh
  simpa only [Nat.mod_eq_of_lt j.isLt] using hh'

def depth (k : ℕ) : ℕ := parents.getD k 0 % 10
def parent (k : ℕ) : ℕ := parents.getD k 0 / 50
def which (k : ℕ) : Fin 5 := ⟨parents.getD k 0 / 10 % 5, by omega⟩

def RouteValid (rs ps : Array ℕ) (k : ℕ) : Prop :=
  let c := ps.getD k 0
  if c % 10 = 0 then c / 50 < 192 ∧ rs.getD (c / 50) 0 = k
  else c / 50 < 8192 ∧ ps.getD (c / 50) 0 % 10 < c % 10 ∧
    permV ⟨c / 10 % 5, by omega⟩ (decode (c / 50)) = decode k

instance (rs ps : Array ℕ) (k : ℕ) : Decidable (RouteValid rs ps k) := by
  unfold RouteValid
  infer_instance

def routeCheck (rs ps : Array ℕ) : Bool :=
  (List.range 8192).all fun k => decide (RouteValid rs ps k)

private theorem route_ok : routeCheck representatives parents = true := by native_decide

theorem route_valid (k : Fin 8192) : RouteValid representatives parents k.val :=
  of_decide_eq_true ((List.all_eq_true.mp route_ok) k.val (List.mem_range.mpr k.isLt))

end GrahamR.Youn2026
