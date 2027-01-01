import GrahamR.PhysicalSlotCover

namespace GrahamR
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local irreducible] cycleBlockedSingle cycleBlockedPair cycleMark
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem sum_second {A B : Type*} [Fintype A] [Fintype B] (f : B → ℕ) :
    (∑ x : A × B, f x.2) = Fintype.card A * ∑ y : B, f y := by
  rw [Fintype.sum_prod_type]
  simp

def slotFn (f : CycleNode → ℕ) (h : CycleNode → CycleNode → ℕ) : SlotEvent → ℕ
  | .inl (.inl (_,a),_) => f a.val
  | .inl (.inr (_,ab),_) => h ab.val.1 ab.val.2
  | .inr a => f a.2.val

private def cheapFn (f : CycleNode → ℕ) (h : CycleNode → CycleNode → ℕ) : CheapEvent → ℕ
  | .inl (_,a) => f a.val
  | .inr (_,ab) => h ab.val.1 ab.val.2

private theorem cheap_sum (f : CycleNode → ℕ) (h : CycleNode → CycleNode → ℕ) :
    (∑ x : CheapEvent, cheapFn f h x) =
      2592 * (∑ a : {a : CycleNode // cycleBlockedSingle a = true}, f a.val) +
      6480 * (∑ a : {ab : CycleNode × CycleNode // cycleBlockedPair ab.1 ab.2 = true},
        h a.val.1 a.val.2) := by
  have hs := sum_second (A := SingleSlot)
    (fun a : {a : CycleNode // cycleBlockedSingle a = true} => f a.val)
  have hj := sum_second (A := JointSlot)
    (fun a : {ab : CycleNode × CycleNode // cycleBlockedPair ab.1 ab.2 = true} =>
      h a.val.1 a.val.2)
  have hs' : (∑ x : CheapSingle, f x.2.val) = _ :=
    hs.trans (congrArg (fun n => n * _) singleSlot_card)
  have hj' : (∑ x : CheapJoint, h x.2.val.1 x.2.val.2) = _ :=
    hj.trans (congrArg (fun n => n * _) jointSlot_card)
  exact (Fintype.sum_sum_type (cheapFn f h)).trans (congrArg₂ (· + ·) hs' hj')

theorem slotFn_sum (f : CycleNode → ℕ) (h : CycleNode → CycleNode → ℕ) :
    (∑ x : SlotEvent, slotFn f h x) =
      15 * (2592 * (∑ a : {a : CycleNode // cycleBlockedSingle a = true}, f a.val) +
        6480 * (∑ a : {ab : CycleNode × CycleNode // cycleBlockedPair ab.1 ab.2 = true},
          h a.val.1 a.val.2)) +
        1296 * (∑ a : {a : CycleNode // cycleMark a = true}, f a.val) := by
  have hm := sum_second (A := Fin 6 × PhysicalTriple)
    (fun a : {a : CycleNode // cycleMark a = true} => f a.val)
  have hm' : (∑ a : MarkEvent, f a.2.val) = _ :=
    hm.trans (congrArg (fun n => n * _) markedSlot_card)
  have hh : (∑ a : CheapEvent × Fin 15, slotFn f h (.inl a)) =
      15 * (∑ a : CheapEvent, cheapFn f h a) := by
    calc
      _ = ∑ a : Fin 15 × CheapEvent, cheapFn f h a.2 := by
        rw [← Equiv.sum_comp (Equiv.prodComm (Fin 15) CheapEvent)]
        apply Finset.sum_congr rfl
        intro x hx
        rcases x with ⟨k, e⟩
        cases e <;> rfl
      _ = _ := sum_second (A := Fin 15) _
  calc
    _ = (∑ a : CheapEvent × Fin 15, slotFn f h (.inl a)) +
        (∑ a : MarkEvent, f a.2.val) := Fintype.sum_sum_type _
    _ = _ := by rw [hh, cheap_sum, hm']

end
end GrahamR
