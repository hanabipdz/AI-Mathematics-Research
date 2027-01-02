import GrahamR.GlobalCompact
import GrahamR.CapacityPhysicalCore

namespace GrahamR.CompactResult
open GrahamR
attribute [local irreducible] CompactData.row
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def SlotCapacity : SlotEvent → Type
  | .inl (.inl (s,a),k) =>
      SingleCapacity a.val (CompactData.row (.inl (.inl (s,a),k))).t
        (CompactData.row (.inl (.inl (s,a),k))).d
  | .inl (.inr (s,ab),k) =>
      JointCapacity ab.val.1 ab.val.2
        (CompactData.row (.inl (.inr (s,ab),k))).t
        (CompactData.row (.inl (.inr (s,ab),k))).d
  | .inr m =>
      SingleCapacity m.2.val (CompactData.row (.inr m)).t (CompactData.row (.inr m)).d

abbrev AllSlotCapacities := (g : SlotEvent) → SlotCapacity g

section
variable {l b l₀ l₁ l₂ : ℕ}
variable {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
variable (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
variable (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
  (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
variable {χ : Vertex ((((l+b)+l₀)+l₁)+l₂) → Vertex ((((l+b)+l₀)+l₁)+l₂) → Bool}
variable (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
variable (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))

def slotEventAt (g : SlotEvent) (D : SlotCapacity g) :
    {e : PhysicalEvent (2^l) (2^b) (CompactData.row g).t (CompactData.row g).d //
      ∀ h i, e.active h i = slotActive
        (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn
          (joinWords (vertexFin l h) (vertexFin b i))) g} := by
  classical
  rcases g with ⟨e,k⟩|m
  · rcases e with ⟨s,a⟩|⟨s,ab⟩
    · let act := fun h i => slotActive
        (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn
          (joinWords (vertexFin l h) (vertexFin b i))) (.inl (.inl (s,a),k))
      have hm : ∀ h i, act h i = true →
          MatchesSlot (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn
            (joinWords (vertexFin l h) (vertexFin b i))) s.2.1 s.2.2
            (cycleCode (if s.1 then cycleSwap a.val else a.val)) := by
        intro h i hi
        simpa only [act, slotActive, Sum.elim_inl, cheapActive, decide_eq_true_eq] using hi
      refine ⟨singlePhysical hu hv hw h₀ h₁ h₂ hs hn ha s.1 s.2.1 s.2.2 a.val D act hm, ?_⟩
      intro h i
      exact congrFun (congrFun
        (singlePhysical_active hu hv hw h₀ h₁ h₂ hs hn ha s.1 s.2.1 s.2.2 a.val D act hm) h) i
    · let act := fun h i => slotActive
        (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn
          (joinWords (vertexFin l h) (vertexFin b i))) (.inl (.inr (s,ab),k))
      have hm : ∀ h i, act h i = true →
          MatchesSlot (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn
            (joinWords (vertexFin l h) (vertexFin b i))) s.1 s.2.1
            (cycleCode (cycleSwap ab.val.1)) ∧
          MatchesSlot (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn
            (joinWords (vertexFin l h) (vertexFin b i))) (s.1+1) (jointNext s)
            (cycleCode ab.val.2) := by
        intro h i hi
        simpa only [act, slotActive, Sum.elim_inl, cheapActive, decide_eq_true_eq] using hi
      refine ⟨jointPhysical hu hv hw h₀ h₁ h₂ hs hn ha s ab.val.1 ab.val.2 D act hm, ?_⟩
      intro h i
      exact congrFun (congrFun
        (jointPhysical_active hu hv hw h₀ h₁ h₂ hs hn ha s ab.val.1 ab.val.2 D act hm) h) i
  · let act := fun h i => slotActive
      (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn
        (joinWords (vertexFin l h) (vertexFin b i))) (.inr m)
    have hm : ∀ h i, act h i = true →
        MatchesSlot (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn
          (joinWords (vertexFin l h) (vertexFin b i))) m.1.1 m.1.2
          (cycleCode m.2.val) := by
      intro h i hi
      simpa only [act, slotActive, Sum.elim_inr, markActive, decide_eq_true_eq] using hi
    refine ⟨singlePhysical hu hv hw h₀ h₁ h₂ hs hn ha false m.1.1 m.1.2 m.2.val D act
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hm), ?_⟩
    intro h i
    exact congrFun (congrFun
      (singlePhysical_active hu hv hw h₀ h₁ h₂ hs hn ha false m.1.1 m.1.2 m.2.val D act
        (by simpa only [Bool.false_eq_true, ↓reduceIte] using hm)) h) i
end

section
variable {p l b l₀ l₁ l₂ : ℕ}
variable {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
variable (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
variable (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
  (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
variable {χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool}
variable (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
variable (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))

def slotEventAtCast (he : l+b = p) (g : SlotEvent) (D : SlotCapacity g) :
    {e : PhysicalEvent (2^l) (2^b) (CompactData.row g).t (CompactData.row g).d //
      ∀ h i, e.active h i = slotActive
        (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn
          ((Equiv.cast (congrArg Vertex he)) (prefixLayout l b (h,i)))) g} := by
  subst p
  exact slotEventAt hu hv hw h₀ h₁ h₂ hs hn ha g D
end

theorem slotGeometry_of_capacities (D : AllSlotCapacities) : SlotGeometryMid := by
  classical
  intro l₀ l₁ l₂ u v w hu hv hw h₀ h₁ h₂ χ hs hn ha
  let L (g : SlotEvent) := prefixLayoutAt CompactData.p (CompactData.row g).b
    (CompactData.row_ok g).2.1
  let E (g : SlotEvent) := slotEventAtCast hu hv hw h₀ h₁ h₂ hs hn ha
    (Nat.sub_add_cancel (CompactData.row_ok g).2.1) g (D g)
  refine ⟨{ events := fun g => (E g).val, agrees := ?_ }⟩
  intro x g
  have hh := (E g).property ((L g).symm x).1 ((L g).symm x).2
  have he : (Equiv.cast (congrArg Vertex (Nat.sub_add_cancel (CompactData.row_ok g).2.1)))
      (prefixLayout (CompactData.p - (CompactData.row g).b) (CompactData.row g).b
        (((L g).symm x).1, ((L g).symm x).2)) = x := by
    rw [Prod.mk.eta]
    exact (L g).apply_symm_apply x
  rw [he] at hh
  exact hh

theorem bound_of_capacities (D : AllSlotCapacities) : Nstar < tower 3 36249 :=
  boundMid_of_slots (slotGeometry_of_capacities D) CompactData.sum_cost

end
end GrahamR.CompactResult
