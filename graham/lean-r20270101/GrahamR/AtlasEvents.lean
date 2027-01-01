import GrahamR.AtlasSlots

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev AtlasCodes (col : Fin 3 → Fin 6 → Bool) :=
  (j : Fin 6) → Triple col j → ℕ

def MatchesSlot {col : Fin 3 → Fin 6 → Bool} (code : AtlasCodes col)
    (j : Fin 6) (k : PhysicalTriple) (c : ℕ) : Prop :=
  ∃ t : Triple col j, tripleKey t = k ∧ code j t = c

abbrev CheapSingle := SingleSlot × {a : CycleNode // cycleBlockedSingle a = true}
abbrev CheapJoint := JointSlot ×
  {ab : CycleNode × CycleNode // cycleBlockedPair ab.1 ab.2 = true}
abbrev CheapEvent := CheapSingle ⊕ CheapJoint
abbrev MarkEvent := (Fin 6 × PhysicalTriple) × {a : CycleNode // cycleMark a = true}

def cheapActive {col : Fin 3 → Fin 6 → Bool} (code : AtlasCodes col) : CheapEvent → Bool
  | .inl (s,a) => decide (MatchesSlot code s.2.1 s.2.2
      (cycleCode (if s.1 then cycleSwap a.val else a.val)))
  | .inr (s,ab) => decide (MatchesSlot code s.1 s.2.1 (cycleCode (cycleSwap ab.val.1)) ∧
      MatchesSlot code (s.1+1) (jointNext s) (cycleCode ab.val.2))

def markActive {col : Fin 3 → Fin 6 → Bool} (code : AtlasCodes col) (m : MarkEvent) : Bool :=
  decide (MatchesSlot code m.1.1 m.1.2 (cycleCode m.2.val))

/-- The concrete event labels have the same multiplicities used in the
    budget. Their activation is stated entirely in terms of physical triples. -/
theorem atlas_slots_cover (col : Fin 3 → Fin 6 → Bool) (hc : BothColours col)
    (code : AtlasCodes col) (a : (j : Fin 6) → Triple col j → CycleNode)
    (ha : ∀ j t, cycleCode (a j t) = code j t)
    (hf : ∀ q : Choices col, ∀ j (i : Fin 2),
      (cycleSwapRaw (cycleCode (a j ((choiceSplit col j) q).1))).testBit (faceIndex i).val =
        !((cycleCode (a (j+1) ((choiceSplit col (j+1)) q).1)).testBit (faceIndex i).val)) :
    15 ≤ 15 * (Finset.univ.filter fun e => cheapActive code e = true).card +
      (Finset.univ.filter fun m => markActive code m = true).card := by
  classical
  let ma (j : Fin 6) (t : Triple col j) := a j t
  have hm : (Σ j : Fin 6, {t : Triple col j // cycleMark (a j t) = true}) ↪
      {m : MarkEvent // markActive code m = true} := by
    refine ⟨(fun z => ⟨((z.1,tripleKey z.2.val),⟨a z.1 z.2.val,z.2.property⟩),?_⟩),?_⟩
    · simp only [markActive, decide_eq_true_eq]
      exact ⟨_,rfl,(ha _ _).symm⟩
    · rintro ⟨j,t⟩ ⟨k,s⟩ h
      have hj : j = k := congrArg (fun z : {m : MarkEvent // markActive code m = true} => z.val.1.1) h
      subst k
      have ht : tripleKey t.val = tripleKey s.val :=
        congrArg (fun z : {m : MarkEvent // markActive code m = true} => z.val.1.2) h
      have he : t = s := Subtype.ext (funext fun i => Subtype.ext (congrFun ht i))
      subst s
      rfl
  apply atlas_event_count col hc a hf (cheapActive code) (markActive code) ?_ hm
  intro q j h
  let t := ((choiceSplit col j) q).1
  let s := ((choiceSplit col (j+1)) q).1
  let u := a j t
  let v := a (j+1) s
  change BlockedStep u v at h
  rcases h with hp|hs|hs
  · let slot := choiceJointSlot col q j
    let ev : CheapEvent := .inr (slot,⟨(cycleSwap u,v),hp⟩)
    refine ⟨ev,?_⟩
    simp only [ev, cheapActive, decide_eq_true_eq]
    constructor
    · exact ⟨t,rfl,by
        change code j t = cycleCode (cycleSwap (cycleSwap u))
        rw [cycle_swap_involutive, ha]⟩
    · refine ⟨s,?_,?_⟩
      · exact (choiceJointSlot_next col q j).symm
      · exact (ha _ _).symm
  · let ev : CheapEvent := .inl ((true,j,tripleKey t),⟨cycleSwap u,hs⟩)
    refine ⟨ev,?_⟩
    simp only [ev, cheapActive, decide_eq_true_eq, ↓reduceIte]
    exact ⟨t,rfl,by
      change code j t = cycleCode (cycleSwap (cycleSwap u))
      rw [cycle_swap_involutive, ha]⟩
  · let ev : CheapEvent := .inl ((false,j+1,tripleKey s),⟨v,hs⟩)
    refine ⟨ev,?_⟩
    simp only [ev, cheapActive, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨s,rfl,(ha _ _).symm⟩

end
end GrahamR
