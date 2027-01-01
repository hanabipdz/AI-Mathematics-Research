import GrahamR.PhysicalRepeats

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The explicit packed code in the internal-table existence proof. -/
theorem internal_table_packed {C : Tail → Tail → Bool}
    (hs : ∀ u v, C u v = C v u)
    (hd : ∀ u v w z, diff u v = diff w z → C u v = C w z)
    (h0 : sampleBase C 0 = true) (h1 : sampleBase C 1 = false)
    (h2 : sampleBase C 2 = false) (u v : Tail) (huv : u ≠ v) :
    C u v = baseColor (1024 + packBase (sampleBase C)) (diff u v) := by
  let f := sampleBase C
  let k := packBase f
  obtain ⟨i,hi,hd'⟩ := baseDirs_cover u v huv
  have hc : C u v = f i := colour_of_normal hs hd hd'.symm
  have hb : baseBit (1024 + k) i.val = f i := by
    simpa only [baseBit, Nat.add_sub_cancel_left, k] using
      packBase_bits f h0 h1 h2 i
  have hj : baseColor (1024+k) (diff u v) = baseBit (1024+k) i.val := by
    unfold baseColor
    rw [← hi, baseDirs_index]
    simp only [i.isLt, ↓reduceIte]
  exact hc.trans (hb.symm.trans hj.symm)

def physicalAxisColours (F : Labels → Labels → Bool) : Fin 3 → Fin 6 → Bool :=
  fun i e => AxisColour F i (edgeNumber.symm e).val.1 (edgeNumber.symm e).val.2

theorem physicalAxisColours_both (F : Labels → Labels → Bool) (hs : SymColor F)
    (hn : ∀ i, ¬ Mono (AxisColour F i) 0 1 2 3) : BothColours (physicalAxisColours F) := by
  intro i b
  obtain ⟨e,he⟩ := axis_sorted_edge _ (fun a c => hs _ _) (hn i) b
  exact ⟨edgeNumber e, by simpa only [physicalAxisColours, Equiv.symm_apply_apply] using he⟩

def chosenEdges {col : Fin 3 → Fin 6 → Bool} (q : Choices col) : EdgeChoices :=
  fun i b => (edgeNumber.symm (if b then (q i).2.val else (q i).1.val)).val

theorem chosenEdges_colour {F : Labels → Labels → Bool}
    (q : Choices (physicalAxisColours F)) (i : Fin 3) (b : Bool) :
    AxisColour F i (chosenEdges q i b).1 (chosenEdges q i b).2 = b := by
  cases b
  · exact (q i).1.property
  · exact (q i).2.property

def tripleEdges {col : Fin 3 → Fin 6 → Bool} (hc : BothColours col)
    (j : Fin 6) (t : Triple col j) : EdgeChoices :=
  fun i b => (edgeNumber.symm (if b = walkPattern j i then (t i).val
    else (hc i b).choose)).val

theorem tripleEdges_pattern {col : Fin 3 → Fin 6 → Bool} (hc : BothColours col)
    (j : Fin 6) (t : Triple col j) (i : Fin 3) :
    tripleEdges hc j t i (walkPattern j i) = (edgeNumber.symm (t i).val).val := by
  simp only [tripleEdges, ↓reduceIte]

theorem tripleEdges_colour {F : Labels → Labels → Bool}
    (hc : BothColours (physicalAxisColours F)) (j : Fin 6)
    (t : Triple (physicalAxisColours F) j) (i : Fin 3) (b : Bool) :
    AxisColour F i (tripleEdges hc j t i b).1 (tripleEdges hc j t i b).2 = b := by
  unfold tripleEdges
  split
  · rename_i h
    exact (t i).property.trans h.symm
  · exact (hc i b).choose_spec

theorem walkColour_units (F : Labels → Labels → Bool) (ha : LabelAlignment F)
    (e : EdgeChoices) (he : ∀ i b, AxisColour F i (e i b).1 (e i b).2 = b)
    (j : Fin 6) : sampleBase (walkColour F e j) 0 = true ∧
      sampleBase (walkColour F e j) 1 = false ∧ sampleBase (walkColour F e j) 2 = false := by
  have hu (k : Fin 3) : sampleBase (walkColour F e j) (unitIndex k) = decide (k = 0) := by
    rw [walkColour_unit F ha, he, walk_flip_pattern]
  exact ⟨hu 0,hu 1,hu 2⟩

def atlasCode (F : Labels → Labels → Bool) (hc : BothColours (physicalAxisColours F))
    (j : Fin 6) (t : Triple (physicalAxisColours F) j) : Fin 1024 :=
  ⟨packBase (sampleBase (walkColour F (tripleEdges hc j t) j)), packBase_lt _⟩

theorem atlasCode_internal (F : Labels → Labels → Bool) (hs : SymColor F)
    (ha : LabelAlignment F) (hc : BothColours (physicalAxisColours F))
    (j : Fin 6) (t : Triple (physicalAxisColours F) j) (a b : Tail) (hab : a ≠ b) :
    walkColour F (tripleEdges hc j t) j a b =
      baseColor (1024 + (atlasCode F hc j t).val) (diff a b) := by
  have he := tripleEdges_colour hc j t
  have hu := walkColour_units F ha _ he j
  exact internal_table_packed (fun u v => congrArg (recolor _) (hs _ _))
    (walkColour_stable F ha _ j) hu.1 hu.2.1 hu.2.2 a b hab

theorem boolSplit_value {A : Bool → Type*} {B : Type*}
    (f : (b : Bool) → A b → B) (b : Bool) (p : A false × A true) :
    f b ((boolSplit A b p).1) = (if b then f true p.2 else f false p.1) := by
  cases b <;> rfl

theorem chosen_triple_picked {F : Labels → Labels → Bool}
    (hc : BothColours (physicalAxisColours F)) (q : Choices (physicalAxisColours F))
    (j : Fin 6) (a : Tail) :
    walkPicked (tripleEdges hc j ((choiceSplit _ j) q).1) j a =
      walkPicked (chosenEdges q) j a := by
  funext i
  have hh : (edgeNumber.symm ((((choiceSplit (physicalAxisColours F) j) q).1 i).val)).val =
      chosenEdges q i (walkPattern j i) := by
    change (edgeNumber.symm (((choiceSplit (physicalAxisColours F) j) q).1 i).val).val = _
    have hh := boolSplit_value (A := Edge (physicalAxisColours F) i)
      (fun _ z => z.val) (walkPattern j i) (q i)
    change (((choiceSplit (physicalAxisColours F) j) q).1 i).val = _ at hh
    unfold chosenEdges
    exact congrArg (fun k => (edgeNumber.symm k).val) hh
  unfold walkPicked
  rw [tripleEdges_pattern, hh]

theorem atlasCode_chosen_internal (F : Labels → Labels → Bool) (hs : SymColor F)
    (ha : LabelAlignment F) (hc : BothColours (physicalAxisColours F))
    (q : Choices (physicalAxisColours F)) (j : Fin 6) (a b : Tail) (hab : a ≠ b) :
    walkColour F (chosenEdges q) j a b =
      baseColor (1024 + (atlasCode F hc j ((choiceSplit _ j) q).1).val) (diff a b) := by
  rw [← atlasCode_internal F hs ha hc j _ a b hab]
  unfold walkColour
  rw [chosen_triple_picked, chosen_triple_picked]

/-- The normalized readings of every choice have opposite common-face bits. -/
theorem atlas_face (F : Labels → Labels → Bool) (hs : SymColor F)
    (ha : LabelAlignment F) (hc : BothColours (physicalAxisColours F))
    (q : Choices (physicalAxisColours F)) (j : Fin 6) (i : Fin 2) :
    (cycleSwapRaw (rawCode (1024 + (atlasCode F hc j ((choiceSplit _ j) q).1).val))).testBit
      (faceIndex i).val =
      !((rawCode (1024 + (atlasCode F hc (j+1) ((choiceSplit _ (j+1)) q).1).val)).testBit
        (faceIndex i).val) := by
  apply face_bits_opposite F ha (chosenEdges q) j
  · omega
  · omega
  · have := (atlasCode F hc j ((choiceSplit _ j) q).1).isLt; omega
  · have := (atlasCode F hc (j+1) ((choiceSplit _ (j+1)) q).1).isLt; omega
  · exact atlasCode_chosen_internal F hs ha hc q j
  · exact atlasCode_chosen_internal F hs ha hc q (j+1)

end
end GrahamR
