import Graham.Counting
import Graham.LocalCounting
import Graham.Coordinates
import Graham.RealGap
import Graham.ThreeBlocks
import Graham.WordTypes
import Graham.RawAxisChecks
import Graham.TailEmbedding

set_option maxHeartbeats 2000000

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham


def wordTriple {p : ℕ} {L : Fin 3 → ℕ} (x : Vertex p)
    (u : Vertex (L 0)) (v : Vertex (L 1)) (w : Vertex (L 2)) : Words p L :=
  (x, Fin.cons u (Fin.cons v (Fin.cons w (fun i => Fin.elim0 i))))

def choiceTriple {p : ℕ} (u : Fin 2 → Vertex (blockLength p 0))
    (v : Fin 4 → Vertex (blockLength p 1)) (w : Fin 4 → Vertex (blockLength p 2)) :
    ChoiceWords p :=
  Fin.cons u (Fin.cons v (Fin.cons w (fun i => Fin.elim0 i)))

theorem chosen_triple {p : ℕ} (u : Fin 2 → Vertex (blockLength p 0))
    (v : Fin 4 → Vertex (blockLength p 1)) (w : Fin 4 → Vertex (blockLength p 2))
    (x : Vertex p) (a : (i : Fin 3) → Fin (arity i)) :
    chosen (choiceTriple u v w) x a =
      wordTriple x (u (a 0)) (v (a 1)) (w (a 2)) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

/-- Backward selection of the third, second and first word blocks.
    Diagonal colours are fixed to avoid counting loops as edges. -/
theorem select_words (p : ℕ) (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (hs : SymColor χ) (hd : ∀ x, χ x x = false) :
    ∃ s : ChoiceWords p, StableWords co χ s := by
  classical
  let C (a b : BlockPoint (Vertex p) (blockLength p 0)
      (blockLength p 1) (blockLength p 2)) :=
    χ (co.assemble (wordTriple a.1 a.2.1 a.2.2.1 a.2.2.2))
      (co.assemble (wordTriple b.1 b.2.1 b.2.2.1 b.2.2.2))
  have h₀ : (Fintype.card (Vertex p × Fin 4 × Fin 4)).choose 2 < blockLength p 0 := by
    have he : Fintype.card (Vertex p × Fin 4 × Fin 4) = 16 * 2^p := by
      simp [Vertex, Fintype.card_prod, Fintype.card_fun]; ring
    rw [he]
    change (16 * 2^p).choose 2 < (16 * 2^p).choose 2 + 1
    omega
  have h₁ : 4 * ((Fintype.card
      (Vertex p × Vertex (blockLength p 0) × Fin 4)).choose 2) + 4 ≤ blockLength p 1 := by
    have he : Fintype.card (Vertex p × Vertex (blockLength p 0) × Fin 4) =
        4 * 2^(after p 1) := by
      simp [Vertex, Fintype.card_prod, Fintype.card_fun, after, blockLength, pow_add]
      ring
    rw [he]
    change 4 * ((4 * 2^(after p 1)).choose 2) + 4 ≤
      blockSize 1 (after p 1)
    simp [blockSize]
  have h₂ : 4 * ((Fintype.card
      (Vertex p × Vertex (blockLength p 0) × Vertex (blockLength p 1))).choose 2) + 4 ≤
      blockLength p 2 := by
    have he : Fintype.card (Vertex p × Vertex (blockLength p 0) ×
          Vertex (blockLength p 1)) = 2^(after p 2) := by
      simp only [Vertex, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      change 2^p * (2^(blockSize 0 p) * 2^(blockSize 1 (p + blockSize 0 p))) =
        2^(p + blockSize 0 p + blockSize 1 (p + blockSize 0 p))
      simp only [pow_add]
      ring
    rw [he]
    change 4 * ((2^(after p 2)).choose 2) + 4 ≤ blockSize 2 (after p 2)
    simp [blockSize]
  obtain ⟨u,v,w,hu,hv,hw,hrv,hrw,hstab⟩ := three_block_selection C
    (fun a b => hs _ _) (fun a => hd _) h₀ h₁ h₂
  let s := choiceTriple u v w
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact ⟨⟨0, by decide⟩,⟨1, by decide⟩,⟨2, by decide⟩,⟨3, by decide⟩,hrv⟩
    · exact ⟨⟨0, by decide⟩,⟨1, by decide⟩,⟨2, by decide⟩,⟨3, by decide⟩,hrw⟩
  · intro x y a b a' b' hh
    have ha : ∀ i, Aligned (a i) (b i) (a' i) (b' i) := hh
    have he := hstab x y (a 0) (a' 0) (a 1) (a' 1) (a 2) (a' 2)
      (b 0) (b' 0) (b 1) (b' 1) (b 2) (b' 2) (ha 0) (ha 1) (ha 2)
    simpa only [s, chosen_triple] using he

/-- A finite record for every fixed t-subset of slices. The geometric
    construction maps each retained pair record to one of D possibilities. -/
structure GridSkeleton where
  classify : Fin (2^budgetP) → Option ↥selectedGroups
  exceptionalBound : (Finset.univ.filter fun x => classify x = none).card ≤ exceptional
  layout : (g : ↥selectedGroups) →
    Fin (2^(budgetP-(rowFor g).b)) × Fin (2^(rowFor g).b) ≃ Fin (2^budgetP)
  record : (g : ↥selectedGroups) → (s : Finset (Fin (2^(rowFor g).b))) →
    s.card = (rowFor g).t →
    {x : Fin (2^(budgetP-(rowFor g).b)) //
      ∀ i ∈ s, classify (layout g (x,i)) = some g} →
      PairIndex (rowFor g).t → Fin (rowFor g).D
  record_injective : ∀ g s h, Function.Injective (record g s h)

def GridSkeleton.toReduction (w : GridSkeleton) : GridReduction budgetP := by
  classical
  refine ⟨w.classify, w.exceptionalBound, w.layout, ?_⟩
  intro g s hs
  have h := position_bound (rowFor g).t (rowFor g).D
    (w.record g s hs) (w.record_injective g s hs)
  simpa [Fintype.card_subtype] using h

def rawModel (a : RawBase) : BaseData :=
  { g := rawId a, compareMask := a.mask, nVars := 0, formula := []
    horizontal0 := [], horizontal1 := [], covers := [] }

def RawBounds : Prop :=
  ∀ a ∈ rawBases, ∀ e m, capacityFor a e = some m → LocalBound (rawModel a) e m

theorem capacityFor_spec (a : RawBase) (e : Bool) (m : ℕ)
    (h : capacityFor a e = some m) :
    ∃ b ∈ allBases, b.g = a.representative ∧
      ∃ c ∈ b.covers, c.bit = e ∧ c.bound = m := by
  unfold capacityFor at h
  cases hb : allBases.find? (fun b => b.g == a.representative) with
  | none => simp [hb] at h
  | some b =>
    cases hc : b.covers.find? (fun c => c.bit == e) with
    | none => simp [hb, hc] at h
    | some c =>
      have hb' : b.g = a.representative := by simpa using List.find?_some hb
      have hc' : c.bit = e := by simpa using List.find?_some hc
      have hm : c.bound = m := by simpa [hb, hc] using h
      exact ⟨b, List.mem_of_find?_eq_some hb, hb', c,
        List.mem_of_find?_eq_some hc, hc', hm⟩

theorem localBound_transport {a b : BaseData} (hg : a.g = b.g)
    (hm : a.compareMask = b.compareMask) {e : Bool} {m : ℕ}
    (h : LocalBound a e m) : LocalBound b e m := by
  simpa only [LocalBound, hg, hm] using h

theorem raw_bound_aligned
    (h : ∀ b ∈ allBases, ∀ c ∈ b.covers, LocalBound b c.bit c.bound)
    (a : RawBase) (e : Bool) (m : ℕ) (hc : capacityFor a e = some m)
    (ha : rawId a = a.representative)
    (hm : ∀ b ∈ allBases, b.g = a.representative → b.compareMask = a.mask) :
    LocalBound (rawModel a) e m := by
  obtain ⟨b,hb,hbg,c,hc',hce,hcm⟩ := capacityFor_spec a e m hc
  have hh := h b hb c hc'
  rw [hce, hcm] at hh
  exact localBound_transport (a := b) (b := rawModel a)
    (by simpa [rawModel, ha] using hbg)
    (by simpa [rawModel] using hm b hb hbg) hh


theorem raw_bounds_of_certified
    (h : ∀ b ∈ allBases, ∀ c ∈ b.covers, LocalBound b c.bit c.bound) :
    RawBounds := by
  intro a ha e m hc
  obtain ⟨b,hb,hbg,c,hc',hce,hcm⟩ := capacityFor_spec a e m hc
  have hh := axisValid_of_checks (rawAxes_correct a ha)
  have hv : AxisValid b.g b.compareMask (rawModel a).g (rawModel a).compareMask
      (rawAxes a.code) := by
    rw [← representativeMask_correct b hb, hbg]
    exact hh
  have hl := h b hb c hc'
  rw [hce, hcm] at hl
  exact localBound_axis hv hl

/-- All feasible mixed-unit bases occur in the transcribed raw table. -/
theorem raw_exhaustive (k : Fin 1024)
    (h : (profiles (1024+k.val)).Nonempty) :
    ∃ a ∈ rawBases, a.code = 1+8*k.val :=
  raw_exhaustive_proved k h

def GroupCollision (g : ↥selectedGroups) : Prop :=
  let t := (rowFor g).t
  match g.val.2 with
  | (.AB, a, b) => ∃ x ∈ rawBases, ∃ y ∈ rawBases,
      x.code = a ∧ y.code = b ∧ PairedCollision (rawModel x) (rawModel y) t
  | (.A, a, _) => ∃ x ∈ rawBases, x.code = a ∧ SingleCollision (rawModel x) t
  | (.B, _, b) => ∃ y ∈ rawBases, y.code = b ∧ SingleCollision (rawModel y) t

theorem raw_find (x : RawBase) (hx : x ∈ rawBases) :
    rawBases.find? (fun y => y.code == x.code) = some x := by
  have hn : (rawBases.map RawBase.code).Nodup := by native_decide
  have hs : (rawBases.find? (fun y => y.code == x.code)).isSome = true :=
    List.find?_isSome.mpr ⟨x,hx,by simp⟩
  cases he : rawBases.find? (fun y => y.code == x.code) with
  | none => simp [he] at hs
  | some y =>
    have hy := List.mem_of_find?_eq_some he
    have hc : y.code = x.code := by simpa using List.find?_some he
    have : y = x := List.inj_on_of_nodup_map hn hy hx hc
    subst y
    rfl

/-- The chosen group has too few available slices for a collision. -/
theorem group_collision_impossible (hp : PolicyCorrect) (hr : RawBounds)
    (g : ↥selectedGroups) : ¬ GroupCollision g := by
  classical
  intro h
  have hv := rowFor_values hp g
  rcases hg : g.val with ⟨tag,mode,a,b⟩
  cases mode with
  | AB =>
    simp only [GroupCollision, hg] at h
    obtain ⟨x,hx,y,hy,hxa,hyb,hcol⟩ := h
    have hv' : choiceValues .AB x y = some ((rowFor g).t, (rowFor g).D) := by
      simpa only [hg, ← hxa, ← hyb, groupValues, raw_find x hx, raw_find y hy,
        Option.bind_some] using hv
    cases hu : capacityFor x true with
    | none => simp [choiceValues, hu] at hv'
    | some u =>
      cases hw : capacityFor y true with
      | none => simp [choiceValues, hu, hw] at hv'
      | some v =>
        have ht : (rowFor g).t = u+v+1 := by
          have hh := hv'
          simp [choiceValues, hu, hw] at hh
          exact hh.1.symm
        exact paired_collision_impossible (hr x hx true u hu) (hr y hy true v hw)
          (by omega : u+v < (rowFor g).t) hcol
  | A =>
    simp only [GroupCollision, hg] at h
    obtain ⟨x,hx,hxa,hcol⟩ := h
    have hv' : choiceValues .A x x = some ((rowFor g).t, (rowFor g).D) := by
      simpa only [hg, ← hxa, groupValues, raw_find x hx, Option.bind_some] using hv
    cases hu : capacityFor x true with
    | none => simp [choiceValues, hu] at hv'
    | some u =>
      cases hw : capacityFor x false with
      | none => simp [choiceValues, hu, hw] at hv'
      | some v =>
        have ht : (rowFor g).t = u+v+1 := by
          have hh := hv'
          simp [choiceValues, hu, hw] at hh
          exact hh.1.symm
        exact single_collision_impossible (hr x hx false v hw) (hr x hx true u hu)
          (by omega : v+u < (rowFor g).t) hcol
  | B =>
    simp only [GroupCollision, hg] at h
    obtain ⟨y,hy,hyb,hcol⟩ := h
    have hv' : choiceValues .B y y = some ((rowFor g).t, (rowFor g).D) := by
      simpa only [hg, ← hyb, groupValues, raw_find y hy, Option.bind_some] using hv
    cases hu : capacityFor y true with
    | none => simp [choiceValues, hu] at hv'
    | some u =>
      cases hw : capacityFor y false with
      | none => simp [choiceValues, hu, hw] at hv'
      | some v =>
        have ht : (rowFor g).t = u+v+1 := by
          have hh := hv'
          simp [choiceValues, hu, hw] at hh
          exact hh.1.symm
        exact single_collision_impossible (hr y hy false v hw) (hr y hy true u hu)
          (by omega : v+u < (rowFor g).t) hcol

/-- The geometric stage constructs records and shows that equal records
    would realize one of the mode-specific collisions. -/
structure SeparationData where
  classify : Fin (2^budgetP) → Option ↥selectedGroups
  exceptionalBound : (Finset.univ.filter fun x => classify x = none).card ≤ exceptional
  layout : (g : ↥selectedGroups) →
    Fin (2^(budgetP-(rowFor g).b)) × Fin (2^(rowFor g).b) ≃ Fin (2^budgetP)
  trace : (g : ↥selectedGroups) → (s : Finset (Fin (2^(rowFor g).b))) →
    s.card = (rowFor g).t →
    {x : Fin (2^(budgetP-(rowFor g).b)) //
      ∀ i ∈ s, classify (layout g (x,i)) = some g} →
      PairIndex (rowFor g).t → Fin (rowFor g).D
  collision : ∀ g s hs x y, x ≠ y → trace g s hs x = trace g s hs y →
    GroupCollision g

def SeparationData.toSkeleton (w : SeparationData)
    (hp : PolicyCorrect) (hr : RawBounds) : GridSkeleton where
  classify := w.classify
  exceptionalBound := w.exceptionalBound
  layout := w.layout
  record := w.trace
  record_injective := by
    intro g s hs x y h
    by_contra hn
    exact group_collision_impossible hp hr g (w.collision g s hs x y hn h)

/-- Construct the two tail cubes, the raw-type partition, the per-group
    horizontal/slice layouts, and the projected records. See HANDOFF_ZH.md
    for the individual geometric obligations. -/
theorem separation_of_selection
    (co : WordCoordinates budgetP)
    (χ : Vertex (after budgetP 3) → Vertex (after budgetP 3) → Bool)
    (hs : SymColor χ) (hf : ¬ HasMonoRect χ)
    (s : ChoiceWords budgetP) (hsel : StableWords co χ s)
    (hpol : PolicyCorrect) (hraw : RawBounds) :
    Nonempty SeparationData := by
  sorry

theorem forces_after : Forces (after budgetP 3) := by
  classical
  intro χ hs
  by_contra hn
  have hf : ¬ HasMonoRect χ :=
    fun h => hn ((monoPlane_iff_monoRect hs).2 h)
  let χ₀ : Vertex (after budgetP 3) → Vertex (after budgetP 3) → Bool :=
    fun x y => if x = y then false else χ x y
  have hs₀ : SymColor χ₀ := by
    intro x y
    by_cases h : x = y
    · subst y; rfl
    · simp [χ₀, h, Ne.symm h, hs x y]
  have hd₀ : ∀ x, χ₀ x x = false := by intro x; simp [χ₀]
  have he₀ : ∀ x y, x ≠ y → χ₀ x y = χ x y := by
    intro x y h
    simp [χ₀, h]
  have hf₀ : ¬ HasMonoRect χ₀ := by
    rintro ⟨a,b,c,d,hr,hm⟩
    apply hf
    refine ⟨a,b,c,d,hr,?_⟩
    simpa only [Mono, he₀ _ _ hr.1, he₀ _ _ hr.2.1, he₀ _ _ hr.2.2.1,
      he₀ _ _ hr.2.2.2.1, he₀ _ _ hr.2.2.2.2.1, he₀ _ _ hr.2.2.2.2.2.1] using hm
  obtain ⟨co⟩ := wordCoordinates_exist budgetP
  obtain ⟨s, hsel⟩ := select_words budgetP co χ₀ hs₀ hd₀
  have hr : RawBounds := raw_bounds_of_certified
    (fun b hb c hc => certified_local_bounds b hb c hc)
  obtain ⟨w⟩ := separation_of_selection co χ₀ hs₀ hf₀ s hsel policy_correct hr
  exact (grid_impossible (w.toSkeleton policy_correct hr).toReduction).elim

theorem nstar_le_after : Nstar ≤ after budgetP 3 := by
  unfold Nstar
  exact Nat.sInf_le forces_after

theorem nstar_tower_bound : Nstar < tower 3 34952 := by
  have h := after_tower budgetP (by decide : 1 ≤ budgetP)
  have he : 2*budgetP+8 = 34952 := rfl
  rw [he] at h
  exact lt_of_le_of_lt nstar_le_after h

theorem nstar_real_tower_bound : (Nstar : ℝ) < realTower 4 (151/10) := by
  have h : (Nstar : ℝ) < (tower 3 34952 : ℝ) := by
    exact_mod_cast nstar_tower_bound
  exact h.trans tower_real_gap

end Graham
