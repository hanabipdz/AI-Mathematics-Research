import Tree3ShapeOrder

/-! Helper constructions for the final four opening bounds. -/
set_option maxHeartbeats 4000000
namespace WeakTree3

/-- Build a rooted tree from a concrete parent function on natural numbers. -/
def mkTree (n : Nat) (hn : 0 < n) (f : Nat → Nat)
    (hroot : ∀ v, v < n → v = 0 → f v = v)
    (hdec : ∀ v, v < n → v ≠ 0 → f v < v) : RootedTree where
  n := n
  nonempty := hn
  parent := fun i => ⟨f i.val, by
    by_cases h0 : i.val = 0
    · have h := hroot i.val i.isLt h0
      rw [h]
      exact i.isLt
    · exact lt_trans (hdec i.val i.isLt h0) i.isLt⟩
  root_fixed := fun i hi => by
    apply Fin.ext
    exact hroot i.val i.isLt hi
  decreases := fun i hi => hdec i.val i.isLt hi

/-- If the number of elements with value at least `k` is at most the target
number for every `k`, then there is an injective matching respecting values. -/
theorem exists_inj_threshold {α β : Type} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (f : α → Nat) (g : β → Nat)
    (h : ∀ k, (X.filter (fun x => k ≤ f x)).card ≤
      (Y.filter (fun y => k ≤ g y)).card) :
    ∃ φ : ↥X → ↥Y, Function.Injective φ ∧
      ∀ x : ↥X, f x.val ≤ g (φ x).val := by
  classical
  let P : Nat → Prop := fun n =>
    ∀ (X : Finset α), X.card = n → ∀ (Y : Finset β),
      (∀ k, (X.filter (fun x => k ≤ f x)).card ≤
        (Y.filter (fun y => k ≤ g y)).card) →
      ∃ φ : ↥X → ↥Y, Function.Injective φ ∧
        ∀ x : ↥X, f x.val ≤ g (φ x).val
  have aux : ∀ n, P n := by
    intro n
    exact Nat.strongRecOn n (fun n ih => by
      intro X hX Y hthr
      by_cases hne : X.Nonempty
      · obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image X f hne
        let k := f x0
        have hXpos : 0 < X.card := Finset.card_pos.mpr ⟨x0, hx0⟩
        have hXk : (X.filter (fun x => k ≤ f x)).Nonempty :=
          ⟨x0, Finset.mem_filter.mpr ⟨hx0, le_rfl⟩⟩
        have hYk : 0 < (Y.filter (fun y => k ≤ g y)).card :=
          lt_of_lt_of_le (Finset.card_pos.mpr hXk) (hthr k)
        obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hYk
        have hy0g : k ≤ g y0 := (Finset.mem_filter.mp hy0).2
        have hy0Y : y0 ∈ Y := (Finset.mem_filter.mp hy0).1
        let X' := X.erase x0
        let Y' := Y.erase y0
        have hX'card : X'.card = n - 1 := by
          simp [X', Finset.card_erase_of_mem hx0, hX]
        have hthr' : ∀ t, (X'.filter (fun x => t ≤ f x)).card ≤
            (Y'.filter (fun y => t ≤ g y)).card := by
          intro t
          by_cases htk : t ≤ k
          · have hx0mem : x0 ∈ X.filter (fun x => t ≤ f x) :=
              Finset.mem_filter.mpr ⟨hx0, by simpa [k] using htk⟩
            have hy0mem : y0 ∈ Y.filter (fun y => t ≤ g y) :=
              Finset.mem_filter.mpr ⟨hy0Y, le_trans htk hy0g⟩
            have hxerase : X'.filter (fun x => t ≤ f x) =
                (X.filter (fun x => t ≤ f x)).erase x0 := by
              simp [X', Finset.filter_erase]
            have hyerase : Y'.filter (fun y => t ≤ g y) =
                (Y.filter (fun y => t ≤ g y)).erase y0 := by
              simp [Y', Finset.filter_erase]
            rw [hxerase, hyerase, Finset.card_erase_of_mem hx0mem,
              Finset.card_erase_of_mem hy0mem]
            have := hthr t
            omega
          · have hempty : X.filter (fun x => t ≤ f x) = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro x hx
              have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
              have hxt : t ≤ f x := (Finset.mem_filter.mp hx).2
              have := hmax x hxX
              omega
            have hxempty : X'.filter (fun x => t ≤ f x) = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro x hx
              have hxX : x ∈ X := Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
              have hxt : t ≤ f x := (Finset.mem_filter.mp hx).2
              have := hmax x hxX
              omega
            rw [hxempty, Finset.card_empty]
            exact Nat.zero_le _
        obtain ⟨φ', hφ'inj, hφ'deg⟩ := ih (n - 1) (by omega) X' hX'card Y' hthr'
        let φ : ↥X → ↥Y := fun x =>
          if hx : x.val = x0 then
            ⟨y0, hy0Y⟩
          else
            let x' : ↥X' := ⟨x.val, by simp [X', hx, x.property]⟩
            ⟨(φ' x').val, Finset.mem_of_mem_erase (φ' x').property⟩
        refine ⟨φ, ?_, ?_⟩
        · intro a b hab
          apply Subtype.ext
          by_cases ha : a.val = x0 <;> by_cases hb : b.val = x0
          · exact ha.trans hb.symm
          · simp [φ, ha, hb] at hab
            let b' : ↥Y' := φ' ⟨b.val, by simp [X', hb, b.property]⟩
            have hmem : y0 ∈ Y' := by
              have hb' : (b').val = y0 := by simpa [b'] using hab.symm
              rw [← hb']
              exact b'.property
            exact False.elim ((Finset.mem_erase.mp hmem).1 rfl)
          · simp [φ, ha, hb] at hab
            let a' : ↥Y' := φ' ⟨a.val, by simp [X', ha, a.property]⟩
            have hmem : y0 ∈ Y' := by
              have ha' : (a').val = y0 := by simpa [a'] using hab
              rw [← ha']
              exact a'.property
            exact False.elim ((Finset.mem_erase.mp hmem).1 rfl)
          · simp only [φ, dif_neg ha, dif_neg hb, Subtype.mk.injEq] at hab
            have hx' : (⟨a.val, by simp [X', ha, a.property]⟩ : ↥X') =
                ⟨b.val, by simp [X', hb, b.property]⟩ := hφ'inj (Subtype.ext hab)
            exact congrArg (fun z : ↥X' => z.val) hx'
        · intro x
          by_cases hx : x.val = x0
          · have hfx : f x.val = k := by rw [hx]
            have : (φ x).val = y0 := by simp [φ, hx]
            rw [hfx, this]
            exact hy0g
          · have hxf : (φ x).val = (φ' ⟨x.val, by simp [X', hx, x.property]⟩).val := by
              simp [φ, hx]
            rw [hxf]
            exact hφ'deg ⟨x.val, by simp [X', hx, x.property]⟩
      · have hempty : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        refine ⟨fun x => False.elim (by simpa [hempty] using x.property), ?_, ?_⟩
        · intro x; exact False.elim (by simpa [hempty] using x.property)
        · intro x; exact False.elim (by simpa [hempty] using x.property)
    )
  exact aux X.card X rfl Y h

end WeakTree3
