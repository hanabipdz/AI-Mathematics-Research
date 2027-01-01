import GrahamR.PhysicalAtlas

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A physical triple at a specified prefix and step. -/
structure AtlasEntry {X : Type*} (col : X → Fin 3 → Fin 6 → Bool) where
  x : X
  j : Fin 6
  triple : Triple (col x) j

instance {X : Type*} [Fintype X] (col : X → Fin 3 → Fin 6 → Bool) :
    Fintype (AtlasEntry col) :=
  Fintype.ofEquiv ((x : X) × (j : Fin 6) × Triple (col x) j)
    { toFun := fun z => ⟨z.1,z.2.1,z.2.2⟩
      invFun := fun z => ⟨z.x,z.j,z.triple⟩
      left_inv := by rintro ⟨x,j,t⟩; rfl
      right_inv := by rintro ⟨x,j,t⟩; rfl }

variable {X : Type*} (F : X → Labels → Labels → Bool)
variable (hc : (x : X) → BothColours (physicalAxisColours (F x)))

def atlasLabels (z : AtlasEntry (fun x => physicalAxisColours (F x))) : ExceptionLabel :=
  (z.j, fun i => (z.triple i).val, atlasCode (F z.x) (hc z.x) z.j z.triple)

theorem atlas_entry_ext {z z' : AtlasEntry (fun x => physicalAxisColours (F x))}
    (hx : z.x = z'.x) (hl : atlasLabels F hc z = atlasLabels F hc z') : z = z' := by
  rcases z with ⟨x,j,t⟩
  rcases z' with ⟨y,k,s⟩
  dsimp at hx
  subst y
  have hj : j = k := congrArg (fun a : ExceptionLabel => a.1) hl
  subst k
  have ht : t = s := by
    funext i
    apply Subtype.ext
    exact congrArg (fun a : ExceptionLabel => a.2.1 i) hl
  subst s
  rfl

def atlasExceptional (x : X) : Bool :=
  decide (∃ j t, SingletonFiber (atlasLabels F hc) (⟨x,j,t⟩ : AtlasEntry _))

theorem atlasExceptional_bound [Fintype X] :
    (Finset.univ.filter fun x => atlasExceptional F hc x = true).card ≤ 1327104 := by
  classical
  let f := atlasLabels F hc
  let P := {x : X // atlasExceptional F hc x = true}
  have hp (x : P) : ∃ j t, SingletonFiber f (⟨x.val,j,t⟩ : AtlasEntry _) := by
    simpa only [atlasExceptional, decide_eq_true_eq] using x.property
  let g : P → {z : AtlasEntry (fun x => physicalAxisColours (F x)) // SingletonFiber f z} :=
    fun x => ⟨⟨x.val,(hp x).choose,(hp x).choose_spec.choose⟩,(hp x).choose_spec.choose_spec⟩
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.x) h)
  have hh := Fintype.card_le_of_injective g hg
  have hb := exceptional_prefix_bound f
  have hb' : Fintype.card {z : AtlasEntry (fun x => physicalAxisColours (F x)) //
      SingletonFiber f z} ≤ 1327104 := by simpa only [Fintype.card_subtype] using hb
  simpa only [P, Fintype.card_subtype] using hh.trans hb'

theorem atlas_repeat {x : X} (hx : atlasExceptional F hc x = false)
    (j : Fin 6) (t : Triple (physicalAxisColours (F x)) j) :
    ∃ y : X, y ≠ x ∧ ∃ s : Triple (physicalAxisColours (F y)) j,
      (∀ i, (s i).val = (t i).val) ∧
      atlasCode (F y) (hc y) j s = atlasCode (F x) (hc x) j t := by
  have hn : ¬ SingletonFiber (atlasLabels F hc) (⟨x,j,t⟩ : AtlasEntry _) := by
    intro hh
    have he : atlasExceptional F hc x = true := by
      simp only [atlasExceptional, decide_eq_true_eq]
      exact ⟨j,t,hh⟩
    rw [hx] at he
    contradiction
  obtain ⟨z,hne,he⟩ := repeated_of_not_singleton hn
  rcases z with ⟨y,k,s⟩
  have hk : k = j := congrArg (fun a : ExceptionLabel => a.1) he
  subst k
  have hy : y ≠ x := by
    intro h
    apply hne
    exact atlas_entry_ext F hc h he
  exact ⟨y,hy,s,fun i => congrArg (fun a : ExceptionLabel => a.2.1 i) he,
    congrArg (fun a : ExceptionLabel => a.2.2) he⟩

end
end GrahamR
