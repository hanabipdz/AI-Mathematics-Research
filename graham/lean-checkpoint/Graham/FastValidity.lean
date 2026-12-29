import Graham.BitEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

def sourceMono (x : Profile) (r : List ColorSource) (c : Bool) : Bool :=
  r.all fun t => sourceEval x t == c

theorem sourceMono_spec (x : Profile) (r : List ColorSource) (c : Bool) :
    sourceMono x r c = true ↔ ∀ t ∈ r, sourceEval x t = c := by
  simp [sourceMono, List.all_eq_true]

def sourcesValid (x : Profile) (rs : List (List ColorSource)) : Bool :=
  !(rs.any fun r => ([false,true] : List Bool).any fun c => sourceMono x r c)

theorem sourcesValid_spec (x : Profile) (rs : List (List ColorSource)) :
    sourcesValid x rs = true ↔
      ∀ r ∈ rs, ∀ c : Bool, ¬ ∀ t ∈ r, sourceEval x t = c := by
  constructor
  · intro h r hr c hc
    have hh : sourceMono x r c = true := (sourceMono_spec _ _ _).mpr hc
    have hmem : c ∈ ([false,true] : List Bool) := by cases c <;> simp
    have : (rs.any fun r => ([false,true] : List Bool).any fun c =>
      sourceMono x r c) = true :=
        List.any_eq_true.mpr ⟨r,hr,List.any_eq_true.mpr ⟨c,hmem,hh⟩⟩
    have hf : (rs.any fun r => ([false,true] : List Bool).any fun c =>
      sourceMono x r c) = false := by simpa [sourcesValid] using h
    rw [this] at hf
    contradiction
  · intro h
    have hf : (rs.any fun r => ([false,true] : List Bool).any fun c =>
      sourceMono x r c) = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨r,hr,hh⟩ := List.any_eq_true.mp hh
      obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hh
      exact h r hr c ((sourceMono_spec _ _ _).mp hc)
    simp only [sourcesValid, hf, Bool.not_false]

theorem goodProfile_sourcesValid (g : ℕ) (x : Profile) :
    sourcesValid x (rules4 g) = true ↔ GoodProfile g x := by
  rw [sourcesValid_spec]
  constructor
  · intro h
    apply goodProfile_of_rules
    intro q hq hm
    rcases q with ⟨a,b,c,d⟩
    have he : ∀ t ∈ rectSources g (a,b,c,d),
        sourceEval x t = color4 g x (vertexNat4 a) (vertexNat4 b) := by
      intro t ht
      simp only [rectSources, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (color4_source _ _ _ _).symm
      all_goals
        rw [← color4_source]
        exact (by simp only [Mono] at hm; tauto)
    exact h _ (List.mem_map.mpr ⟨(a,b,c,d),hq,rfl⟩) _ he
  · intro hx r hr c hc
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    rcases q with ⟨a,b,d,e⟩
    have h₁ := hc (colorSource g (vertexNat4 a) (vertexNat4 b)) (by simp [rectSources])
    have h₂ := hc (colorSource g (vertexNat4 a) (vertexNat4 d)) (by simp [rectSources])
    have h₃ := hc (colorSource g (vertexNat4 a) (vertexNat4 e)) (by simp [rectSources])
    have h₄ := hc (colorSource g (vertexNat4 b) (vertexNat4 d)) (by simp [rectSources])
    have h₅ := hc (colorSource g (vertexNat4 b) (vertexNat4 e)) (by simp [rectSources])
    have h₆ := hc (colorSource g (vertexNat4 d) (vertexNat4 e)) (by simp [rectSources])
    simp only [← color4_source] at h₁ h₂ h₃ h₄ h₅ h₆
    exact hx _ _ _ _ (rects4_valid _ hq)
      ⟨h₁.trans h₂.symm,h₁.trans h₃.symm,h₁.trans h₄.symm,
        h₁.trans h₅.symm,h₁.trans h₆.symm⟩

end Graham
