import Graham.CoverSearch
import Graham.RUP

namespace Graham
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

/-- Variables 1 through 27 encode the profile. Variable 28 is true. -/
def profileAssign (x : Profile) (n : ℕ) : Bool :=
  if h : 0 < n ∧ n ≤ 27 then x ⟨n-1, by omega⟩ else true

theorem profileAssign_index (x : Profile) (i : Fin 27) :
    profileAssign x (i.val+1) = x i := by
  have hi : 0 < i.val+1 ∧ i.val+1 ≤ 27 := by omega
  simp only [profileAssign, hi, dite_true]
  congr 1

def sourceAvoid (b : Bool) : ColorSource → Lit
  | .inl c => (28, c != b)
  | .inr i => (i.val+1, !b)

theorem sourceAvoid_true (x : Profile) (b : Bool) (t : ColorSource) :
    litTrue (profileAssign x) (sourceAvoid b t) ↔ sourceEval x t ≠ b := by
  cases t with
  | inl c => cases c <;> cases b <;> simp [litTrue, profileAssign, sourceAvoid, sourceEval]
  | inr i => cases hb : b <;> cases hi : x i <;>
      simp [sourceAvoid, litTrue, profileAssign_index, sourceEval, hb, hi]

theorem rules4_avoid {g : ℕ} {x : Profile} (hx : GoodProfile g x)
    {r : List ColorSource} (hr : r ∈ rules4 g) (b : Bool) :
    ∃ t ∈ r, sourceEval x t ≠ b := by
  classical
  by_contra hn
  have hh : ∀ t ∈ r, sourceEval x t = b := by
    intro t ht
    by_contra he
    exact hn ⟨t,ht,he⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rcases q with ⟨a,c,d,e⟩
  have hq' := rects4_valid _ hq
  have hc (t : ColorSource) (ht : t ∈ rectSources g (a,c,d,e)) :
      sourceEval x t = b := hh t ht
  have hab := hc (colorSource g (vertexNat4 a) (vertexNat4 c)) (by simp [rectSources])
  have had := hc (colorSource g (vertexNat4 a) (vertexNat4 d)) (by simp [rectSources])
  have hae := hc (colorSource g (vertexNat4 a) (vertexNat4 e)) (by simp [rectSources])
  have hcd := hc (colorSource g (vertexNat4 c) (vertexNat4 d)) (by simp [rectSources])
  have hce := hc (colorSource g (vertexNat4 c) (vertexNat4 e)) (by simp [rectSources])
  have hde := hc (colorSource g (vertexNat4 d) (vertexNat4 e)) (by simp [rectSources])
  simp only [← color4_source] at hab had hae hcd hce hde
  exact hx _ _ _ _ hq' ⟨hab.trans had.symm, hab.trans hae.symm,
    hab.trans hcd.symm, hab.trans hce.symm, hab.trans hde.symm⟩

def labelAvoid (m v : ℕ) : Clause :=
  (((List.finRange 27).filter fun i => m.testBit i.val).map
    fun i => (i.val+1, !(v.testBit i.val)))

def coverFormula (g m : ℕ) (b : Bool) (labels : List ℕ) : CNF :=
  ((rules4 g).flatMap fun r => [r.map (sourceAvoid false), r.map (sourceAvoid true)]) ++
    ([[ (28,true) ],[ (27,b) ]] ++ labels.map (labelAvoid m))

theorem project_congr_mask {x y : Profile} {m : ℕ}
    (h : ∀ i : Fin 27, m.testBit i.val = true → x i = y i) :
    project x m = project y m := by
  unfold project
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hm : m.testBit i.val = true
  · rw [h i hm]
  · have hm' := Bool.eq_false_iff.mpr hm
    simp [hm']

theorem labelAvoid_sat {x : Profile} {m v : ℕ}
    (hv : project (fun i : Fin 27 => v.testBit i.val) m = v)
    (hn : project x m ≠ v) :
    ∃ l ∈ labelAvoid m v, litTrue (profileAssign x) l := by
  classical
  by_contra hh
  have he : ∀ i : Fin 27, m.testBit i.val = true → x i = v.testBit i.val := by
    intro i hi
    by_contra hn'
    have hn'' : x i = !(v.testBit i.val) := by
      cases hx : x i <;> cases hv' : v.testBit i.val <;> simp_all
    apply hh
    refine ⟨(i.val+1, !(v.testBit i.val)), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩, rfl⟩
    · exact (profileAssign_index x i).trans hn''
  exact hn ((project_congr_mask he).trans hv)

theorem coverFormula_sat {g m : ℕ} {b : Bool} {labels : List ℕ} {x : Profile}
    (hx : GoodProfile g x) (hb : x 26 = b)
    (hv : ∀ v ∈ labels, project (fun i : Fin 27 => v.testBit i.val) m = v)
    (hn : project x m ∉ labels) :
    Sat (profileAssign x) (coverFormula g m b labels) := by
  classical
  intro c hc
  unfold coverFormula at hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨r,hr,hc⟩ := List.mem_flatMap.mp hc
    have hc' : c = List.map (sourceAvoid false) r ∨ c = List.map (sourceAvoid true) r := by
      simpa using hc
    rcases hc' with rfl|rfl
    · obtain ⟨t,ht,he⟩ := rules4_avoid hx hr false
      exact ⟨_, List.mem_map.mpr ⟨t,ht,rfl⟩, (sourceAvoid_true x _ _).mpr he⟩
    · obtain ⟨t,ht,he⟩ := rules4_avoid hx hr true
      exact ⟨_, List.mem_map.mpr ⟨t,ht,rfl⟩, (sourceAvoid_true x _ _).mpr he⟩
  · rcases List.mem_append.mp hc with hc|hc
    · have hc' : c = [(28,true)] ∨ c = [(27,b)] := by simpa using hc
      rcases hc' with rfl|rfl
      · exact ⟨(28,true), by simp, rfl⟩
      · exact ⟨(27,b), by simp, by
          change profileAssign x 27 = b
          simpa using (profileAssign_index x (26 : Fin 27)).trans hb⟩
    · obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hc
      exact labelAvoid_sat (hv v hv') (fun he => hn (by rw [he]; exact hv'))

/-- A checked refutation of the profile formula establishes coverage. -/
theorem profile_covered {g m : ℕ} {b : Bool} {labels : List ℕ} {trace : List Clause}
    (hv : ∀ v ∈ labels, project (fun i : Fin 27 => v.testBit i.val) m = v)
    (hr : replay 32 (coverFormula g m b labels) trace = true)
    {x : Profile} (hx : GoodProfile g x) (hb : x 26 = b) :
    project x m ∈ labels := by
  by_contra hn
  exact replay_sound hr (profileAssign x) (coverFormula_sat hx hb hv hn)

end Graham
