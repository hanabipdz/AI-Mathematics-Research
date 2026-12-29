import Graham.PolicyShape

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Graham

def modeReady (m : Mode) (a b : RawBase) : Bool :=
  match m with
  | .AB => (capacityFor a true).isSome && (capacityFor b true).isSome
  | .A => (capacityFor a true).isSome && (capacityFor a false).isSome
  | .B => (capacityFor b true).isSome && (capacityFor b false).isSome

theorem modeReady_sound (m : Mode) (a b : RawBase) (h : modeReady m a b = true) :
    ∃ td, choiceValues m a b = some td := by
  cases m with
  | AB =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hb
    exact ⟨(u+v+1, joint a b), by simp [choiceValues, hu, hv]⟩
  | A =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hb
    exact ⟨(u+v+1, projectionSize a), by simp [choiceValues, hu, hv]⟩
  | B =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hb
    exact ⟨(u+v+1, projectionSize b), by simp [choiceValues, hu, hv]⟩

def policyRowReady (q : ℕ × ℕ × Mode) : Bool :=
  match rawBases.find? (fun a => a.code == q.1),
      rawBases.find? (fun b => b.code == q.2.1) with
  | some a, some b =>
    (a.code.testBit 3 != b.code.testBit 3) &&
      (a.code.testBit 4 != b.code.testBit 4) && modeReady q.2.2 a b
  | _, _ => false

theorem policyRowReady_all : policy.all policyRowReady = true := by
  native_decide

theorem policy_entry_ready {i j : ℕ} {m : Mode} (hm : (i,j,m) ∈ policy) :
    ∃ a ∈ rawBases, ∃ b ∈ rawBases, a.code = i ∧ b.code = j ∧
      a.code.testBit 3 ≠ b.code.testBit 3 ∧
      a.code.testBit 4 ≠ b.code.testBit 4 ∧ ∃ td, choiceValues m a b = some td := by
  have hh := List.all_eq_true.mp policyRowReady_all (i,j,m) hm
  unfold policyRowReady at hh
  cases ha : rawBases.find? (fun a => a.code == i) with
  | none => simp [ha] at hh
  | some a =>
    cases hb : rawBases.find? (fun b => b.code == j) with
    | none => simp [ha, hb] at hh
    | some b =>
      simp only [ha, hb, Bool.and_eq_true, bne_iff_ne] at hh
      have ha' : a.code = i := by simpa using List.find?_some ha
      have hb' : b.code = j := by simpa using List.find?_some hb
      exact ⟨a,List.mem_of_find?_eq_some ha,b,List.mem_of_find?_eq_some hb,
        ha',hb',hh.1.1,hh.1.2,modeReady_sound m a b hh.2⟩

theorem policy_chosen_ready {a b : RawBase} (ha : a ∈ rawBases) (hb : b ∈ rawBases)
    {m : Mode} (hm : (a.code,b.code,m) ∈ policy) :
    a.code.testBit 3 ≠ b.code.testBit 3 ∧
    a.code.testBit 4 ≠ b.code.testBit 4 ∧ ∃ td, choiceValues m a b = some td := by
  have hn : (rawBases.map RawBase.code).Nodup := by native_decide
  obtain ⟨x,hx,y,hy,hxa,hyb,h3,h4,ht⟩ := policy_entry_ready hm
  have hxa' : x = a := List.inj_on_of_nodup_map hn hx ha hxa
  have hyb' : y = b := List.inj_on_of_nodup_map hn hy hb hyb
  subst x
  subst y
  exact ⟨h3,h4,ht⟩

end Graham
