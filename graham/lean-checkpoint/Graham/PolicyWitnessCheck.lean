import Graham.PolicyWitness
import Graham.ProfileEnumeration
import Graham.Data.PolicyWitness
import Graham.PolicyReady

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Graham

def profileOfNat (n : ℕ) : Profile := fun i => n.testBit i.val

def faceIndex (i j : Fin 3) : Fin 27 :=
  (![![8,1,9],![3,26,2],![7,0,6]] : Fin 3 → Fin 3 → Fin 27) i j

theorem faceIndex_correct : ∀ i j : Fin 3,
    dirIndex (triple ((i.val : ℤ)-1) ((j.val : ℤ)-1) 0) = (faceIndex i j).val := by
  native_decide

def faceNatCheck (x y : ℕ) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    x.testBit (faceIndex i j).val == !(y.testBit (faceIndex j i).val)

theorem faceNatCheck_sound {x y : ℕ} (h : faceNatCheck x y = true) :
    SharedFace (profileOfNat x) (profileOfNat y) := by
  intro i j
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  have hc : ∀ i j : Fin 3, commonFace (profileOfNat x)
      ((i.val : ℤ)-1) ((j.val : ℤ)-1) = x.testBit (faceIndex i j).val := by
    intro a b
    simp [commonFace, profileBit, faceIndex_correct, (faceIndex a b).isLt, profileOfNat]
  have hd : ∀ i j : Fin 3, commonFace (profileOfNat y)
      ((i.val : ℤ)-1) ((j.val : ℤ)-1) = y.testBit (faceIndex i j).val := by
    intro a b
    simp [commonFace, profileBit, faceIndex_correct, (faceIndex a b).isLt, profileOfNat]
  rw [hc, hd]
  exact beq_iff_eq.mp hj

def witnessProfileCheck (z : ℕ × ℕ) : Bool :=
  ruleCheck (1024+z.1/8) (profileOfNat z.2)

def witnessRowCheck (q : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide ((q.1,q.2.2.1) ∈ witnessProfiles ∧
    (q.2.1,q.2.2.2) ∈ witnessProfiles) && faceNatCheck q.2.2.1 q.2.2.2

theorem witnessProfiles_checked : witnessProfiles.all witnessProfileCheck = true := by
  native_decide

theorem witnessRows_checked : witnessRows.all witnessRowCheck = true := by
  native_decide

theorem witnessRows_policy : witnessRows.map (fun q => (q.1,q.2.1)) =
    policy.map (fun q => (q.1,q.2.1)) := by
  native_decide

theorem witnessProfile_good {a n : ℕ} (h : (a,n) ∈ witnessProfiles) :
    GoodProfile (1024+a/8) (profileOfNat n) := by
  apply (ruleCheck_iff _ _).mp
  exact List.all_eq_true.mp witnessProfiles_checked (a,n) h

theorem witnessRows_positive {a b : RawBase} (ha : a ∈ rawBases)
    (hb : b ∈ rawBases) {m : Mode} (hm : (a.code,b.code,m) ∈ policy) :
    0 < joint a b := by
  have hr : (a.code,b.code) ∈ witnessRows.map (fun q => (q.1,q.2.1)) := by
    rw [witnessRows_policy]
    exact List.mem_map.mpr ⟨(a.code,b.code,m),hm,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hr
  have hc : (q.1,q.2.2.1) ∈ witnessProfiles ∧
      (q.2.1,q.2.2.2) ∈ witnessProfiles ∧
      SharedFace (profileOfNat q.2.2.1) (profileOfNat q.2.2.2) := by
    have hh := List.all_eq_true.mp witnessRows_checked q hq
    have hh' := Bool.and_eq_true_iff.mp hh
    have hm' : (q.1,q.2.2.1) ∈ witnessProfiles ∧
        (q.2.1,q.2.2.2) ∈ witnessProfiles := of_decide_eq_true hh'.1
    exact ⟨hm'.1,hm'.2,faceNatCheck_sound hh'.2⟩
  have h1 : q.1 = a.code := congrArg Prod.fst he
  have h2 : q.2.1 = b.code := congrArg Prod.snd he
  apply joint_pos_of_profiles (x := profileOfNat q.2.2.1)
    (y := profileOfNat q.2.2.2)
  · simpa only [rawId, ← h1] using witnessProfile_good hc.1
  · simpa only [rawId, ← h2] using witnessProfile_good hc.2.1
  · exact raw_masks_retain_face a ha
  · exact raw_masks_retain_face b hb
  · exact hc.2.2

def expectedPolicyPairs : List (ℕ × ℕ) :=
  rawBases.flatMap fun a =>
    (rawBases.filter fun b => a.code.testBit 3 != b.code.testBit 3 &&
      a.code.testBit 4 != b.code.testBit 4).map fun b => (a.code,b.code)

theorem policyPairs_checked : policy.map (fun q => (q.1,q.2.1)) =
    expectedPolicyPairs := by
  native_decide

theorem policy_pair_exists {a b : RawBase} (ha : a ∈ rawBases)
    (hb : b ∈ rawBases) (h3 : a.code.testBit 3 ≠ b.code.testBit 3)
    (h4 : a.code.testBit 4 ≠ b.code.testBit 4) :
    ∃ m : Mode, (a.code,b.code,m) ∈ policy := by
  have h : (a.code,b.code) ∈ policy.map (fun q => (q.1,q.2.1)) := by
    rw [policyPairs_checked]
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,List.mem_map.mpr ?_⟩
    exact ⟨b,List.mem_filter.mpr ⟨hb,by simpa using And.intro h3 h4⟩,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp h
  exact ⟨q.2.2, by
    have hh : q = (a.code,b.code,q.2.2) := by
      rcases q with ⟨i,j,m⟩
      simpa using he
    rw [hh] at hq
    exact hq⟩

theorem policy_entry_eligible {a b : RawBase} (ha : a ∈ rawBases)
    (hb : b ∈ rawBases) {m : Mode} (hm : (a.code,b.code,m) ∈ policy) :
    eligible a b ∧ ∃ td, choiceValues m a b = some td := by
  obtain ⟨h3,h4,ht⟩ := policy_chosen_ready ha hb hm
  exact ⟨⟨h3,h4,witnessRows_positive ha hb hm⟩,ht⟩

theorem policy_unique_exists (a : RawBase) (ha : a ∈ rawBases)
    (b : RawBase) (hb : b ∈ rawBases) (he : eligible a b) :
    ∃! m : Mode, (a.code,b.code,m) ∈ policy := by
  obtain ⟨m,hm⟩ := policy_pair_exists ha hb he.1 he.2.1
  exact ⟨m,hm,fun n hn => (policy_mode_unique ⟨a,ha,rfl⟩ hn hm)⟩

end Graham
