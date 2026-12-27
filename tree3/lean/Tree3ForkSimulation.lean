import Tree3ShapeSuff

/-! Simulation for the fork-only rows of the certificate table (II-1/III-1).
This module does not assert that every arbitrary tree sequence belongs to
these rows. It proves the abstract charging bridge for tuple sequences.
-/
namespace WeakTree3
namespace ForkCode

-- The abstract recurrence accepts any coordinate tuples in its layers.
def Allowed (mins : List Nat) (s : State) (p : ForkCode) : Prop :=
  p.h < mins.length ∧ mins.getD p.h 0 ≤ p.b ∧ p.b ≤ p.a ∧
    (∀ c, s.caps.getD p.h none = some c → p.b < c)

-- Successive budgets are checked recursively. The order is the retained
-- coordinatewise order, not an assumed total order.
def Fits : Nat → List ForkCode → Prop
  | _, [] => True
  | t, p::ps => p.cost ≤ t ∧ Fits (t+1) ps

def TupleBad (ps : List ForkCode) : Prop :=
  ps.Pairwise (fun p q => ¬ p.le q)

theorem fits_mono {t u : Nat} {ps : List ForkCode} (htu : t ≤ u)
    (hf : Fits t ps) : Fits u ps := by
  induction ps generalizing t u with
  | nil => trivial
  | cons p ps ih =>
      change p.cost ≤ t ∧ Fits (t+1) ps at hf
      exact ⟨le_trans hf.1 htu,ih (by omega) hf.2⟩

theorem bad_nodup {ps : List ForkCode} (hb : TupleBad ps) : ps.Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      have h := List.pairwise_cons.mp hb
      apply List.nodup_cons.mpr
      exact ⟨fun hm => h.1 p hm ⟨le_rfl,le_rfl,le_rfl⟩,ih h.2⟩

-- Remove later tuples in the orthant h≥pivot.h, b≥pivot.b. They all
-- have long arm < pivot.a, since the original sequence is bad.
def cut (p q : ForkCode) : Bool := decide (p.h ≤ q.h ∧ p.b ≤ q.b)
def erased (p : ForkCode) (ps : List ForkCode) := ps.filter (cut p)
def kept (p : ForkCode) (ps : List ForkCode) := ps.filter (fun q => !(cut p q))

theorem partition_length (p : ForkCode) (ps : List ForkCode) :
    (erased p ps).length + (kept p ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
      by_cases hc : cut p q = true
      · simp [erased,kept,List.filter,hc] at ih ⊢ <;> omega
      · have hc' : cut p q = false := Bool.eq_false_of_not_eq_true hc
        simp [erased,kept,List.filter,hc'] at ih ⊢ <;> omega

-- Precharge all deleted positions before processing the survivors.
theorem fits_kept (p : ForkCode) (ps : List ForkCode) (t : Nat)
    (hf : Fits t ps) : Fits (t+(erased p ps).length) (kept p ps) := by
  induction ps generalizing t with
  | nil => trivial
  | cons q qs ih =>
      have hf' : q.cost ≤ t ∧ Fits (t+1) qs := hf
      have ht := ih (t+1) hf'.2
      by_cases hc : cut p q = true
      · simp [erased,kept,List.filter,hc] at ht ⊢
        apply fits_mono (t := t+1+(List.filter (cut p) qs).length)
        · omega
        · exact ht
      · have hc' : cut p q = false := Bool.eq_false_of_not_eq_true hc
        simp [erased,kept,List.filter,hc',Fits] at ht ⊢
        exact ⟨by omega, fits_mono (by omega) ht⟩

theorem bad_kept (p : ForkCode) {ps : List ForkCode} (hb : TupleBad ps) :
    TupleBad (kept p ps) := by
  unfold TupleBad kept at *
  exact hb.sublist (by apply List.filter_sublist)

-- Enumerate the finitely many possible removed tuples. This is a proof
-- device, never evaluated at the huge final budgets.
def fibre (q j A : Nat) : List ForkCode :=
  (List.range (A-j)).map (fun k => ⟨q,j+k,j⟩)

def removedAt (mins : List Nat) (s : State) (p : ForkCode) (A q : Nat) : List ForkCode :=
  if p.h ≤ q then
    let lo := max (mins.getD q 0) p.b
    (List.range (limit (s.caps.getD q none) A-lo)).flatMap
      (fun i => fibre q (lo+i) A)
  else []

def removedSpace (mins : List Nat) (s : State) (p : ForkCode) (A : Nat) : List ForkCode :=
  (List.range mins.length).flatMap (removedAt mins s p A)

theorem flatMap_length (f : Nat → List ForkCode) (xs : List Nat) :
    (xs.flatMap f).length = sumBy (fun q => (f q).length) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      rfl

theorem sumBy_append (f : Nat → Nat) (xs ys : List Nat) :
    sumBy f (xs++ys) = sumBy f xs+sumBy f ys := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp [sumBy,ih,Nat.add_assoc]

theorem sum_range_terms (A lo n : Nat) :
    sumBy (fun i => A-(lo+i)) (List.range n) = sumTerms A lo n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,sumBy_append,ih]; simp [sumBy,sumTerms]

theorem removedAt_length (mins : List Nat) (s : State) (p : ForkCode) (A q : Nat) :
    (removedAt mins s p A q).length =
      if p.h ≤ q then contribution A (max (mins.getD q 0) p.b) (s.caps.getD q none) else 0 := by
  unfold removedAt
  split_ifs
  · rw [flatMap_length]
    simpa only [fibre,List.length_map,List.length_range,contribution] using
      (sum_range_terms A (max (mins.getD q 0) p.b)
        (limit (s.caps.getD q none) A-max (mins.getD q 0) p.b))
  · rfl

theorem removedSpace_length (mins : List Nat) (s : State) (p : ForkCode) (t : Nat) :
    t+1+(removedSpace mins s p (t-(1+p.h+p.b))).length =
      after mins s t (.fork p.h p.b) := by
  unfold removedSpace after
  rw [flatMap_length]
  simp only [removedAt_length]

theorem erased_mem_space {mins : List Nat} {s : State} {p : ForkCode} {ps : List ForkCode} {t : Nat}
    (hp : p.cost ≤ t) (hb : TupleBad (p::ps))
    (hall : ∀ q ∈ ps, Allowed mins s q) {q : ForkCode} (hm : q ∈ erased p ps) :
    q ∈ removedSpace mins s p (t-(1+p.h+p.b)) := by
  have hmem := List.mem_filter.mp (show q ∈ ps.filter (cut p) from hm)
  have hc : p.h ≤ q.h ∧ p.b ≤ q.b := of_decide_eq_true hmem.2
  have hq := hall q hmem.1
  have hn := (List.pairwise_cons.mp hb).1 q hmem.1
  have hA := pivot_forces_small_arm hp hc.1 hc.2 hn
  let A := t-(1+p.h+p.b)
  let lo := max (mins.getD q.h 0) p.b
  have hlo : lo ≤ q.b := max_le hq.2.1 hc.2
  have hqbA : q.b < A := lt_of_le_of_lt hq.2.2.1 hA
  have hlim : q.b < limit (s.caps.getD q.h none) A := by
    cases he : s.caps.getD q.h none with
    | none => simpa [limit,he] using hqbA
    | some c =>
        have hh := hq.2.2.2 c he
        have hqbc : q.b < c := hh
        simp only [limit]
        omega
  unfold removedSpace
  apply List.mem_flatMap.mpr
  refine ⟨q.h,List.mem_range.mpr hq.1,?_⟩
  unfold removedAt
  rw [if_pos hc.1]
  apply List.mem_flatMap.mpr
  have hblo : q.b - lo < limit (s.caps.getD q.h none) A - lo := by omega
  refine ⟨q.b-lo,List.mem_range.mpr hblo,?_⟩
  unfold fibre
  apply List.mem_map.mpr
  have he : lo+(q.b-lo) = q.b := by omega
  have hle : q.b ≤ q.a := hq.2.2.1
  have hdel : lo+(q.b-lo) + (q.a-q.b) < A := by omega
  refine ⟨q.a-q.b,List.mem_range.mpr (by omega),?_⟩
  show (⟨q.h,lo+(q.b-lo)+(q.a-q.b),lo+(q.b-lo)⟩ : ForkCode) = q
  rw [he]
  congr
  omega

theorem erased_charge {mins : List Nat} {s : State} {p : ForkCode} {ps : List ForkCode} {t : Nat}
    (hp : p.cost ≤ t) (hb : TupleBad (p::ps)) (hall : ∀ q ∈ ps, Allowed mins s q) :
    t+1+(erased p ps).length ≤ after mins s t (.fork p.h p.b) := by
  classical
  have hn : (erased p ps).Nodup := (bad_nodup ((List.pairwise_cons.mp hb).2 : TupleBad ps)).filter _
  have hsub : (erased p ps).toFinset ⊆ (removedSpace mins s p (t-(1+p.h+p.b))).toFinset := by
    intro q hq
    simp only [List.mem_toFinset] at hq ⊢
    exact erased_mem_space hp hb hall hq
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn] at hcard
  have hs := List.toFinset_card_le (removedSpace mins s p (t-(1+p.h+p.b)))
  have he := removedSpace_length mins s p t
  omega

theorem allowed_move {mins : List Nat} {s : State} {p : ForkCode} {t : Nat}
    (hp : Allowed mins s p) (ht : p.cost ≤ t) : .fork p.h p.b ∈ moves mins s t := by
  have hba : p.b ≤ p.a := hp.2.2.1
  have ht' : 1+p.h+p.a+p.b ≤ t := by simpa only [ForkCode.cost] using ht
  have hfit : 1+p.h+2*p.b ≤ t := by omega
  have hlim : p.b < limit (s.caps.getD p.h none) ((t-(1+p.h))/2+1) := by
    cases he : s.caps.getD p.h none with
    | none =>
        simp only [limit]
        omega
    | some c =>
        have hh : p.b < c := hp.2.2.2 c he
        simp only [limit]
        omega
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨p.h,List.mem_range.mpr hp.1,?_⟩
  unfold forkMovesAt
  exact List.mem_map.mpr ⟨p.b,List.mem_filter.mpr ⟨List.mem_range.mpr hlim,
    decide_eq_true ⟨hp.2.1,hfit⟩⟩,rfl⟩

-- Explicit list lookup identity used to read the destination cap.
theorem getD_map_range (f : Nat → Option Nat) {n q : Nat} (hq : q < n) :
    ((List.range n).map f).getD q none = f q := by
  simp [List.getD,hq]

theorem allowed_kept {mins : List Nat} {s : State} {p q : ForkCode}
    (hq : Allowed mins s q) (hc : cut p q = false) :
    Allowed mins (dest mins s (.fork p.h p.b)) q := by
  have hn : ¬ (p.h ≤ q.h ∧ p.b ≤ q.b) := by simpa [cut] using hc
  refine ⟨hq.1,hq.2.1,hq.2.2.1,?_⟩
  intro c he
  change ((List.range mins.length).map _).getD q.h none = some c at he
  rw [getD_map_range _ hq.1] at he
  split_ifs at he with h
  · have hqb : q.b < p.b := by omega
    have hlimit : q.b < limit (s.caps.getD q.h none) p.b := by
      cases hh : s.caps.getD q.h none with
      | none => simpa [limit,hh] using hqb
      | some k => have hk := hq.2.2.2 k hh; simp [limit,hh]; omega
    have he' := Option.some.inj he
    omega
  · exact hq.2.2.2 c he

-- Strong induction on the remaining length, for any starting abstract
-- run. Each step consumes the pivot plus all erased tuples, and permits
-- the full allowed budget increment. No chains are needed in these rows.
private theorem simulate_forks_aux (mins : List Nat) (s0 : State) (t0 : Nat) :
    ∀ n : Nat, ∀ (ps : List ForkCode) (s : State) (t : Nat),
      ps.length ≤ n → Run mins s0 t0 s t → Fits t ps → TupleBad ps →
      (∀ q ∈ ps, Allowed mins s q) →
      ∃ sf v, Run mins s0 t0 sf v ∧ t+ps.length ≤ v := by
  intro n
  induction n with
  | zero =>
      intro ps s t hn hr hf hb hall
      cases ps with
      | nil => exact ⟨s,t,hr,by simp⟩
      | cons p ps => simp at hn
  | succ n ih =>
      intro ps s t hn hr hf hb hall
      cases ps with
      | nil => exact ⟨s,t,hr,by simp⟩
      | cons p ps =>
          have hp : Allowed mins s p := hall p (by simp)
          have hfit : p.cost ≤ t ∧ Fits (t+1) ps := hf
          let m := Move.fork p.h p.b
          let u := after mins s t m
          let sf := dest mins s m
          have hm : m ∈ moves mins s t := allowed_move hp hfit.1
          have hr' : Run mins s0 t0 sf u := Run.step hr m hm u le_rfl
          have htail : ∀ q ∈ ps, Allowed mins s q := fun q hq => hall q (by simp [hq])
          have hc : t+1+(erased p ps).length ≤ u := erased_charge hfit.1 hb htail
          have hkept := fits_kept p ps (t+1) hfit.2
          have hf' : Fits u (kept p ps) := fits_mono hc hkept
          have hb' := bad_kept p ((List.pairwise_cons.mp hb).2 : TupleBad ps)
          have hall' : ∀ q ∈ kept p ps, Allowed mins sf q := by
            intro q hq
            have hh := List.mem_filter.mp (show q ∈ ps.filter (fun q => !(cut p q)) from hq)
            have hcut : cut p q = false := by simpa using hh.2
            exact allowed_kept (htail q hh.1) hcut
          have hlen := partition_length p ps
          have hn' : (kept p ps).length ≤ n := by simp at hn; omega
          obtain ⟨sf',v,hv,hbound⟩ := ih (kept p ps) sf u hn' hr' hf' hb' hall'
          refine ⟨sf',v,hv,?_⟩
          simp only [List.length_cons]
          omega

theorem simulate_forks (mins : List Nat) (s0 : State) (t0 : Nat)
    (ps : List ForkCode) (s : State) (t : Nat) (hr : Run mins s0 t0 s t)
    (hf : Fits t ps) (hb : TupleBad ps) (hall : ∀ q ∈ ps, Allowed mins s q) :
    ∃ sf v, Run mins s0 t0 sf v ∧ t+ps.length ≤ v :=
  simulate_forks_aux mins s0 t0 ps.length ps s t le_rfl hr hf hb hall

-- The actual maximum row is shared by II-1 and III-1.
theorem fork_row_bound (ps : List ForkCode) (hf : Fits 7 ps) (hb : TupleBad ps)
    (hall : ∀ q ∈ ps, Allowed [0,1,1] (initial [0,1,1] []) q) :
    7+ps.length ≤ 844424930131964 := by
  obtain ⟨s,v,hr,hv⟩ := simulate_forks [0,1,1] (initial [0,1,1] []) 7 ps
    (initial [0,1,1] []) 7 Run.start hf hb hall
  exact le_trans hv (row_II_1_bound hr)

-- A list of actual concrete trees, with the indicated representation,
-- gives a tuple-bad list because each retained comparison really embeds.
def ShapeFits : Nat → List ForkCode → Prop
  | _, [] => True
  | t, p::ps => p.shape.size ≤ t ∧ ShapeFits (t+1) ps

def ShapeBad (ps : List ForkCode) : Prop :=
  ps.Pairwise (fun p q => ¬ Embeds p.shape.tree q.shape.tree)

theorem shapeFits_to_fits (ps : List ForkCode) (t : Nat)
    (hg : ∀ p ∈ ps, p.genuine) (hf : ShapeFits t ps) : Fits t ps := by
  induction ps generalizing t with
  | nil => trivial
  | cons p ps ih =>
      change p.shape.size ≤ t ∧ ShapeFits (t+1) ps at hf
      have hp := hg p (by simp)
      exact ⟨by simpa only [shape_cost p hp] using hf.1,
        ih (t+1) (fun q hq => hg q (by simp [hq])) hf.2⟩

theorem shapeBad_to_tupleBad (ps : List ForkCode)
    (hg : ∀ p ∈ ps, p.genuine) (hb : ShapeBad ps) : TupleBad ps := by
  induction ps with
  | nil => simp [TupleBad]
  | cons p ps ih =>
      have h := List.pairwise_cons.mp hb
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih (fun q hq => hg q (by simp [hq])) h.2⟩
      intro q hq hle
      exact h.1 q hq (le_embeds (hg p (by simp)) (hg q (by simp [hq])) hle)

-- Row II-1 for sequences already represented by concrete shapes. A genuine
-- tree sequence with three preceding items has total length 3 + ps.length.
-- The separate prefix classification must supply this representation.
theorem concrete_row_II_1_bound (ps : List ForkCode)
    (hg : ∀ p ∈ ps, p.genuine)
    (hf : ShapeFits 7 ps) (hb : ShapeBad ps)
    (hall : ∀ p ∈ ps, Allowed [0,1,1] (initial [0,1,1] []) p) :
    3+ps.length ≤ 844424930131960 := by
  have hh := fork_row_bound ps (shapeFits_to_fits ps 7 hg hf)
    (shapeBad_to_tupleBad ps hg hb) hall
  omega

end ForkCode
end WeakTree3
