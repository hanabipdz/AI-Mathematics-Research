import Tree3CoarseChains

/-! V8: close the two remaining nonpath Q-prefix forks by a coarse
chain partition. For II-4, the first-positive-handle case uses the old
numerical row; all other cases have ample slack. -/
namespace WeakTree3
namespace ForkCode

def legalII6 (p : ForkCode) : Prop := p.b ≤ 1 ∨ (p.a=2 ∧ p.b=2)
def legalII4 (p : ForkCode) : Prop := p.h=0 ∨ p.b=1

theorem legalII6_of_avoids {T : RootedTree} {p : ForkCode} (hp : T.Represents p)
    (hf : ¬ Embeds (Shape.fork 0 3 2).tree T) : legalII6 p := by
  have hn := avoids_orthant hp (by decide : 1≤2) hf
  have hb := hp.1.1
  unfold legalII6
  by_cases h : p.b≤1
  · exact Or.inl h
  · right
    by_contra he
    exact hn ⟨by omega,by omega,by omega⟩

theorem legalII4_of_avoids {T : RootedTree} {p : ForkCode} (hp : T.Represents p)
    (hf : ¬ Embeds (Shape.fork 1 2 2).tree T) : legalII4 p := by
  have hn := avoids_orthant hp (by decide : 1≤2) hf
  have hb := hp.1.1
  have hz := hp.1.2
  unfold legalII4
  by_cases h : p.h=0
  · exact Or.inl h
  · right
    by_contra he
    have hpos : p.b≠0 := fun h0 => h (hz h0)
    exact hn ⟨by omega,by omega,by omega⟩

-- Paths and F(h,2,2) form two chains. Before the first b=1 fork,
-- this bounds the current budget by 32 (the sharper bound is 28).
def labelII6Pre (p : ForkCode) : Nat := if p.b=0 then 0 else 1

theorem II6_pre_bound (ps : List ForkCode) (hf : Fits 7 ps) (hb : TupleBad ps)
    (hg : ∀ p ∈ ps, p.genuine ∧ legalII6 p ∧ p.b≠1) : 7+ps.length≤32 := by
  have hh := chain_partition_bound_shift ps 7 2 0 hf hb labelII6Pre (fun p => p.cost-labelII6Pre p)
    (by intro p hp; unfold labelII6Pre; split <;> omega)
    (by intro p hp; unfold labelII6Pre cost; split <;> omega)
    (by
      intro p hp q hq hl hv
      obtain ⟨pg,pl,pn⟩ := hg p hp
      obtain ⟨qg,ql,qn⟩ := hg q hq
      have pba := pg.1; have qba := qg.1
      have pz := pg.2; have qz := qg.2
      unfold legalII6 at pl ql
      unfold labelII6Pre at hl hv
      unfold cost at hv
      unfold le
      split_ifs at hl hv <;> omega)
  norm_num at hh
  exact hh

-- After a b=1 pivot (H,A,1), every other b=1 tuple has h<H
-- or a<A. Separate the two regions into chains, plus the two old chains.
def labelII6 (H : Nat) (p : ForkCode) : Nat :=
  if p.b=0 then 0 else if p.b=2 then 1 else
    if p.h<H then 2+p.h else 2+H+(p.a-1)

theorem II6_after_bound (p : ForkCode) (ps : List ForkCode) (t : Nat)
    (ht : t≤32) (hp : p.b=1) (hc : p.cost≤t)
    (hf : Fits (t+1) ps) (hb : TupleBad (p::ps))
    (hg : ∀ q ∈ ps, q.genuine ∧ legalII6 q) :
    t+1+ps.length≤283467841536 := by
  have hbad := List.pairwise_cons.mp hb
  have hregion (q : ForkCode) (hq : q∈ps) (h1 : q.b=1) : q.h<p.h ∨ q.a<p.a := by
    have hn := hbad.1 q hq
    unfold le at hn
    omega
  have hlabel : ∀ q ∈ ps, labelII6 p.h q<32 := by
    intro q hq
    obtain ⟨qg,ql⟩ := hg q hq
    have hba := qg.1
    have hreg := hregion q hq
    unfold legalII6 at ql
    unfold labelII6
    unfold cost at hc
    split_ifs with hz htwo hh <;> omega
  have href : ∀ q ∈ ps, ∀ r ∈ ps, labelII6 p.h q=labelII6 p.h r →
      q.cost≤r.cost → q.le r := by
    intro q hq r hr he hv
    obtain ⟨qg,ql⟩ := hg q hq
    obtain ⟨rg,rl⟩ := hg r hr
    have qba := qg.1; have rba := rg.1
    have qz := qg.2; have rz := rg.2
    have hqreg := hregion q hq
    have hrreg := hregion r hr
    unfold legalII6 at ql rl
    unfold labelII6 at he
    unfold cost at hv
    unfold le
    split_ifs at he <;> omega
  have h := chain_partition_bound ps (t+1) 32 hf hbad.2
      (labelII6 p.h) (fun q => q.cost) hlabel (by intro q hq; exact le_rfl) href
  norm_num at h ⊢
  omega

theorem II6_list_bound (ps : List ForkCode) (hf : Fits 7 ps) (hb : TupleBad ps)
    (hg : ∀ p ∈ ps, p.genuine ∧ legalII6 p) : 7+ps.length≤283467841536 := by
  rcases first_split (fun p => p.b=1) ps with h|⟨pre,p,post,he,hpre,hp⟩
  · have hh := II6_pre_bound ps hf hb (fun p hp => ⟨(hg p hp).1,(hg p hp).2,h p hp⟩)
    omega
  · subst ps
    have hh := fits_append hf
    have hbpre := (List.pairwise_append.mp hb).1
    have hbpost := (List.pairwise_append.mp hb).2.1
    have ht := II6_pre_bound pre hh.1 hbpre (fun q hq =>
      ⟨(hg q (List.mem_append_left _ hq)).1,(hg q (List.mem_append_left _ hq)).2,hpre q hq⟩)
    have htail : p.cost≤7+pre.length ∧ Fits (7+pre.length+1) post := hh.2
    -- hh.2 is the suffix fit; spell out the reduction rather than assuming
    -- the first prefix tree fills its budget.
    have h := II6_after_bound p post (7+pre.length) ht hp htail.1 htail.2 hbpost
      (fun q hq => hg q (List.mem_append_right _ (by simp [hq])))
    simp only [List.length_append,List.length_cons]
    omega

-- The preliminary II-4 prefix has h=0 and b>=2. At budget 7 its
-- first point is one of (a,b)=(2,2),(3,2),(4,2),(3,3).
def Heavy (p : ForkCode) : Prop := p.h=0 ∧ 2≤p.b

theorem II4_heavy_prefix_bound (ps : List ForkCode) (hf : Fits 7 ps) (hb : TupleBad ps)
    (hg : ∀ p ∈ ps, p.genuine ∧ Heavy p) : 7+ps.length≤12 := by
  cases ps with
  | nil => simp
  | cons p ps =>
    change p.cost≤7 ∧ Fits 8 ps at hf
    have hp := hg p (by simp)
    have hpa := hp.1.1
    have hph := hp.2.1
    have hpb := hp.2.2
    have hpc := hf.1
    unfold cost at hpc
    have hb' := List.pairwise_cons.mp hb
    by_cases h2 : p.b=2
    · have hmem : ∀ q ∈ ps, q∈([⟨0,2,2⟩,⟨0,3,2⟩,⟨0,3,3⟩] : List ForkCode) := by
        intro q hq
        have hqg := hg q (by simp [hq])
        have hqa := hqg.1.1
        have hqh := hqg.2.1
        have hqb := hqg.2.2
        have hbad := hb'.1 q hq
        unfold le at hbad
        have ha : q.a<4 := by omega
        have hcases : (q.a=2 ∧ q.b=2) ∨ (q.a=3 ∧ q.b=2) ∨ (q.a=3 ∧ q.b=3) := by omega
        rcases q with ⟨h,a,b⟩
        change h=0 at hqh
        change (a=2 ∧ b=2) ∨ (a=3 ∧ b=2) ∨ (a=3 ∧ b=3) at hcases
        subst h
        rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      have hn := bad_nodup hb'.2
      have hs : ps.toFinset ⊆ ([⟨0,2,2⟩,⟨0,3,2⟩,⟨0,3,3⟩] : List ForkCode).toFinset := by
        intro q hq
        simp only [List.mem_toFinset] at hq ⊢
        exact hmem q hq
      have hh := Finset.card_le_card hs
      rw [List.toFinset_card_of_nodup hn] at hh
      have hh' := List.toFinset_card_le ([⟨0,2,2⟩,⟨0,3,2⟩,⟨0,3,3⟩] : List ForkCode)
      simp only [List.length_cons,List.length_nil] at hh' ⊢
      omega
    · have hp3 : p.b=3 ∧ p.a=3 := by omega
      have hb2 (q : ForkCode) (hq : q∈ps) : q.h=0 ∧ q.b=2 := by
        have hqg := hg q (by simp [hq])
        have hqa := hqg.1.1
        have hqh := hqg.2.1
        have hqb := hqg.2.2
        have hbad := hb'.1 q hq
        unfold le at hbad
        omega
      cases ps with
      | nil => simp
      | cons q qs =>
        have hq := hb2 q (by simp)
        have hqfit : q.cost≤8 ∧ Fits 9 qs := hf.2
        have hc := hqfit.1
        unfold cost at hc
        have hpair := List.pairwise_cons.mp hb'.2
        have hmem : ∀ r ∈ qs, r∈([⟨0,2,2⟩,⟨0,3,2⟩,⟨0,4,2⟩] : List ForkCode) := by
          intro r hr
          have hh := hb2 r (by simp [hr])
          have hg' := (hg r (by simp [hr])).1.1
          have hn := hpair.1 r hr
          unfold le at hn
          have ha : r.a=2 ∨ r.a=3 ∨ r.a=4 := by omega
          rcases r with ⟨h,a,b⟩
          change h=0 ∧ b=2 at hh
          rcases hh with ⟨rfl,rfl⟩
          rcases ha with rfl|rfl|rfl <;> simp
        have hn := bad_nodup hpair.2
        have hs : qs.toFinset ⊆ ([⟨0,2,2⟩,⟨0,3,2⟩,⟨0,4,2⟩] : List ForkCode).toFinset := by
          intro r hr
          simp only [List.mem_toFinset] at hr ⊢
          exact hmem r hr
        have hh := Finset.card_le_card hs
        rw [List.toFinset_card_of_nodup hn] at hh
        have hh' := List.toFinset_card_le ([⟨0,2,2⟩,⟨0,3,2⟩,⟨0,4,2⟩] : List ForkCode)
        simp only [List.length_cons,List.length_nil] at hh' ⊢
        omega

-- A low (h=0,b<=1) pivot at budget <=12 forces the long arm of
-- every later branched tree to be <=11. Low trees use fixed short-arm
-- chains; positive-handle trees use fixed long-arm chains.
def labelII4Low (q : ForkCode) : Nat := if q.h=0 then q.b else 12+q.a

theorem II4_low_after (p : ForkCode) (ps : List ForkCode) (t : Nat)
    (ht : t≤12) (hp : p.h=0 ∧ p.b≤1) (hc : p.cost≤t)
    (hf : Fits (t+1) ps) (hb : TupleBad (p::ps))
    (hg : ∀ q ∈ ps, q.genuine ∧ legalII4 q) : t+1+ps.length≤637534208 := by
  have hbad := List.pairwise_cons.mp hb
  have hlabel (q : ForkCode) (hq : q∈ps) : labelII4Low q<24 := by
    obtain ⟨qg,ql⟩ := hg q hq
    have hba := qg.1
    have hbad' := hbad.1 q hq
    unfold le at hbad'
    unfold legalII4 at ql
    unfold cost at hc
    unfold labelII4Low
    split_ifs <;> omega
  have href : ∀ q ∈ ps, ∀ r ∈ ps, labelII4Low q=labelII4Low r → q.cost≤r.cost → q.le r := by
    intro q hq r hr he hv
    obtain ⟨qg,ql⟩ := hg q hq
    obtain ⟨rg,rl⟩ := hg r hr
    have hq' := hlabel q hq; have hr' := hlabel r hr
    have qba := qg.1; have rba := rg.1
    have hqbad := hbad.1 q hq; have hrbad := hbad.1 r hr
    unfold le at hqbad hrbad
    unfold cost at hc hv
    unfold legalII4 at ql rl
    unfold labelII4Low at he
    unfold le
    split_ifs at he <;> omega
  have hh := chain_partition_bound ps (t+1) 24 hf hbad.2 labelII4Low (fun q => q.cost)
    hlabel (by intro q hq; exact le_rfl) href
  norm_num at hh ⊢
  omega

-- A positive pivot after a nonempty heavy prefix: earlier pivot limits
-- all low short arms to <=3. The high residual splits into h<H or a<A.
def labelII4High (H : Nat) (q : ForkCode) : Nat :=
  if q.h=0 then q.b else if q.h<H then 4+(q.h-1) else 4+(H-1)+(q.a-1)

theorem II4_high_after_heavy (p : ForkCode) (ps : List ForkCode) (t : Nat)
    (ht : t≤12) (hp : 0<p.h ∧ p.b=1) (hc : p.cost≤t)
    (hf : Fits (t+1) ps) (hb : TupleBad (p::ps))
    (hg : ∀ q ∈ ps, q.genuine ∧ legalII4 q)
    (hlow : ∀ q ∈ ps, q.h=0 → q.b≤3) : t+1+ps.length≤637534208 := by
  have hbad := List.pairwise_cons.mp hb
  have hlabel (q : ForkCode) (hq : q∈ps) : labelII4High p.h q<24 := by
    obtain ⟨qg,ql⟩ := hg q hq
    have hba := qg.1
    have hbad' := hbad.1 q hq
    have hlo := hlow q hq
    unfold le at hbad'
    unfold legalII4 at ql
    unfold cost at hc
    unfold labelII4High
    split_ifs <;> omega
  have href : ∀ q ∈ ps, ∀ r ∈ ps, labelII4High p.h q=labelII4High p.h r → q.cost≤r.cost → q.le r := by
    intro q hq r hr he hv
    obtain ⟨qg,ql⟩ := hg q hq
    obtain ⟨rg,rl⟩ := hg r hr
    have qba := qg.1; have rba := rg.1
    have hql := hlow q hq; have hrl := hlow r hr
    unfold cost at hv
    unfold legalII4 at ql rl
    unfold labelII4High at he
    unfold le
    split_ifs at he <;> omega
  have hh := chain_partition_bound ps (t+1) 24 hf hbad.2 (labelII4High p.h) (fun q => q.cost)
    hlabel (by intro q hq; exact le_rfl) href
  norm_num at hh ⊢
  omega

-- When the very first suffix point is positive-handle, the original
-- row II-4 starts at budget 8. Its three chain labels 4,5,6 suffice.
def encodeII4First (H : Nat) (q : ForkCode) : Mixed.Item :=
  if q.h=0 then .fork q else if q.h<H then
    .chain (q.h+3) (q.a-1) else .chain (H+q.a+2) (q.h-H)

theorem II4_high_first (p : ForkCode) (ps : List ForkCode)
    (hp : 0<p.h ∧ p.b=1) (ha : 1 ≤ p.a) (hc : p.cost≤7)
    (hf : Fits 8 ps) (hb : TupleBad (p::ps))
    (hg : ∀ q ∈ ps, q.genuine ∧ legalII4 q) : 8+ps.length≤3145724 := by
  let enc := encodeII4First p.h
  have hbad := List.pairwise_cons.mp hb
  have hcost (q : ForkCode) (hq : q∈ps) : (enc q).cost=q.cost := by
    obtain ⟨qg,ql⟩ := hg q hq
    have hba := qg.1
    unfold legalII4 at ql
    simp only [enc,encodeII4First]
    split_ifs <;> simp only [Mixed.Item.cost,cost] <;> omega
  have hall (q : ForkCode) (hq : q∈ps) : (enc q).Allowed [0] (initial [0] [4,5,6]) := by
    obtain ⟨qg,ql⟩ := hg q hq
    have hba := qg.1
    have hn := hbad.1 q hq
    unfold legalII4 at ql
    unfold le at hn
    unfold cost at hc
    simp only [enc,encodeII4First]
    split_ifs with h0 hh
    · exact zero_fork_allowed qg h0 [4,5,6]
    · change q.h+3 ∈ ([4,5,6] : List Nat)
      simp only [List.mem_cons,List.mem_singleton]
      omega
    · change p.h+q.a+2 ∈ ([4,5,6] : List Nat)
      simp only [List.mem_cons,List.mem_singleton]
      omega
  have href (q r : ForkCode) (hq : q∈ps) (hr : r∈ps) (he : (enc q).le (enc r)) : q.le r := by
    obtain ⟨qg,ql⟩ := hg q hq
    obtain ⟨rg,rl⟩ := hg r hr
    have qba := qg.1; have rba := rg.1
    unfold legalII4 at ql rl
    simp only [enc,encodeII4First] at he
    split_ifs at he <;> simp only [Mixed.Item.le] at he <;> unfold le at * <;> omega
  have hfit : Mixed.Fits 8 (ps.map enc) := by
    have aux : ∀ (qs : List ForkCode) (t : Nat), Fits t qs →
        (∀ q ∈ qs, (enc q).cost=q.cost) → Mixed.Fits t (qs.map enc) := by
      intro qs
      induction qs with
      | nil => simp [Mixed.Fits]
      | cons q qs ih =>
        intro t h hcost'
        change q.cost≤t ∧ Fits (t+1) qs at h
        change (enc q).cost≤t ∧ Mixed.Fits (t+1) (qs.map enc)
        exact ⟨by rw [hcost' q (by simp)]; exact h.1,
          ih (t+1) h.2 (fun r hr => hcost' r (by simp [hr]))⟩
    exact aux ps 8 hf hcost
  have hbad' : Mixed.Bad (ps.map enc) := by
    unfold Mixed.Bad
    apply List.pairwise_map.mpr
    have aux : ∀ qs : List ForkCode, TupleBad qs →
        (∀ q ∈ qs, ∀ r ∈ qs, (enc q).le (enc r) → q.le r) →
        qs.Pairwise (fun q r => ¬ (enc q).le (enc r)) := by
      intro qs
      induction qs with
      | nil => simp
      | cons q qs ih =>
        intro h hrel
        have h' := List.pairwise_cons.mp h
        exact List.pairwise_cons.mpr ⟨fun r hr he => h'.1 r hr (hrel q (by simp) r (by simp [hr]) he),
          ih h'.2 (fun a ha b hb he => hrel a (by simp [ha]) b (by simp [hb]) he)⟩
    exact aux ps hbad.2 (fun q hq r hr he => href q r hq hr he)
  have hall' : ∀ x ∈ ps.map enc, x.Allowed [0] (initial [0] [4,5,6]) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact hall q hq
  obtain ⟨s,v,hr,hv⟩ := Mixed.simulate [0] (initial [0] [4,5,6]) 8 (ps.map enc)
    (initial [0] [4,5,6]) 8 Run.start hfit hbad' hall'
  have hu := row_II_4_bound hr
  simp only [List.length_map] at hv
  omega

-- A heavy first point excludes all later low short arms >=4. This
-- holds independently of what happens at intermediate budgets.
theorem heavy_limits_low {p q : ForkCode} (hp : p.genuine ∧ Heavy p)
    (hc : p.cost≤7) (hq : q.genuine) (hh : q.h=0) (hb : ¬ p.le q) : q.b≤3 := by
  have ha := hp.1.1
  have ph := hp.2.1
  have pb := hp.2.2
  have qa := hq.1
  unfold cost at hc
  unfold le at hb
  omega

-- A coarser alternate upper bound for the whole II-4 branch. We do
-- not claim the original tight numerical row applies to every prefix.
theorem II4_list_bound (ps : List ForkCode) (hf : Fits 7 ps) (hb : TupleBad ps)
    (hg : ∀ p ∈ ps, p.genuine ∧ legalII4 p) : 7+ps.length≤637534208 := by
  classical
  rcases first_split (fun p => ¬ Heavy p) ps with h|⟨pre,p,post,he,hpre,hp⟩
  · have hh := II4_heavy_prefix_bound ps hf hb (fun q hq => ⟨(hg q hq).1,not_not.mp (h q hq)⟩)
    omega
  · subst ps
    have hh := fits_append hf
    have hpair := List.pairwise_append.mp hb
    have ht := II4_heavy_prefix_bound pre hh.1 hpair.1 (fun q hq =>
      ⟨(hg q (List.mem_append_left _ hq)).1,not_not.mp (hpre q hq)⟩)
    have htail : p.cost≤7+pre.length ∧ Fits (7+pre.length+1) post := hh.2
    have hp' := hg p (by simp)
    have hgpost : ∀ q ∈ post, q.genuine ∧ legalII4 q := fun q hq =>
      hg q (List.mem_append_right _ (by simp [hq]))
    have hresult : 7+pre.length+1+post.length≤637534208 := by
      by_cases hzero : p.h=0
      · have hlow : p.h=0 ∧ p.b≤1 := by
          unfold Heavy at hp
          omega
        exact II4_low_after p post _ ht hlow htail.1 htail.2 hpair.2.1 hgpost
      · have hpos : 0<p.h ∧ p.b=1 := by
          have hlegal := hp'.2
          unfold legalII4 at hlegal
          omega
        cases pre with
        | nil =>
          simp only [List.length_nil,Nat.add_zero] at htail ⊢
          have h := II4_high_first p post hpos (by have := hp'.1.1; omega) htail.1 htail.2 hpair.2.1 hgpost
          omega
        | cons r rs =>
          have hr := hpre r (by simp)
          have hrg := (hg r (by simp)).1
          have hrfit : r.cost≤7 ∧ Fits 8 rs := hh.1
          have hrc : r.cost≤7 := hrfit.1
          have hlow : ∀ q ∈ post, q.h=0 → q.b≤3 := by
            intro q hq hzero'
            have hn := hpair.2.2 r (by simp) q (by simp [hq])
            exact heavy_limits_low ⟨hrg,not_not.mp hr⟩ hrc (hgpost q hq).1 hzero' hn
          have h := II4_high_after_heavy p post _ ht hpos htail.1 htail.2 hpair.2.1 hgpost hlow
          omega
    simp only [List.length_append,List.length_cons]
    omega

end ForkCode

-- Unconditional within the specified actual-tree prefix branches.
theorem rowII4_prefix_bound {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3≤len)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree)
    (hf : Embeds (seq ⟨2,by omega⟩) (Shape.fork 1 2 2).tree) : len≤637534204 := by
  obtain ⟨tail,ht,h1,h2,h3⟩ := q_prefix_suffix seq hb hlen (.fork 1 2 2) hs hq hf
  obtain ⟨ps,hl,hfit,hbad,hg⟩ := ForkCode.list_representation tail ht h1 h2 ForkCode.legalII4
    (fun i p hp => ForkCode.legalII4_of_avoids hp (h3 i))
  have h := ForkCode.II4_list_bound ps hfit hbad hg
  omega

theorem rowII6_prefix_bound {len : Nat} (seq : Fin len → RootedTree)
    (hb : BadSequence seq) (hlen : 3≤len)
    (hs : Embeds (seq ⟨0,by omega⟩) Shape.star3.tree)
    (hq : Embeds (seq ⟨1,by omega⟩) Shape.q.tree)
    (hf : Embeds (seq ⟨2,by omega⟩) (Shape.fork 0 3 2).tree) : len≤283467841532 := by
  obtain ⟨tail,ht,h1,h2,h3⟩ := q_prefix_suffix seq hb hlen (.fork 0 3 2) hs hq hf
  obtain ⟨ps,hl,hfit,hbad,hg⟩ := ForkCode.list_representation tail ht h1 h2 ForkCode.legalII6
    (fun i p hp => ForkCode.legalII6_of_avoids hp (h3 i))
  have h := ForkCode.II6_list_bound ps hfit hbad hg
  omega

end WeakTree3
