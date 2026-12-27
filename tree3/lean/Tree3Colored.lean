import Tree3Crown

/-! A controlled union of finitely many chains. -/
namespace WeakTree3

theorem colored_desc_bound {n t K : Nat} (tag level : Fin n → Nat)
    (hk : ∀ i, tag i < K) (hc : ∀ i, tag i + level i ≤ t+i.val)
    (hd : ∀ i j, i < j → tag i = tag j → level j < level i) :
    t+n ≤ (t+1)*2^K := by
  let enc : Fin n → Mixed.Item := fun i => .chain (tag i) (level i)
  let xs := List.ofFn enc
  have hf : Mixed.Fits t xs := by
    apply Mixed.fits_ofFn
    exact hc
  have hb : Mixed.Bad xs := by
    apply List.pairwise_ofFn.mpr
    intro i j hij hle
    change tag i = tag j ∧ level i ≤ level j at hle
    have hh := hd i j hij hle.1
    omega
  let st := initial [] (List.range K)
  have hall : ∀ x ∈ xs, x.Allowed [] st := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    change tag i ∈ List.range K
    exact List.mem_range.mpr (hk i)
  obtain ⟨s,v,hr,hv⟩ := Mixed.simulate [] st t xs st t Run.start hf hb hall
  have hp := chain_run_potential hr
  have hp' : v+1 ≤ (v+1)*2^s.chains.length := by
    have hh : 1 ≤ (2 : Nat)^s.chains.length := by
      have hpos : 0 < (2 : Nat)^s.chains.length := Nat.pow_pos (by decide : 0 < 2)
      omega
    simpa using Nat.mul_le_mul_left (v+1) hh
  have hs : st.chains.length = K := by simp [st,initial]
  have hx : xs.length = n := by simp [xs]
  rw [hs] at hp
  omega

namespace RootedTree

inductive CrownDescription (T : RootedTree) where
  | line (h : T.ChainTree)
  | crown (p : CrownPartition T)

namespace CrownDescription

def label {T : RootedTree} : CrownDescription T → Nat
  | .line _ => 9
  | .crown p => 3*(p.A.card-1)+(p.B.card-1)

def level {T : RootedTree} : CrownDescription T → Nat
  | .line _ => T.n
  | .crown p => p.C.card

theorem label_lt {T : RootedTree} (p : CrownDescription T) : p.label < 10 := by
  cases p with
  | line => simp [label]
  | crown p =>
    have ha := p.sizeA_pos
    have hb := p.sizeB_pos
    have ha' := p.boundA
    have hb' := p.boundB
    change 3*(p.A.card-1)+(p.B.card-1) < 10
    omega

theorem cost_bound {T : RootedTree} (p : CrownDescription T) :
    p.label+p.level ≤ T.n+9 := by
  cases p with
  | line => change 9+T.n ≤ T.n+9; omega
  | crown p =>
    have ha := p.sizeA_pos
    have hb := p.sizeB_pos
    have ha' := p.boundA
    have hb' := p.boundB
    have hc := Finset.card_le_univ p.C
    simp only [Fintype.card_fin] at hc
    change 3*(p.A.card-1)+(p.B.card-1)+p.C.card ≤ T.n+9
    omega

theorem embeds_of_le {S T : RootedTree} (p : CrownDescription S)
    (q : CrownDescription T) (he : p.label = q.label) (hl : p.level ≤ q.level) :
    Embeds S T := by
  cases p with
  | line hp =>
    cases q with
    | line hq => exact chainTree_embeds_of_size hp hq hl
    | crown q =>
      have ha := q.sizeA_pos
      have hb := q.sizeB_pos
      have ha' := q.boundA
      have hb' := q.boundB
      change 9 = 3*(q.A.card-1)+(q.B.card-1) at he
      exact False.elim (by omega)
  | crown p =>
    cases q with
    | line hq =>
      have ha := p.sizeA_pos
      have hb := p.sizeB_pos
      have ha' := p.boundA
      have hb' := p.boundB
      change 3*(p.A.card-1)+(p.B.card-1) = 9 at he
      exact False.elim (by omega)
    | crown q =>
      have ha := p.sizeA_pos
      have hb := p.sizeB_pos
      have ha' := p.boundA
      have hb' := p.boundB
      have hA := q.sizeA_pos
      have hB := q.sizeB_pos
      have hA' := q.boundA
      have hB' := q.boundB
      change 3*(p.A.card-1)+(p.B.card-1) =
        3*(q.A.card-1)+(q.B.card-1) at he
      change p.C.card ≤ q.C.card at hl
      exact p.embeds_of_counts q hl (by omega) (by omega)

end CrownDescription

noncomputable def crownDescription (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 3 1).tree T) : CrownDescription T := by
  classical
  exact if h : T.ChainTree then .line h
    else .crown (T.crownPartitionOfBranch hs hf ((T.chainTree_or_branch).resolve_left h))

end RootedTree

theorem starPairBound_f031 : StarPairBound (.fork 0 3 1) := by
  intro len seq hb hl h0 h1
  let f : Fin (len-2) → Fin len := fun i => ⟨i.val+2,by have := i.isLt; omega⟩
  let tail : Fin (len-2) → RootedTree := seq ∘ f
  have hs (i : Fin (len-2)) : ¬ Embeds Shape.star3.tree (tail i) := by
    intro hi
    apply hb.2 ⟨0,by omega⟩ (f i) (by change 0 < i.val+2; omega)
    simpa only [tail, Function.comp_apply, h0] using hi
  have hf (i : Fin (len-2)) : ¬ Embeds (Shape.fork 0 3 1).tree (tail i) := by
    intro hi
    apply hb.2 ⟨1,by omega⟩ (f i) (by change 1 < i.val+2; omega)
    simpa only [tail, Function.comp_apply, h1] using hi
  let d (i : Fin (len-2)) := (tail i).crownDescription (hs i) (hf i)
  let tag := fun i => (d i).label
  let level := fun i => (d i).level
  have hk (i : Fin (len-2)) : tag i < 10 := (d i).label_lt
  have hc (i : Fin (len-2)) : tag i+level i ≤ 15+i.val := by
    have hh := (d i).cost_bound
    have hn := hb.1 (f i)
    change (seq (f i)).n ≤ i.val+2+4 at hn
    change tag i+level i ≤ (tail i).n+9 at hh
    change (tail i).n ≤ i.val+2+4 at hn
    omega
  have hd (i j : Fin (len-2)) (hij : i < j) (he : tag i = tag j) :
      level j < level i := by
    by_contra hn
    have hh : (d i).level ≤ (d j).level := by
      change level i ≤ level j
      omega
    have he' := (d i).embeds_of_le (d j) he hh
    exact hb.2 (f i) (f j) (by
      change i.val+2 < j.val+2
      have h : i.val < j.val := hij
      omega) he'
  have hh := colored_desc_bound tag level hk hc hd
  have hn : (15+1)*2^(10 : Nat)+2 ≤ TargetBound := by unfold TargetBound; norm_num
  omega

end WeakTree3
