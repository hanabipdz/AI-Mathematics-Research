import Tree3SpineBound

/-! A root-preserving map commuting with parents preserves LCAs.
The height-two matching interface below uses this stronger condition. -/
set_option maxHeartbeats 3000000
namespace WeakTree3.RootedTree

theorem embeds_of_parent_map {S T : RootedTree} (f : Fin S.n → Fin T.n)
    (hi : Function.Injective f) (hp : ∀ v, f (S.parent v) = T.parent (f v)) :
    Embeds S T := by
  have hit : ∀ k : Nat, ∀ v : Fin S.n,
      f ((S.parent^[k]) v) = (T.parent^[k]) (f v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,hp]
  have ha : ∀ u v, Ancestor S u v → Ancestor T (f u) (f v) := by
    intro u v h
    obtain ⟨k,_,hk⟩ := h
    exact T.ancestor_of_iterate _ _ k ((hit k v).symm.trans (congrArg f hk))
  refine ⟨f,hi,?_⟩
  intro w u v hw
  refine ⟨ha _ _ hw.1,ha _ _ hw.2.1,?_⟩
  intro z hzu hzv
  obtain ⟨k,_,hk⟩ := hzu
  let a := (S.parent^[k]) u
  have hza : f a = z := (hit k u).trans hk
  have hau : Ancestor S a u := S.ancestor_of_iterate _ _ k rfl
  have hav : Ancestor S a v := by
    obtain ⟨l,_,hl⟩ := hzv
    apply S.ancestor_of_iterate _ _ l
    apply hi
    exact (hit l v).trans (hl.trans hza.symm)
  have hh := ha _ _ (hw.2.2 a hau hav)
  simpa only [hza] using hh

-- A strict chain of four vertices gives the four-vertex path.
theorem path3_of_chain (T : RootedTree) (a b c d : Fin T.n)
    (hab : Ancestor T a b) (hbc : Ancestor T b c) (hcd : Ancestor T c d)
    (hab' : a.val < b.val) (hbc' : b.val < c.val) (hcd' : c.val < d.val) :
    Embeds (Shape.path 3).tree T := by
  have hac := T.ancestor_trans hab hbc
  have had := T.ancestor_trans hac hcd
  have hbd := T.ancestor_trans hbc hcd
  let f : Fin (Shape.path 3).size → Fin T.n := (fun i => (if i.val = 0 then a else (if i.val = 1 then b else (if i.val = 2 then c else d))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp [f] at hh ⊢ <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.path 3) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp [f,T.ancestor_refl,hab,hbc,hcd,hac,had,hbd]
  · intro w i j _ hn
    have h1 : ¬ i.val ≤ j.val :=
      fun h => hn.1 ((Shape.ancestor_iff (Shape.path 3) i j).mpr h)
    have h2 : ¬ j.val ≤ i.val :=
      fun h => hn.2 ((Shape.ancestor_iff (Shape.path 3) j i).mpr h)
    exact False.elim (by omega)

theorem parent_two_eq_root (T : RootedTree)
    (hp : ¬ Embeds (Shape.path 3).tree T) (v : Fin T.n) :
    T.parent (T.parent v) = T.root := by
  let b := T.parent v
  let a := T.parent b
  let r := T.parent a
  change a = T.root
  by_contra hn
  have ha : a.val ≠ 0 := fun h => hn (Fin.ext h)
  have hb : b.val ≠ 0 := by have hh : a.val ≤ b.val := T.parent_le b; omega
  have hv : v.val ≠ 0 := by have hh : b.val ≤ v.val := T.parent_le v; omega
  exact hp (T.path3_of_chain r a b v (T.parent_ancestor a)
    (T.parent_ancestor b) (T.parent_ancestor v)
    (T.decreases a ha) (T.decreases b hb) (T.decreases v hv))

theorem level_two_cover (T : RootedTree)
    (hh : ∀ v, T.parent (T.parent v) = T.root) (v : Fin T.n) :
    v = T.root ∨ v ∈ T.children T.root ∨
      (T.parent v ∈ T.children T.root ∧ v ∈ T.children (T.parent v)) := by
  classical
  by_cases hv : v = T.root
  · exact Or.inl hv
  by_cases hp : T.parent v = T.root
  · exact Or.inr (Or.inl ((T.mem_children _ _).mpr ⟨hv,hp⟩))
  · exact Or.inr (Or.inr
      ⟨(T.mem_children _ _).mpr ⟨hp,hh v⟩,
       (T.mem_children _ _).mpr ⟨hv,rfl⟩⟩)

-- The two layers can be matched separately. The second matching is
-- indexed by the image of the first one.
structure LevelTwoMatching (S T : RootedTree) where
  first : ↥(S.children S.root) → ↥(T.children T.root)
  first_inj : Function.Injective first
  second : (a : ↥(S.children S.root)) →
    ↥(S.children a.val) → ↥(T.children (first a).val)
  second_inj : ∀ a, Function.Injective (second a)

namespace LevelTwoMatching
variable {S T : RootedTree}

noncomputable def map (M : LevelTwoMatching S T)
    (hh : ∀ v, S.parent (S.parent v) = S.root) (v : Fin S.n) : Fin T.n := by
  classical
  exact if hv : v = S.root then T.root
    else if hp : S.parent v = S.root then
      (M.first ⟨v,(S.mem_children _ _).mpr ⟨hv,hp⟩⟩).val
    else
      let a : ↥(S.children S.root) :=
        ⟨S.parent v,(S.mem_children _ _).mpr ⟨hp,hh v⟩⟩
      (M.second a ⟨v,(S.mem_children _ _).mpr ⟨hv,rfl⟩⟩).val

theorem map_root (M : LevelTwoMatching S T)
    (hh : ∀ v, S.parent (S.parent v) = S.root) : M.map hh S.root = T.root := by
  classical
  simp [map]

theorem map_first (M : LevelTwoMatching S T)
    (hh : ∀ v, S.parent (S.parent v) = S.root)
    (a : ↥(S.children S.root)) : M.map hh a.val = (M.first a).val := by
  classical
  obtain ⟨ha,hpa⟩ := (S.mem_children _ _).mp a.property
  simp [map,ha,hpa]

theorem map_second (M : LevelTwoMatching S T)
    (hh : ∀ v, S.parent (S.parent v) = S.root)
    (a : ↥(S.children S.root)) (v : ↥(S.children a.val)) :
    M.map hh v.val = (M.second a v).val := by
  classical
  obtain ⟨hv,hpv⟩ := (S.mem_children _ _).mp v.property
  obtain ⟨ha,hpa⟩ := (S.mem_children _ _).mp a.property
  have hp : S.parent v.val ≠ S.root := by rw [hpv]; exact ha
  unfold map
  simp only [dif_neg hv, dif_neg hp]
  have he : (⟨S.parent v.val,(S.mem_children _ _).mpr ⟨hp,hh _⟩⟩ :
      ↥(S.children S.root)) = a := Subtype.ext hpv
  -- Eliminate the parent equality before comparing the dependent maps.
  have aux : ∀ (b : ↥(S.children S.root)) (h : v.val ∈ S.children b.val),
      b = a → (M.second b ⟨v.val,h⟩).val = (M.second a v).val := by
    intro b h he'
    subst b
    rfl
  exact aux _ _ he

theorem map_injective (M : LevelTwoMatching S T)
    (hh : ∀ v, S.parent (S.parent v) = S.root) :
    Function.Injective (M.map hh) := by
  classical
  have hparent (v : Fin S.n) : M.map hh (S.parent v) = T.parent (M.map hh v) := by
    rcases S.level_two_cover hh v with he|ha|⟨ha,hv⟩
    · rw [he,S.parent_root,M.map_root,T.parent_root]
    · obtain ⟨hv,hpv⟩ := (S.mem_children _ _).mp ha
      rw [hpv,M.map_root,M.map_first hh ⟨v,ha⟩]
      exact (((T.mem_children _ _).mp (M.first ⟨v,ha⟩).property).2).symm
    · rw [M.map_first hh ⟨S.parent v,ha⟩,M.map_second hh ⟨S.parent v,ha⟩ ⟨v,hv⟩]
      exact (((T.mem_children _ _).mp
        (M.second ⟨S.parent v,ha⟩ ⟨v,hv⟩).property).2).symm
  have hroot : ∀ v, M.map hh v = T.root → v = S.root := by
    intro v he
    rcases S.level_two_cover hh v with hv|ha|⟨ha,hv⟩
    · exact hv
    · rw [M.map_first hh ⟨v,ha⟩] at he
      exact False.elim (((T.mem_children _ _).mp (M.first ⟨v,ha⟩).property).1 he)
    · rw [M.map_second hh ⟨S.parent v,ha⟩ ⟨v,hv⟩] at he
      exact False.elim (((T.mem_children _ _).mp
        (M.second ⟨S.parent v,ha⟩ ⟨v,hv⟩).property).1 he)
  intro u v he
  rcases S.level_two_cover hh u with hu|hu|⟨hu,hu'⟩
  · subst u
    exact (hroot v (by rw [← he,M.map_root])).symm
  · rcases S.level_two_cover hh v with hv|hv|⟨hv,hv'⟩
    · subst v
      exact hroot u (by rw [he,M.map_root])
    · rw [M.map_first hh ⟨u,hu⟩,M.map_first hh ⟨v,hv⟩] at he
      exact congrArg Subtype.val (M.first_inj (Subtype.ext he))
    · have hh' := congrArg T.parent he
      rw [← hparent u,← hparent v] at hh'
      have hr := ((S.mem_children _ _).mp hu).2
      have heq : M.map hh S.root = M.map hh (S.parent v) := by rwa [hr] at hh'
      rw [M.map_root,M.map_first hh ⟨S.parent v,hv⟩] at heq
      exact False.elim (((T.mem_children _ _).mp (M.first ⟨S.parent v,hv⟩).property).1 heq.symm)
  · rcases S.level_two_cover hh v with hv|hv|⟨hv,hv'⟩
    · subst v
      exact hroot u (by rw [he,M.map_root])
    · have hh' := congrArg T.parent he
      rw [← hparent u,← hparent v,
        ((S.mem_children _ _).mp hv).2,M.map_root,M.map_first hh ⟨S.parent u,hu⟩] at hh'
      exact False.elim (((T.mem_children _ _).mp (M.first ⟨S.parent u,hu⟩).property).1 hh')
    · have hh' := congrArg T.parent he
      rw [← hparent u,← hparent v,M.map_first hh ⟨S.parent u,hu⟩,
        M.map_first hh ⟨S.parent v,hv⟩] at hh'
      have hp : S.parent u = S.parent v :=
        congrArg Subtype.val (M.first_inj (Subtype.ext hh'))
      rw [M.map_second hh ⟨S.parent u,hu⟩ ⟨u,hu'⟩,
        M.map_second hh ⟨S.parent v,hv⟩ ⟨v,hv'⟩] at he
      have aux : ∀ (a b : ↥(S.children S.root))
          (x : ↥(S.children a.val)) (y : ↥(S.children b.val)),
          (M.second a x).val = (M.second b y).val → a = b → x.val = y.val := by
        intro a b x y he' hab
        subst b
        exact congrArg Subtype.val (M.second_inj a (Subtype.ext he'))
      exact aux _ _ _ _ he (Subtype.ext hp)

theorem embeds (M : LevelTwoMatching S T)
    (hh : ∀ v, S.parent (S.parent v) = S.root) : Embeds S T := by
  classical
  apply embeds_of_parent_map (M.map hh) (M.map_injective hh)
  intro v
  rcases S.level_two_cover hh v with hv|ha|⟨ha,hv⟩
  · rw [hv,S.parent_root,M.map_root,T.parent_root]
  · have hp := ((S.mem_children _ _).mp ha).2
    rw [hp,M.map_root,M.map_first hh ⟨v,ha⟩]
    exact (((T.mem_children _ _).mp (M.first ⟨v,ha⟩).property).2).symm
  · have hp := ((S.mem_children _ _).mp hv).2
    rw [M.map_first hh ⟨S.parent v,ha⟩,M.map_second hh ⟨S.parent v,ha⟩ ⟨v,hv⟩]
    exact (((T.mem_children _ _).mp
      (M.second ⟨S.parent v,ha⟩ ⟨v,hv⟩).property).2).symm

noncomputable def ofChildMap (g : ↥(S.children S.root) → ↥(T.children T.root))
    (hg : Function.Injective g)
    (hc : ∀ a, (S.children a.val).card ≤ (T.children (g a).val).card) :
    LevelTwoMatching S T :=
  ⟨g,hg,fun a => headMap _ _ (hc a),fun a => headMap_injective _ _ (hc a)⟩

theorem embeds_of_child_map
    (hh : ∀ v, S.parent (S.parent v) = S.root)
    (g : ↥(S.children S.root) → ↥(T.children T.root)) (hg : Function.Injective g)
    (hc : ∀ a, (S.children a.val).card ≤ (T.children (g a).val).card) : Embeds S T :=
  (ofChildMap g hg hc).embeds hh

end LevelTwoMatching
end WeakTree3.RootedTree
