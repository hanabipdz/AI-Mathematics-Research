import Tree3Colored

/-! Six-vertex fork witnesses for the remaining third openings.
These lemmas take actual ancestor chains and LCA witnesses. -/
set_option maxHeartbeats 4000000
namespace WeakTree3.RootedTree

theorem F032_of_chains (T : RootedTree) {w a b c d e : Fin T.n}
    (nwa : w ≠ a) (nwd : w ≠ d) (hl : IsLCA T w a d)
    (hab : Ancestor T a b) (nab : a ≠ b)
    (hbc : Ancestor T b c) (nbc : b ≠ c)
    (hde : Ancestor T d e) (nde : d ≠ e) :
    Embeds (Shape.fork 0 3 2).tree T := by
  have hwb := T.ancestor_trans hl.1 hab
  have hwc := T.ancestor_trans hwb hbc
  have hwe := T.ancestor_trans hl.2.1 hde
  have hac := T.ancestor_trans hab hbc
  have hbd := lca_extend_left hl nwa hab
  have hcd := lca_extend_left hl nwa hac
  have hae := lca_extend_right hl nwd hde
  have hbe := lca_extend_right hbd nwd hde
  have hce := lca_extend_right hcd nwd hde
  have h1 := strict_ancestor_val T hl.1 nwa
  have h2 := strict_ancestor_val T hab nab
  have h3 := strict_ancestor_val T hbc nbc
  have h4 := strict_ancestor_val T hl.2.1 nwd
  have h5 := strict_ancestor_val T hde nde
  have nad := incomp_ne (proper_lca_incomp hl nwa nwd)
  have nbd := incomp_ne (proper_lca_incomp hbd
    (by intro he; have := congrArg Fin.val he; omega) nwd)
  have ncd := incomp_ne (proper_lca_incomp hcd
    (by intro he; have := congrArg Fin.val he; omega) nwd)
  have nae := incomp_ne (proper_lca_incomp hae nwa
    (by intro he; have := congrArg Fin.val he; omega))
  have nbe := incomp_ne (proper_lca_incomp hbe
    (by intro he; have := congrArg Fin.val he; omega)
    (by intro he; have := congrArg Fin.val he; omega))
  have nce := incomp_ne (proper_lca_incomp hce
    (by intro he; have := congrArg Fin.val he; omega)
    (by intro he; have := congrArg Fin.val he; omega))
  let f : Fin (Shape.fork 0 3 2).size → Fin T.n := (fun i => (if i.val = 0 then w else (if i.val = 1 then a else (if i.val = 2 then b else (if i.val = 3 then c else (if i.val = 4 then d else e))))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f] <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.fork 0 3 2) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hl.1,hl.2.1,hab,hbc,hde,hac,hwb,hwc,hwe]
  · intro p i j hl' hn
    rcases Shape.fork_lca_cases p i j hl' with ⟨hz,hh⟩|⟨hz,hh⟩|⟨hz,hi,hj⟩
    · exact False.elim (hn.1 ((Shape.ancestor_iff _ _ _).mpr hh))
    · exact False.elim (hn.2 ((Shape.ancestor_iff _ _ _).mpr hh))
    · fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hi hj <;>
        simp_all [f,hl,hbd,hcd,hae,hbe,hce,lca_symm hl,lca_symm hbd,
          lca_symm hcd,lca_symm hae,lca_symm hbe,lca_symm hce]

theorem F122_of_chains (T : RootedTree) {w a b c d : Fin T.n}
    (nw0 : w ≠ T.root) (nwa : w ≠ a) (nwc : w ≠ c) (hl : IsLCA T w a c)
    (hab : Ancestor T a b) (nab : a ≠ b)
    (hcd : Ancestor T c d) (ncd : c ≠ d) :
    Embeds (Shape.fork 1 2 2).tree T := by
  have hwd := T.ancestor_trans hl.2.1 hcd
  have hwb := T.ancestor_trans hl.1 hab
  have hbc := lca_extend_left hl nwa hab
  have had := lca_extend_right hl nwc hcd
  have hbd := lca_extend_right hbc nwc hcd
  have hrw := T.root_ancestor w
  have hra := T.ancestor_trans hrw hl.1
  have hrb := T.ancestor_trans hra hab
  have hrc := T.ancestor_trans hrw hl.2.1
  have hrd := T.ancestor_trans hrc hcd
  have h0 := strict_ancestor_val T hrw (Ne.symm nw0)
  have h1 := strict_ancestor_val T hl.1 nwa
  have h2 := strict_ancestor_val T hab nab
  have h3 := strict_ancestor_val T hl.2.1 nwc
  have h4 := strict_ancestor_val T hcd ncd
  have nac := incomp_ne (proper_lca_incomp hl nwa nwc)
  have nbc := incomp_ne (proper_lca_incomp hbc
    (by intro he; have := congrArg Fin.val he; omega) nwc)
  have nad := incomp_ne (proper_lca_incomp had nwa
    (by intro he; have := congrArg Fin.val he; omega))
  have nbd := incomp_ne (proper_lca_incomp hbd
    (by intro he; have := congrArg Fin.val he; omega)
    (by intro he; have := congrArg Fin.val he; omega))
  let f : Fin (Shape.fork 1 2 2).size → Fin T.n := (fun i => (if i.val = 0 then T.root else (if i.val = 1 then w else (if i.val = 2 then a else (if i.val = 3 then b else (if i.val = 4 then c else d))))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f] <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.fork 1 2 2) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hrw,hra,hrb,hrc,hrd,hl.1,hl.2.1,hab,hcd,hwb,hwd]
  · intro p i j hl' hn
    rcases Shape.fork_lca_cases p i j hl' with ⟨hz,hh⟩|⟨hz,hh⟩|⟨hz,hi,hj⟩
    · exact False.elim (hn.1 ((Shape.ancestor_iff _ _ _).mpr hh))
    · exact False.elim (hn.2 ((Shape.ancestor_iff _ _ _).mpr hh))
    · fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hi hj <;>
        simp_all [f,hl,hbc,had,hbd,lca_symm hl,lca_symm hbc,lca_symm had,lca_symm hbd]

theorem F131_of_chains (T : RootedTree) {w a b c d : Fin T.n}
    (nw0 : w ≠ T.root) (nwa : w ≠ a) (nwd : w ≠ d) (hl : IsLCA T w a d)
    (hab : Ancestor T a b) (nab : a ≠ b)
    (hbc : Ancestor T b c) (nbc : b ≠ c) :
    Embeds (Shape.fork 1 3 1).tree T := by
  have hwb := T.ancestor_trans hl.1 hab
  have hac := T.ancestor_trans hab hbc
  have hwc := T.ancestor_trans hl.1 hac
  have hbd := lca_extend_left hl nwa hab
  have hcd := lca_extend_left hl nwa hac
  have hrw := T.root_ancestor w
  have hra := T.ancestor_trans hrw hl.1
  have hrb := T.ancestor_trans hra hab
  have hrc := T.ancestor_trans hrb hbc
  have hrd := T.ancestor_trans hrw hl.2.1
  have h0 := strict_ancestor_val T hrw (Ne.symm nw0)
  have h1 := strict_ancestor_val T hl.1 nwa
  have h2 := strict_ancestor_val T hab nab
  have h3 := strict_ancestor_val T hbc nbc
  have h4 := strict_ancestor_val T hl.2.1 nwd
  have nad := incomp_ne (proper_lca_incomp hl nwa nwd)
  have nbd := incomp_ne (proper_lca_incomp hbd
    (by intro he; have := congrArg Fin.val he; omega) nwd)
  have ncd := incomp_ne (proper_lca_incomp hcd
    (by intro he; have := congrArg Fin.val he; omega) nwd)
  let f : Fin (Shape.fork 1 3 1).size → Fin T.n := (fun i => (if i.val = 0 then T.root else (if i.val = 1 then w else (if i.val = 2 then a else (if i.val = 3 then b else (if i.val = 4 then c else d))))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f] <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.fork 1 3 1) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hrw,hra,hrb,hrc,hrd,hl.1,hl.2.1,hab,hbc,hac,hwb,hwc]
  · intro p i j hl' hn
    rcases Shape.fork_lca_cases p i j hl' with ⟨hz,hh⟩|⟨hz,hh⟩|⟨hz,hi,hj⟩
    · exact False.elim (hn.1 ((Shape.ancestor_iff _ _ _).mpr hh))
    · exact False.elim (hn.2 ((Shape.ancestor_iff _ _ _).mpr hh))
    · fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hi hj <;>
        simp_all [f,hl,hbd,hcd,lca_symm hl,lca_symm hbd,lca_symm hcd]

end WeakTree3.RootedTree
