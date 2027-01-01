import Graham.RUP
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

namespace Graham
open Std.Tactic.BVDecide

def lratActions (s : String) : Array LRAT.IntAction :=
  (LRAT.parseLRATProof s.toUTF8).toOption.getD #[]

def LRATValid (b : BaseData) (texts : List (List String)) : Prop :=
  ∀ i : Fin b.covers.length, ∀ j : Fin (b.covers.get i).labels.length,
    LRAT.check (lratActions ((texts.getD i.val []).getD j.val ""))
      (augmented b (b.covers.get i) j.val) = true

instance lratValidDecidable (b : BaseData) (texts : List (List String)) :
    Decidable (LRATValid b texts) := by unfold LRATValid; infer_instance

theorem unsat_of_lrat {f : CNF} {s : String}
    (h : LRAT.check (lratActions s) f = true) : Unsat f := by
  have hu := LRAT.check_sound (lratActions s) f h
  intro σ hs
  have ht : Std.Sat.CNF.Sat σ f := by
    change Std.Sat.CNF.eval σ f = true
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨l,hl,he⟩ := hs c hc
    apply List.any_eq_true.mpr
    exact ⟨l,hl,by simpa [litTrue] using he⟩
  have hf := hu σ
  exact Bool.noConfusion (hf.symm.trans ht)

theorem noDouble_of_lrat {b : BaseData} {texts : List (List String)}
    (hc : Corresponds b) (hv : LRATValid b texts)
    {c : Cover} (hcm : c ∈ b.covers) (j : Fin c.labels.length) :
    NoDouble b c j.val := by
  obtain ⟨i,hi⟩ := List.get_of_mem hcm
  subst c
  intro f hf h0 h1 ha hb
  obtain ⟨σ,hσ⟩ := augmented_realized hc f hf h0 h1 ha hb
  exact unsat_of_lrat (hv i j) σ hσ

end Graham
