import GrahamR.LayerTables

namespace GrahamR
open Graham
set_option maxHeartbeats 4000000

theorem TailEmbedding.repeated_table_cycle {p n : ℕ} (E : TailEmbedding p n)
    (χ : Vertex n → Vertex n → Bool) (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (ht : E.Stable χ) {x y : Vertex p} (hxy : x ≠ y) {g : ℕ}
    (hg : 1024 ≤ g) (hg' : g < 2048)
    (hx : InternalTable E χ x g) (hy : InternalTable E χ y g) :
    ∃ a : CycleNode, cycleCode a = 1 + 8 * (g-1024) :=
  cycle_of_good hg hg' (E.layer_good_of_tables χ hs hn ht hxy hx hy)

end GrahamR
