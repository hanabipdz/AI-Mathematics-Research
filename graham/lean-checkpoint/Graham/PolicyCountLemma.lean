import Graham.TagAudit

set_option maxHeartbeats 2000000
namespace Graham

theorem filtered_length_eq_card {α : Type*} [DecidableEq α]
    (l : List α) (p : α → Prop) [DecidablePred p] (hn : l.Nodup) :
    (l.filter (fun x => decide (p x))).length = (l.toFinset.filter p).card := by
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext x
  simp

theorem mapped_filter_length {α β : Type*} [DecidableEq β] [BEq β] [LawfulBEq β]
    (l : List α) (f : α → β) (v : β) :
    (((l.map fun k => (k, some (f k))).filter
      (fun z => z.2 == some v)).length) =
      (l.filter (fun k => decide (f k = v))).length := by
  simp only [List.filter_map, List.length_map]
  congr 2
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp_def, beq_iff_eq]

theorem mapped_option_filter_length {α β : Type*} [DecidableEq β] [BEq β]
    [LawfulBEq β] (l : List α) (f : α → Option β) (v : β) :
    (((l.map fun k => (k, f k)).filter (fun z => z.2 == some v)).length) =
      (l.filter (fun k => decide (f k = some v))).length := by
  simp only [List.filter_map, List.length_map]
  congr 2
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp_def, beq_iff_eq]

theorem table_count_eq_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    [BEq β] [LawfulBEq β] (ks : List α) (tbl : List (α × Option β))
    (f : α → Option β) (s : Finset α) (v : β) (hn : ks.Nodup)
    (ht : tbl = ks.map (fun k => (k, f k))) (hs : ks.toFinset = s) :
    (tbl.filter (fun z => z.2 == some v)).length =
      (s.filter (fun k => f k = some v)).card := by
  calc
    _ = ((ks.map (fun k => (k, f k))).filter (fun z => z.2 == some v)).length :=
      congrArg (fun l : List (α × Option β) => (l.filter (fun z => z.2 == some v)).length) ht
    _ = (ks.filter (fun k => decide (f k = some v))).length :=
      mapped_option_filter_length ks f v
    _ = (ks.toFinset.filter (fun k => f k = some v)).card :=
      filtered_length_eq_card ks _ hn
    _ = _ := congrArg (fun t : Finset α => (t.filter (fun k => f k = some v)).card) hs

end Graham
