import Tree3Progress
import Tree3ParentMaps
import Tree3RemainingWitnesses
import Tree3Final

-- Compile only after all imported modules build successfully.
#print axioms WeakTree3.weakTree3_lower
#print axioms WeakTree3.exact_of_classification
#print axioms WeakTree3.RootedTree.lca_exists
#print axioms WeakTree3.ForkCode.fibre_bound
#check WeakTree3.ClassificationObligation
#check WeakTree3.exact_of_classification
#print axioms WeakTree3.Shape.fork_embedding_iff
#print axioms WeakTree3.ForkCode.simulate_forks
#print axioms WeakTree3.ForkCode.concrete_row_II_1_bound
#check WeakTree3.ForkCode.fork_row_bound
#print axioms WeakTree3.RootedTree.forbidden_of_antichain3
#print axioms WeakTree3.RootedTree.one_or_two_leaf_cover
#print axioms WeakTree3.RootedTree.forbidden_star_q_representation
#print axioms WeakTree3.RootedTree.rowII1_representation
#print axioms WeakTree3.rowII1_prefix_bound

#print axioms WeakTree3.Double.fork_into_double
#print axioms WeakTree3.Double.double_embedding
#print axioms WeakTree3.RootedTree.noF2_branch_ancestors
#print axioms WeakTree3.RootedTree.III1_outside_unique
#print axioms WeakTree3.RootedTree.III1_double_cover
#print axioms WeakTree3.RootedTree.DoublePartition.represents
#print axioms WeakTree3.RootedTree.III1_classification
#print axioms WeakTree3.rowIII1_prefix_bound

-- V6: mixed charging, exceptional deletion, and the third tight row.
#print axioms WeakTree3.Mixed.simulate
#print axioms WeakTree3.Mixed.certificate_bound
#print axioms WeakTree3.Mixed.one_exception_run
#print axioms WeakTree3.RootedTree.C211_of_long_inner
#print axioms WeakTree3.RootedTree.III2_minimal_inner
#print axioms WeakTree3.RootedTree.III2_cover
#print axioms WeakTree3.RootedTree.SidePartition.represents
#print axioms WeakTree3.RootedTree.exceptional_size
#print axioms WeakTree3.RootedTree.exceptional_embeds
#print axioms WeakTree3.RootedTree.III2_classification
#print axioms WeakTree3.rowIII2_suffix_run
#print axioms WeakTree3.rowIII2_prefix_bound

-- V7: the two Q-prefix mixed rows and an additional coarse branch.
#print axioms WeakTree3.ForkCode.avoids_orthant
#print axioms WeakTree3.ForkCode.II2_le
#print axioms WeakTree3.ForkCode.II3_le
#print axioms WeakTree3.fork_encoding_run
#print axioms WeakTree3.rowII2_suffix_run
#print axioms WeakTree3.rowII3_suffix_run
#print axioms WeakTree3.rowII2_prefix_bound
#print axioms WeakTree3.rowII3_prefix_bound
#print axioms WeakTree3.ForkCode.II5_label_reflects
#print axioms WeakTree3.row_II_5_aux_closed
#print axioms WeakTree3.rowII5_prefix_bound

-- V8: coarse chain partition, remaining Q-prefix branches and normalization.
#print axioms WeakTree3.chain_run_potential
#print axioms WeakTree3.ForkCode.chain_partition_bound_shift
#print axioms WeakTree3.ForkCode.II4_list_bound
#print axioms WeakTree3.ForkCode.II6_list_bound
#print axioms WeakTree3.rowII4_prefix_bound
#print axioms WeakTree3.rowII6_prefix_bound
#print axioms WeakTree3.q_suffix_after_expansion
#print axioms WeakTree3.q_path_suffix_bound
#print axioms WeakTree3.q_third_expansion
#print axioms WeakTree3.q_prefix_bound

-- V9: finite opening reductions and conditional global theorem.
#print axioms WeakTree3.Openings.bemb_iff
#print axioms WeakTree3.Openings.first_expansion
#print axioms WeakTree3.Openings.second_expansion
#print axioms WeakTree3.bad_replace_at
#print axioms WeakTree3.normalize_second_after_star
#print axioms WeakTree3.starPairBound_q
#print axioms WeakTree3.exact_of_remaining_openings

#print axioms WeakTree3.Openings.ThirdPattern.avoids
#print axioms WeakTree3.Openings.third_expansion
#print axioms WeakTree3.normalize_third_after_f211
#print axioms WeakTree3.starForkThirdBound_c112
#print axioms WeakTree3.starForkThirdBound_c211
#print axioms WeakTree3.exact_of_reduced_openings

-- V10: shallow binary size bound and the S3,path opening.
#print axioms WeakTree3.RootedTree.children_card_le_two
#print axioms WeakTree3.RootedTree.parent_three_eq_root
#print axioms WeakTree3.RootedTree.shallow_binary_size
#print axioms WeakTree3.Openings.bounded_bad_length
#print axioms WeakTree3.starPairBound_path

#print axioms WeakTree3.RootedTree.children_card_le_one_deep
#print axioms WeakTree3.RootedTree.parent_four_eq_root
#print axioms WeakTree3.RootedTree.deep_binary_size
#print axioms WeakTree3.starForkThirdBound_path

#print axioms WeakTree3.RootedTree.nonchain_small
#print axioms WeakTree3.Openings.chain_small_bad_length
#print axioms WeakTree3.starForkThirdBound_f041
#print axioms WeakTree3.RootedTree.broomAt_of_noF021
#print axioms WeakTree3.RootedTree.BroomPartition.embeds_of_counts
#print axioms WeakTree3.firstBound_f021
#print axioms WeakTree3.exact_of_v11_remaining

#print axioms WeakTree3.RootedTree.crownPartition
#print axioms WeakTree3.RootedTree.CrownPartition.embeds_of_counts
#print axioms WeakTree3.colored_desc_bound
#print axioms WeakTree3.starPairBound_f031
#print axioms WeakTree3.RootedTree.deep_spine_exists
#print axioms WeakTree3.RootedTree.SpinePartition.embeds_of_counts
#print axioms WeakTree3.starForkThirdBound_f032
#print axioms WeakTree3.exact_of_v11_remaining

#print axioms WeakTree3.RootedTree.embeds_of_parent_map
#print axioms WeakTree3.RootedTree.parent_two_eq_root
#print axioms WeakTree3.RootedTree.LevelTwoMatching.embeds_of_child_map

#print axioms WeakTree3.RootedTree.branch_is_root_of_noF111
#print axioms WeakTree3.RootedTree.internal_child_unique

#print axioms WeakTree3.RootedTree.children_card_le_one_of_noF111
#print axioms WeakTree3.RootedTree.internal_vertices_comparable_of_noF022
#print axioms WeakTree3.RootedTree.descendants_comparable_of_noF111

#print axioms WeakTree3.RootedTree.ChainLayout.embeds_of_counts
#print axioms WeakTree3.RootedTree.RootSplit.embeds_of_counts
#print axioms WeakTree3.RootedTree.short_spoke_exists
#print axioms WeakTree3.Short131.classify
#print axioms WeakTree3.starForkThirdBound_f131

#print axioms WeakTree3.RootedTree.short_arm_of_noF122
#print axioms WeakTree3.Thin122.classify
#print axioms WeakTree3.RootedTree.terminal_root_split
#print axioms WeakTree3.Terminal.plain_first_bound
#print axioms WeakTree3.Terminal.arithmetic_of_cherry
#print axioms WeakTree3.exact_of_v11_cherry_remaining

#print axioms WeakTree3.Terminal.encode_reflect
#print axioms WeakTree3.Terminal.arithmetic_bound
#print axioms WeakTree3.starPairBound_f121_of_terminal
#print axioms WeakTree3.exact_of_v11_four_remaining

#print axioms WeakTree3.RootedTree.spine_chain
#print axioms WeakTree3.RootedTree.leaf_children_unique

#print axioms WeakTree3.RootedTree.path3_free_size

#print axioms WeakTree3.starPairBound_f121

-- Final unconditional verification.
#print axioms WeakTree3.Path3Case.firstBound_path3
#print axioms WeakTree3.F111Case.firstBound_f111
#print axioms WeakTree3.starPairBound_f022
#print axioms WeakTree3.starForkThirdBound_f122
#print axioms WeakTree3.weak_tree3_exact
#print axioms WeakTree3.weakTree3_lower
