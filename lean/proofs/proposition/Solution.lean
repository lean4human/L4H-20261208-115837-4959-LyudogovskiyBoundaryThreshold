-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.Partitions.LyudogovskiyBoundary

open D5.S3.Combinatorics.Partitions.LyudogovskiySimplex

theorem wishpool_solution : wishpool_target_prop := by
  classical
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨_, p, q, hadj, hp, _⟩ := hn
    change (graph n).Adj p q at hadj
    change localDimension p = 0 at hp
    have hne := hadj.ne
    let C : Finset (Nat.Partition n) := {p, q}
    have hC : (graph n).IsClique (C : Set (Nat.Partition n)) := by
      simpa [C, SimpleGraph.isClique_pair] using fun _ : p ≠ q => hadj
    have hCp : p ∈ C := by simp [C]
    have hcard : C.card = 2 := by simp [C, hne]
    have hdim := clique_le_local C hC p hCp
    rw [hcard, hp] at hdim
    omega
  · intro r hr
    exact ⟨boundary_result r hr, ((threshold_result.1 (r + 1)).2)⟩
