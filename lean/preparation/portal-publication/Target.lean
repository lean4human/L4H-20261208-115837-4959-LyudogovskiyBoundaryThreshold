import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset

/-- A zero-sized part is omitted. -/
def boundaryPart (k : ℕ) : Multiset ℕ := if k = 0 then 0 else {k}

/-- Transfer one unit between distinct part occurrences, permitting a new part. -/
def boundaryUnitTransfer {n : ℕ} (p q : Nat.Partition n) : Prop :=
  p ≠ q ∧ ∃ (s : Multiset ℕ) (a b : ℕ),
    p.parts = {a + 1} + boundaryPart b + s ∧
    q.parts = boundaryPart a + {b + 1} + s

private theorem boundaryTransferSymm {n : ℕ} {p q : Nat.Partition n}
    (h : boundaryUnitTransfer p q) : boundaryUnitTransfer q p := by
  obtain ⟨hne, s, a, b, hp, hq⟩ := h
  refine ⟨hne.symm, s, b, a, ?_, ?_⟩
  · simpa [add_comm, add_left_comm, add_assoc] using hq
  · simpa [add_comm, add_left_comm, add_assoc] using hp

/-- The partition graph on all native integer partitions of n. -/
def boundaryGraph (n : ℕ) : SimpleGraph (Nat.Partition n) where
  Adj := boundaryUnitTransfer
  symm := ⟨fun _ _ h => boundaryTransferSymm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All finite cliques in the partition graph. -/
noncomputable def boundaryCliques (n : ℕ) : Finset (Finset (Nat.Partition n)) := by
  classical
  exact Finset.univ.powerset.filter (fun s => (boundaryGraph n).IsClique (s : Set (Nat.Partition n)))

/-- Largest cardinality of a clique containing p, minus one. -/
noncomputable def boundaryLocalDimension {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((boundaryCliques n).filter (p ∈ ·)).sup (fun s => s.card - 1)

/-- Exact local simplex layer. -/
noncomputable def boundaryLayer (r n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p => boundaryLocalDimension p = r)

/-- Positive sizes at which the exact layer appears. -/
def boundaryLayerSizes (r : ℕ) : Set ℕ :=
  {n | 0 < n ∧ (boundaryLayer r n).Nonempty}

/-- Positive sizes having a transfer edge between consecutive exact layers. -/
def boundarySizes (r : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ p q : Nat.Partition n,
    (boundaryGraph n).Adj p q ∧
    boundaryLocalDimension p = r ∧ boundaryLocalDimension q = r + 1}

def boundaryTriangular (r : ℕ) : ℕ := r * (r + 1) / 2

/-- Problem 6.3, including the empty defining set at zero and the explicit
common minimum for every positive lower dimension. -/
def wishpool_target_prop : Prop :=
  boundarySizes 0 = ∅ ∧
  ∀ r : ℕ, 1 ≤ r →
    IsLeast (boundarySizes r) (boundaryTriangular (r + 1) + 1) ∧
    IsLeast (boundaryLayerSizes (r + 1)) (boundaryTriangular (r + 1) + 1)
