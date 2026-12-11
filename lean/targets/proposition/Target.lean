import Mathlib

def ArcherLaudoneHigher132.image (word : List ℕ) (label : ℕ) : ℕ :=
  word.getD (label - 1) 0

def ArcherLaudoneHigher132.cycleFrom (word : List ℕ) (leader : ℕ) : List ℕ :=
  leader :: ((List.range word.length).map fun i => (image word)^[i + 1] leader).takeWhile
    (· ≠ leader)

def ArcherLaudoneHigher132.IsLeader (word : List ℕ) (label : ℕ) : Prop :=
  ∀ value ∈ cycleFrom word label, value ≤ label

instance (word : List ℕ) (label : ℕ) : Decidable (ArcherLaudoneHigher132.IsLeader word label) := by
  unfold ArcherLaudoneHigher132.IsLeader
  infer_instance

def ArcherLaudoneHigher132.theta (word : List ℕ) : List ℕ :=
  ((List.range' 1 word.length).filter fun label => decide (IsLeader word label)).flatMap
    (cycleFrom word)

def ArcherLaudoneHigher132.contains132 (word : List ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ [a, c, b].Sublist word

def ArcherLaudoneHigher132.avoiders (n k : ℕ) : Set (List ℕ) :=
  {word | word.Perm (List.range' 1 n) ∧ ∀ i ≤ k, ¬ contains132 (theta^[i] word)}

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (ArcherLaudoneHigher132.avoiders n 3).ncard = 3 * n - 4 ∧
    (ArcherLaudoneHigher132.avoiders n 4).ncard = 2 * n - 1 ∧
    (ArcherLaudoneHigher132.avoiders n 5).ncard = n + 2 ∧
    ∀ k : ℕ, 6 ≤ k → (ArcherLaudoneHigher132.avoiders n k).ncard = 5
