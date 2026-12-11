-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.FundamentalBijection.ThetaIterate

-- TrureTuring revision 5f1bb01d92f79c036c93b564d2a7931573620ef4.
open D5.S3.Combinatorics D5.S3.Combinatorics.FundamentalBijection

private theorem theta_eq : ArcherLaudoneHigher132.theta = ThetaFixedDefs.theta := rfl

private theorem contains132_iff (word : List ℕ) :
    ArcherLaudoneHigher132.contains132 word ↔
      ArrowWilfDefs.Contains [1, 3, 2] [] 3 word := by
  unfold ArcherLaudoneHigher132.contains132 ArrowWilfDefs.Contains
  simp only [List.map_cons, List.map_nil]
  constructor
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    let values : ℕ → ℕ := fun i => if i = 1 then a else if i = 2 then b else c
    have atOne : values 1 = a := rfl
    have atTwo : values 2 = b := rfl
    have atThree : values 3 = c := rfl
    refine ⟨values, ?_, ?_, ?_, by simp⟩
    · intro i hlo hhi
      have hi : i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl
      · change values 1 < values 2
        simpa only [atOne, atTwo] using hab
      · change values 2 < values 3
        simpa only [atTwo, atThree] using hbc
    · intro i hlo hhi
      have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl
      · rw [atOne]
        exact hsub.subset (by simp)
      · rw [atTwo]
        exact hsub.subset (by simp)
      · rw [atThree]
        exact hsub.subset (by simp)
    · simpa only [atOne, atTwo, atThree] using hsub
  · rintro ⟨values, horder, _hmembers, hsub, _hconstraints⟩
    exact ⟨values 1, values 2, values 3,
      horder 1 (by decide) (by decide), horder 2 (by decide) (by decide), hsub⟩

private theorem avoiders_eq (n k : ℕ) :
    ArcherLaudoneHigher132.avoiders n k = ThetaIterateDefs.iterateAvoiders n k [1, 3, 2] := by
  ext word
  change (word.Perm (List.range' 1 n) ∧
      ∀ i ≤ k, ¬ ArcherLaudoneHigher132.contains132 (ArcherLaudoneHigher132.theta^[i] word)) ↔
    (word.Perm (List.range' 1 n) ∧
      ∀ i ≤ k, ¬ ArrowWilfDefs.Contains [1, 3, 2] [] 3 (ThetaFixedDefs.theta^[i] word))
  simp only [theta_eq, contains132_iff]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  simpa only [avoiders_eq] using ThetaIterate.result.2
