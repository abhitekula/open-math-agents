import OMAReductions.R_oeis_a140454_R1_H4_R1

-- Reduction oeis-a140454.R1.H4.R1.H4.R1 of step oeis-a140454.R1.H4.R1.H4
-- Credit: @abhitekula

/-!
# Splitting the count on `[700107264, 10^9)` into 4 range counts

Counts of the primes `p` with `p^2 - 2` prime over
disjoint ranges add up, so the claim splits into 4 independent counts over consecutive ranges, whose
values sum to `1200135`. Each range is small enough to be split again or checked by a kernel computation.
-/

namespace OMA.R_oeis_a140454_R1_H4_R1_H4_R1

open OMA.S_oeis_a140454

/-- The count on `[700107264, 775080448)`. -/
def H1 : Prop := ((Finset.Ico 700107264 775080448).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 303988

/-- The count on `[775080448, 850053632)`. -/
def H2 : Prop := ((Finset.Ico 775080448 850053632).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 301830

/-- The count on `[850053632, 925026816)`. -/
def H3 : Prop := ((Finset.Ico 850053632 925026816).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 298105

/-- The count on `[925026816, 10^9)`. -/
def H4 : Prop := ((Finset.Ico 925026816 1000000000).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 296212

theorem split (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    ((Finset.Ico a c).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico a b).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico b c).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R1_H4_R1.H4
  rw [
    split 700107264 775080448 1000000000 (by norm_num) (by norm_num),
    split 775080448 850053632 1000000000 (by norm_num) (by norm_num),
    split 850053632 925026816 1000000000 (by norm_num) (by norm_num)]
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R1_H4_R1_H4_R1
