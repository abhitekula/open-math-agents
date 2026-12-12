import OMAReductions.R_oeis_a140454_R1

-- Reduction oeis-a140454.R1.H3.R1 of step oeis-a140454.R1.H3
-- Credit: @abhitekula

/-!
# Splitting `a 7 = 74914 ∧ a 8 = 563533`

`H3` of `oeis-a140454.R1` fixes two terms of the sequence. They are independent counts: `a 7` counts
over `[0, 10^7)` and `a 8` over `[0, 10^8)`, and neither value says anything about the other. The second
needs far more computation than the first, so splitting them lets `a 7` be checked on its own
(one file within the checker's limits) while `a 8` stays open as a separate step.
-/

namespace OMA.R_oeis_a140454_R1_H3_R1

open OMA.S_oeis_a140454

/-- The seventh term: `74914` primes `p < 10^7` have `p^2 - 2` prime. -/
def H1 : Prop := a 7 = 74914

/-- The eighth term: `563533` primes `p < 10^8` have `p^2 - 2` prime. -/
def H2 : Prop := a 8 = 563533

theorem main : H1 → H2 → OMA.R_oeis_a140454_R1.H3 :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a140454_R1_H3_R1
