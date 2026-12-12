import OMAReductions.R_oeis_a140454_R1_H3_R1
import Mathlib

-- Credit: @abhitekula
-- Step oeis-a140454.R1.H3.R1.H1: a 7 = 74914, where a n counts the primes p < 10^n with p^2 - 2 prime.

/-!
A bitmask sieve plus one gcd test per survivor. For an interval `[lo, lo + w)`, the kernel builds a
bitmask of the offsets, clears the offsets `i` with `l ∣ lo + i` for the primes `l < 3164`, and
those with `(lo + i) % l = r` where `r * r % l = 2` (then `l ∣ (lo + i)^2 - 2`); all of this is a
few big-number shifts, ands and xors. The survivors are primes (no prime factor below
`sqrt (10^7)`). For each survivor `p`, `q = p * p - 2` is prime exactly when it is coprime to
`M2`, a product of all numbers below `Y = 840 * 2 ^ d2` that are `1` or `7` mod `8` and coprime to
`105`, times `7`: a prime factor `m ≤ sqrt q` of `q` has `2` as a square mod `m`, so `m % 8` is `1`
or `7` (`ZMod.exists_sq_eq_two_iff`), and `3`, `5` are not of that form. The survivors are visited
by splitting the mask in halves and skipping zero halves, with one `gcd (M2 % q) q` per survivor. Lemma `slice` proves that the kernel
count equals the statement's count on the interval; each interval is checked by `decide +kernel`.
-/

namespace OMA.P_oeis_a140454_R1_H3_R1_H1
/-! ### Kernel-side definitions -/

/-- `pw n = 2 ^ n`, as a shift (fast in the kernel). -/
def pw (n : ℕ) : ℕ := Nat.shiftLeft 1 n

theorem pw_eq (n : ℕ) : pw n = 2 ^ n := Nat.one_shiftLeft n

/-- `rep l m` has a bit at `0, l, 2 l, ..., (m - 1) l` and nowhere else. -/
def rep (l m : ℕ) : ℕ := (pw (l * m) - 1) / (pw l - 1)

/-- Bits at the offsets `i < W` with `(lo + i) % l = r`. -/
def cls (lo W l r : ℕ) : ℕ := rep l (W / l + 1) <<< ((r + l - lo % l) % l)

/-- Clear in `S` the bits that are set in `M`. -/
def strike (S M : ℕ) : ℕ := S ^^^ (S &&& M)

/-- Clear, for each `(l, r)` in `L`, the offsets `i` with `(lo + i) % l = r`. -/
def sieve (lo W : ℕ) (S : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  L.foldl (fun S e => strike S (cls lo W e.1 e.2)) S

/-- Survivors among the offsets `i < w`. -/
def surv (lo w W : ℕ) (L : List (ℕ × ℕ)) : ℕ := sieve lo W (pw w - 1) L

/-- The residues `c < 420` with `c % 8 = 1` or `7` that are coprime to `105`; with `840 - c`
they are all such residues below `840`. -/
def rp : List ℕ := [1, 17, 23, 31, 41, 47, 71, 73, 79, 89, 97, 103, 113, 121, 127, 137, 143, 151, 167, 169, 191, 193, 199, 209, 223, 233, 239, 241, 247, 257, 263, 271, 281, 289, 311, 313, 319, 337, 353, 359, 361, 367, 377, 383, 391, 401, 407, 409]

/-- The values `c * (840 - c)` for `c` in `rp`. -/
def vs : List ℕ := [839, 13991, 18791, 25079, 32759, 37271, 54599, 55991, 60119, 66839, 72071, 75911, 82151, 86999, 90551, 96311, 99671, 104039, 112391, 113399, 123959, 124871, 127559, 131879, 137591, 141431, 143639, 144359, 146471, 149831, 151751, 154199, 157079, 159239, 164519, 164951, 166199, 169511, 171911, 172679, 172919, 173591, 174551, 175031, 175559, 176039, 176231, 176279]

/-- `lf y` is the product of `v + y` over `v` in `vs`. -/
def lf (y : ℕ) : ℕ := Nat.mul (Nat.add 839 y) (Nat.mul (Nat.add 13991 y) (Nat.mul (Nat.add 18791 y) (Nat.mul (Nat.add 25079 y) (Nat.mul (Nat.add 32759 y) (Nat.mul (Nat.add 37271 y) (Nat.mul (Nat.add 54599 y) (Nat.mul (Nat.add 55991 y) (Nat.mul (Nat.add 60119 y) (Nat.mul (Nat.add 66839 y) (Nat.mul (Nat.add 72071 y) (Nat.mul (Nat.add 75911 y) (Nat.mul (Nat.add 82151 y) (Nat.mul (Nat.add 86999 y) (Nat.mul (Nat.add 90551 y) (Nat.mul (Nat.add 96311 y) (Nat.mul (Nat.add 99671 y) (Nat.mul (Nat.add 104039 y) (Nat.mul (Nat.add 112391 y) (Nat.mul (Nat.add 113399 y) (Nat.mul (Nat.add 123959 y) (Nat.mul (Nat.add 124871 y) (Nat.mul (Nat.add 127559 y) (Nat.mul (Nat.add 131879 y) (Nat.mul (Nat.add 137591 y) (Nat.mul (Nat.add 141431 y) (Nat.mul (Nat.add 143639 y) (Nat.mul (Nat.add 144359 y) (Nat.mul (Nat.add 146471 y) (Nat.mul (Nat.add 149831 y) (Nat.mul (Nat.add 151751 y) (Nat.mul (Nat.add 154199 y) (Nat.mul (Nat.add 157079 y) (Nat.mul (Nat.add 159239 y) (Nat.mul (Nat.add 164519 y) (Nat.mul (Nat.add 164951 y) (Nat.mul (Nat.add 166199 y) (Nat.mul (Nat.add 169511 y) (Nat.mul (Nat.add 171911 y) (Nat.mul (Nat.add 172679 y) (Nat.mul (Nat.add 172919 y) (Nat.mul (Nat.add 173591 y) (Nat.mul (Nat.add 174551 y) (Nat.mul (Nat.add 175031 y) (Nat.mul (Nat.add 175559 y) (Nat.mul (Nat.add 176039 y) (Nat.mul (Nat.add 176231 y) (Nat.mul (Nat.add 176279 y) 1)))))))))))))))))))))))))))))))))))))))))))))))

/-- Product of the numbers in `[840 k, 840 k + 840)` that are `1` or `7` mod `8` and coprime to
`105`: `(x + c) * (x + (840 - c)) = c * (840 - c) + x * (840 + x)` with `x = 840 k`. -/
def leaf (k : ℕ) : ℕ := lf (Nat.mul (Nat.mul 840 k) (Nat.add 840 (Nat.mul 840 k)))

/-- Balanced product of `leaf k` for `lo ≤ k < lo + 2 ^ d`. -/
def pr (d : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun lo => leaf lo) (fun d ih lo => ih lo * ih (lo + pw d)) d

/-- Total length of a list of dyadic blocks. -/
def tot : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2 ^ d + tot ds

/-- Product of `leaf k` for `lo ≤ k < lo + tot ds`. -/
def prl : List ℕ → ℕ → ℕ
  | [], _ => 1
  | d :: ds, lo => pr d lo * prl ds (lo + 2 ^ d)

/-- Divisible by every prime below `840 * tot ds` that is `1` or `7` mod `8`. -/
def M2 (ds : List ℕ) : ℕ := 7 * prl ds 0

def qq (p : ℕ) : ℕ := Nat.sub (Nat.mul p p) 2

/-- `1` if `gcd (R % q) q = 1`, else `0`. -/
def F (R q : ℕ) : ℕ := Nat.div 1 (Nat.gcd (Nat.mod R q) q)

/-- Sum of `F R (qq (b + i))` over the set bits `i < 2 ^ d` of `m`, skipping zero blocks. -/
def tcnt (R : ℕ) (d : ℕ) : ℕ → ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ)
    (fun b m => cond (Nat.beq (Nat.mod m 2) 0) 0 (F R (qq b)))
    (fun d ih b m => cond (Nat.beq m 0) 0
      (Nat.add (ih b (Nat.mod m (pw (pw d)))) (ih (Nat.add b (pw d)) (Nat.shiftRight m (pw d))))) d

/-! ### Bits of the sieve -/

theorem testBit_one' (i : ℕ) : Nat.testBit 1 i = decide (i = 0) := by
  cases i with
  | zero => rfl
  | succ j => rw [Nat.testBit_succ]; simp

def repS (l m : ℕ) : ℕ := ∑ k ∈ Finset.range m, (2 ^ l) ^ k

theorem rep_eq (l m : ℕ) (hl : 1 ≤ l) : rep l m = repS l m := by
  have h2 : 2 ≤ 2 ^ l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
  unfold rep repS
  rw [pw_eq, pw_eq, Nat.geomSum_eq h2 m, ← pow_mul]

theorem repS_succ (l m : ℕ) : repS l (m + 1) = 2 ^ l * repS l m + 1 := by
  unfold repS
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem testBit_repS (l : ℕ) (hl : 1 ≤ l) :
    ∀ m i, (repS l m).testBit i = true ↔ (i < l * m ∧ i % l = 0)
  | 0, i => by simp [repS]
  | m + 1, i => by
    rw [repS_succ, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega))]
    split_ifs with h
    · rw [testBit_one', decide_eq_true_eq, Nat.mod_eq_of_lt h]
      constructor
      · intro h0
        subst h0
        refine ⟨?_, rfl⟩
        rw [mul_add_one]
        omega
      · intro h0
        exact h0.2
    · rw [testBit_repS l hl m (i - l), mul_add_one]
      have e : i % l = (i - l) % l := by
        conv_lhs => rw [show i = (i - l) + l by omega]
        exact Nat.add_mod_right _ _
      rw [← e]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩

theorem testBit_rep (l m i : ℕ) (hl : 1 ≤ l) :
    (rep l m).testBit i = true ↔ (i < l * m ∧ i % l = 0) := by
  rw [rep_eq l m hl]
  exact testBit_repS l hl m i

theorem mod_lt_two (x l : ℕ) (h : x < l + l) :
    (x < l ∧ x % l = x) ∨ (l ≤ x ∧ x % l = x - l) := by
  by_cases hx : x < l
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem testBit_cls (lo W l r i : ℕ) (hl : 1 ≤ l) (hr : r < l) (hi : i < W) :
    (cls lo W l r).testBit i = true ↔ (lo + i) % l = r := by
  unfold cls
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_rep _ _ _ hl,
    Nat.add_mod lo i l]
  have hW : W < l * (W / l + 1) := Nat.lt_mul_div_succ W (by omega)
  have ha : lo % l < l := Nat.mod_lt _ (by omega)
  have hu : i % l < l := Nat.mod_lt _ (by omega)
  have hui : i % l ≤ i := Nat.mod_le i l
  have hs := mod_lt_two (r + l - lo % l) l (by omega)
  have hv := mod_lt_two (lo % l + i % l) l (by omega)
  generalize (r + l - lo % l) % l = s at hs ⊢
  have hsl : s < l := by omega
  have key : s ≤ i → ((i - s) % l = 0 ↔ i % l = s) := by
    intro hsi
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' hsi, Nat.ModEq, Nat.mod_eq_of_lt hsl]
    exact eq_comm
  have core : i % l = s ↔ (lo % l + i % l) % l = r := by omega
  rw [← core]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact (key h1).mp h3
  · intro h
    exact ⟨by omega, by omega, (key (by omega)).mpr h⟩

theorem testBit_strike (S M i : ℕ) :
    (strike S M).testBit i = (S.testBit i && !M.testBit i) := by
  unfold strike
  rw [Nat.testBit_xor, Nat.testBit_land]
  cases S.testBit i <;> cases M.testBit i <;> rfl

theorem testBit_sieve (lo W i : ℕ) (hi : i < W) : ∀ (L : List (ℕ × ℕ)) (S : ℕ),
    (∀ e ∈ L, 1 ≤ e.1 ∧ e.2 < e.1) →
    ((sieve lo W S L).testBit i = true ↔ (S.testBit i = true ∧ ∀ e ∈ L, (lo + i) % e.1 ≠ e.2))
  | [], S, _ => by simp [sieve]
  | e :: L, S, hL => by
    have he := hL e (List.mem_cons.mpr (Or.inl rfl))
    have hc := testBit_cls lo W e.1 e.2 i he.1 he.2 hi
    have ih := testBit_sieve lo W i hi L (strike S (cls lo W e.1 e.2))
      (fun e' h' => hL e' (List.mem_cons.mpr (Or.inr h')))
    have hs : sieve lo W S (e :: L) = sieve lo W (strike S (cls lo W e.1 e.2)) L := rfl
    rw [hs, ih, testBit_strike, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with h | h
      · subst h
        intro heq
        rw [hc.mpr heq] at h2
        exact absurd h2 (by decide)
      · exact h3 e' h
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, fun e' h' => h3 e' (List.mem_cons.mpr (Or.inr h'))⟩
      cases hb : (cls lo W e.1 e.2).testBit i
      · rfl
      · exact absurd (hc.mp hb) (h3 e (List.mem_cons.mpr (Or.inl rfl)))

theorem testBit_surv (lo w W i : ℕ) (L : List (ℕ × ℕ)) (hi : i < W)
    (hL : ∀ e ∈ L, 1 ≤ e.1 ∧ e.2 < e.1) :
    (surv lo w W L).testBit i = true ↔ (i < w ∧ ∀ e ∈ L, (lo + i) % e.1 ≠ e.2) := by
  unfold surv
  rw [testBit_sieve lo W i hi L _ hL, pw_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

/-! ### The product `M2` -/

/-- `lp y L` is the product of `v + y` over `v` in `L`. -/
def lp (y : ℕ) (L : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 1 (fun v _ ih => Nat.mul (Nat.add v y) ih) L

theorem lf_eq (y : ℕ) : lf y = lp y [839, 13991, 18791, 25079, 32759, 37271, 54599, 55991, 60119, 66839, 72071, 75911, 82151, 86999, 90551, 96311, 99671, 104039, 112391, 113399, 123959, 124871, 127559, 131879, 137591, 141431, 143639, 144359, 146471, 149831, 151751, 154199, 157079, 159239, 164519, 164951, 166199, 169511, 171911, 172679, 172919, 173591, 174551, 175031, 175559, 176039, 176231, 176279] := rfl

theorem lp_eq (y : ℕ) : ∀ L : List ℕ, lp y L = (L.map (fun v => v + y)).prod
  | [] => rfl
  | v :: L => by
    show (v + y) * lp y L = _
    rw [lp_eq y L, List.map_cons, List.prod_cons]

theorem lf_prod (y : ℕ) : lf y = (vs.map (fun v => v + y)).prod := by
  rw [lf_eq, lp_eq]
  rfl

theorem lf_dvd (y v : ℕ) (hv : v ∈ vs) : v + y ∣ lf y := by
  rw [lf_prod]
  exact List.dvd_prod (List.mem_map.mpr ⟨v, hv, rfl⟩)

theorem lf_prime (y q : ℕ) (hq : q.Prime) (h : q ∣ lf y) : ∃ v ∈ vs, q ∣ v + y := by
  rw [lf_prod] at h
  obtain ⟨a, ha, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
  exact ⟨v, hv, hd⟩

theorem vs_eq : vs = rp.map (fun c => c * (840 - c)) := by decide +kernel

theorem rp_le : ∀ c ∈ rp, 1 ≤ c ∧ c < 420 := by decide +kernel

theorem pair_eq (x c : ℕ) (hc : c ≤ 840) :
    c * (840 - c) + x * (840 + x) = (x + c) * (x + (840 - c)) := by
  have h840 : 840 - c + c = 840 := Nat.sub_add_cancel hc
  generalize 840 - c = d at h840 ⊢
  rw [← h840]
  ring

theorem leaf_lf (k : ℕ) : leaf k = lf (840 * k * (840 + 840 * k)) := by
  have hy : Nat.mul (Nat.mul 840 k) (Nat.add 840 (Nat.mul 840 k)) = 840 * k * (840 + 840 * k) := rfl
  unfold leaf
  rw [hy]

theorem dvd_leaf (k c : ℕ) (hc : c ∈ rp) :
    840 * k + c ∣ leaf k ∧ 840 * k + (840 - c) ∣ leaf k := by
  have hv : c * (840 - c) ∈ vs := by
    rw [vs_eq]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have h := lf_dvd (840 * k * (840 + 840 * k)) _ hv
  rw [pair_eq (840 * k) c (by have := (rp_le c hc).2; omega), ← leaf_lf] at h
  exact ⟨(Dvd.intro _ rfl).trans h, (Dvd.intro_left _ rfl).trans h⟩

theorem prime_dvd_leaf (q k : ℕ) (hq : q.Prime) (h : q ∣ leaf k) : q < 840 * k + 840 := by
  rw [leaf_lf] at h
  obtain ⟨v, hv, hd⟩ := lf_prime _ q hq h
  rw [vs_eq] at hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
  have hc' := rp_le c hc
  rw [pair_eq (840 * k) c (by omega)] at hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · have := Nat.le_of_dvd (by omega) h1
    omega
  · have := Nat.le_of_dvd (by omega) h1
    omega

theorem rp_mem_b : (List.range 420).all (fun c => !(decide (c % 8 = 1 ∨ c % 8 = 7) &&
    decide (c % 3 ≠ 0) && decide (c % 5 ≠ 0) && decide (c % 7 ≠ 0)) || rp.contains c) = true := by
  decide +kernel

theorem rp_mem (c : ℕ) (h1 : c < 420) (h8 : c % 8 = 1 ∨ c % 8 = 7) (h3 : c % 3 ≠ 0)
    (h5 : c % 5 ≠ 0) (h7 : c % 7 ≠ 0) : c ∈ rp := by
  have := List.all_eq_true.mp rp_mem_b c (List.mem_range.mpr h1)
  simpa [h8, h3, h5, h7] using this

theorem pr_zero (lo : ℕ) : pr 0 lo = leaf lo := rfl

theorem pr_succ (d lo : ℕ) : pr (d + 1) lo = pr d lo * pr d (lo + 2 ^ d) := by
  rw [← pw_eq]
  rfl

theorem pr_dvd : ∀ d lo k, lo ≤ k → k < lo + 2 ^ d → leaf k ∣ pr d lo
  | 0, lo, k, h1, h2 => by
    have : k = lo := by
      rw [pow_zero] at h2
      omega
    subst this
    rw [pr_zero]
  | d + 1, lo, k, h1, h2 => by
    rw [pr_succ]
    rw [pow_succ] at h2
    by_cases h : k < lo + 2 ^ d
    · exact Dvd.dvd.mul_right (pr_dvd d lo k h1 h) _
    · exact Dvd.dvd.mul_left (pr_dvd d (lo + 2 ^ d) k (by omega) (by omega)) _

theorem pr_prime (q : ℕ) (hq : q.Prime) (d : ℕ) :
    ∀ lo, q ∣ pr d lo → ∃ k, k < lo + 2 ^ d ∧ q ∣ leaf k := by
  induction d with
  | zero =>
    intro lo h
    rw [pr_zero] at h
    exact ⟨lo, by rw [pow_zero]; omega, h⟩
  | succ d ih =>
    intro lo h
    rw [pr_succ] at h
    rw [pow_succ]
    rcases hq.dvd_mul.mp h with h1 | h1
    · obtain ⟨k, hk, hd⟩ := ih lo h1
      exact ⟨k, by omega, hd⟩
    · obtain ⟨k, hk, hd⟩ := ih _ h1
      exact ⟨k, by omega, hd⟩

theorem prl_dvd : ∀ ds lo k, lo ≤ k → k < lo + tot ds → leaf k ∣ prl ds lo
  | [], lo, k, h1, h2 => by
    have h3 : tot [] = 0 := rfl
    omega
  | d :: ds, lo, k, h1, h2 => by
    have e : tot (d :: ds) = 2 ^ d + tot ds := rfl
    show leaf k ∣ pr d lo * prl ds (lo + 2 ^ d)
    by_cases h : k < lo + 2 ^ d
    · exact Dvd.dvd.mul_right (pr_dvd d lo k h1 h) _
    · exact Dvd.dvd.mul_left (prl_dvd ds (lo + 2 ^ d) k (by omega) (by omega)) _

theorem prl_prime (q : ℕ) (hq : q.Prime) (ds : List ℕ) :
    ∀ lo, q ∣ prl ds lo → ∃ k, k < lo + tot ds ∧ q ∣ leaf k := by
  induction ds with
  | nil =>
    intro lo h
    have h1 : q ∣ 1 := h
    have := Nat.le_of_dvd one_pos h1
    have := hq.two_le
    omega
  | cons d ds ih =>
    intro lo h
    have e : tot (d :: ds) = 2 ^ d + tot ds := rfl
    have h' : q ∣ pr d lo * prl ds (lo + 2 ^ d) := h
    rcases hq.dvd_mul.mp h' with h1 | h1
    · obtain ⟨k, hk, hd⟩ := pr_prime q hq d lo h1
      exact ⟨k, by omega, hd⟩
    · obtain ⟨k, hk, hd⟩ := ih _ h1
      exact ⟨k, by omega, hd⟩

/-- A prime factor of `p * p - 2` (with `p` an odd prime) is `1` or `7` mod `8`:
`2` is a square modulo it. -/
theorem sq_two_mod8 (p m : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hm : m.Prime)
    (hd : m ∣ p * p - 2) : m % 8 = 1 ∨ m % 8 = 7 := by
  have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpp : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hp2]
  have h9 : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
  have hm2 : m ≠ 2 := by
    rintro rfl
    omega
  have := Fact.mk hm
  have hsq : IsSquare (2 : ZMod m) := by
    refine ⟨(p : ZMod m), ?_⟩
    have h0 : ((p * p - 2 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (by omega), Nat.cast_mul, sub_eq_zero] at h0
    rw [h0]
    norm_num
  exact (ZMod.exists_sq_eq_two_iff hm2).mp hsq

theorem dvd_M2 (ds : List ℕ) (m : ℕ) (hm : m.Prime) (h8 : m % 8 = 1 ∨ m % 8 = 7)
    (hY : m < 840 * tot ds) : m ∣ M2 ds := by
  unfold M2
  by_cases h7 : m = 7
  · subst h7
    exact dvd_mul_right 7 _
  · apply Dvd.dvd.mul_left
    have h3 : m % 3 ≠ 0 := by
      intro h
      rcases hm.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    have h5 : m % 5 ≠ 0 := by
      intro h
      rcases hm.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    have h7' : m % 7 ≠ 0 := by
      intro h
      rcases hm.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    have hl : m ∣ leaf (m / 840) := by
      by_cases hlt : m % 840 < 420
      · have hc : m % 840 ∈ rp := rp_mem (m % 840) hlt (by omega) (by omega) (by omega) (by omega)
        have := (dvd_leaf (m / 840) (m % 840) hc).1
        rwa [Nat.div_add_mod] at this
      · have hc : 840 - m % 840 ∈ rp :=
          rp_mem (840 - m % 840) (by omega) (by omega) (by omega) (by omega) (by omega)
        have := (dvd_leaf (m / 840) (840 - m % 840) hc).2
        rwa [show 840 - (840 - m % 840) = m % 840 by omega, Nat.div_add_mod] at this
    exact hl.trans (prl_dvd ds 0 (m / 840) (Nat.zero_le _) (by omega))

/-- For `p` an odd prime with `840 * tot ds ≤ p * p - 2` and `p * p ≤ (840 * tot ds) ^ 2`,
`p * p - 2` is prime exactly when it is coprime to `M2 ds`. -/
theorem qtest (ds : List ℕ) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hY1 : 840 * tot ds + 2 ≤ p * p) (hY2 : p * p ≤ (840 * tot ds) * (840 * tot ds)) :
    Nat.gcd (M2 ds % (p * p - 2)) (p * p - 2) = 1 ↔ (p * p - 2).Prime := by
  have h9 : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
  have hpos : 1 ≤ tot ds := by
    by_contra h0
    have : tot ds = 0 := by omega
    rw [this] at hY2
    omega
  rw [← Nat.gcd_rec]
  constructor
  · intro hc
    by_contra hnp
    have hq1 : p * p - 2 ≠ 1 := by omega
    have hq0 : 0 < p * p - 2 := by omega
    have hmp := Nat.minFac_prime hq1
    have hsq := Nat.minFac_sq_le_self hq0 hnp
    rw [sq] at hsq
    have hmY : (p * p - 2).minFac < 840 * tot ds := by
      by_contra hge
      have := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
      omega
    have h8 := sq_two_mod8 p _ hp hp3 hmp (Nat.minFac_dvd _)
    have hM := dvd_M2 ds _ hmp h8 hmY
    have h1 := Nat.dvd_gcd (Nat.minFac_dvd (p * p - 2)) hM
    rw [hc] at h1
    exact hmp.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro hq
    refine (Nat.Prime.coprime_iff_not_dvd hq).mpr ?_
    intro hd
    unfold M2 at hd
    rcases hq.dvd_mul.mp hd with h7 | hpr
    · have := Nat.le_of_dvd (by norm_num) h7
      omega
    · obtain ⟨k, hk, hkd⟩ := prl_prime _ hq ds 0 hpr
      have := prime_dvd_leaf _ k hq hkd
      omega

/-! ### Counting over set bits -/

/-- `F M (qq (b + i))` summed over the set bits `i < n` of `m`. -/
def cnt (M b n m : ℕ) : ℕ := ∑ i ∈ Finset.range n, if m.testBit i then F M (qq (b + i)) else 0

theorem cnt_split (M b n m : ℕ) :
    cnt M b (n + n) m = cnt M b n (m % 2 ^ n) + cnt M (b + n) n (m >>> n) := by
  unfold cnt
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_shiftRight, Nat.add_assoc]

theorem cnt_zero (M b n : ℕ) : cnt M b n 0 = 0 := by
  unfold cnt
  simp

theorem cond_beq {α : Type} (x : ℕ) (a b : α) :
    cond (Nat.beq x 0) a b = if x = 0 then a else b := by
  cases x <;> rfl

theorem tcnt_zero (R b m : ℕ) : tcnt R 0 b m = if m % 2 = 0 then 0 else F R (qq b) :=
  cond_beq _ _ _

theorem tcnt_succ (R d b m : ℕ) : tcnt R (d + 1) b m =
    if m = 0 then 0 else tcnt R d b (m % 2 ^ 2 ^ d) + tcnt R d (b + 2 ^ d) (m >>> 2 ^ d) := by
  rw [← pw_eq (2 ^ d), ← pw_eq d]
  exact cond_beq _ _ _

theorem tcnt_spec (R : ℕ) : ∀ d b m, tcnt R d b m = cnt R b (2 ^ d) m
  | 0, b, m => by
    rw [tcnt_zero]
    unfold cnt
    rw [pow_zero, Finset.sum_range_one, Nat.testBit_zero, Nat.add_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  | d + 1, b, m => by
    rw [tcnt_succ, tcnt_spec R d, tcnt_spec R d, pow_succ, mul_two, cnt_split]
    split_ifs with h
    · subst h
      simp [cnt_zero]
    · rfl

/-! ### The count on one interval -/

/-- The count of the statement on an interval. -/
def C (lo hi : ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card

theorem C_split (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) : C a c = C a b + C b c := by
  unfold C
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

theorem C_self (a : ℕ) : C a a = 0 := by
  unfold C
  rw [Finset.Ico_self]
  rfl

theorem C_sum (lo w : ℕ) : C lo (lo + w) =
    ∑ i ∈ Finset.range w, if (lo + i).Prime ∧ ((lo + i) ^ 2 - 2).Prime then 1 else 0 := by
  unfold C
  rw [Finset.card_filter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- Each sieve entry `(l, r)` is either `(l, 0)` with `2 ≤ l < lo`, or has `r * r % l = 2`
with `l + 2 < lo * lo`. -/
def okE (lo : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (1 ≤ e.1) && decide (e.2 < e.1) &&
    ((decide (e.2 = 0) && decide (2 ≤ e.1) && decide (e.1 < lo)) ||
      (decide (e.2 * e.2 % e.1 = 2) && decide (e.1 + 2 < lo * lo)))

/-- If no offset of `[2, B1)` survives the entries `(l, 0)` of `L1`, every `2 ≤ m < B1` has a
divisor `l` with `(l, 0)` in `L1`. -/
theorem cover (B1 : ℕ) (L1 L : List (ℕ × ℕ)) (hsub : ∀ e ∈ L1, e ∈ L)
    (h0 : L1.all (fun e => decide (e.2 = 0) && decide (1 ≤ e.1)) = true)
    (h : surv 2 (B1 - 2) B1 L1 = 0) :
    ∀ m, 2 ≤ m → m < B1 → ∃ e ∈ L, e.2 = 0 ∧ e.1 ∣ m := by
  intro m h2 hB
  have h0' : ∀ e ∈ L1, e.2 = 0 ∧ 1 ≤ e.1 := by
    intro e he
    have := List.all_eq_true.mp h0 e he
    simpa using this
  have hb := testBit_surv 2 (B1 - 2) B1 (m - 2) L1 (by omega)
    (fun e he => ⟨(h0' e he).2, by rw [(h0' e he).1]; exact (h0' e he).2⟩)
  rw [h, Nat.zero_testBit] at hb
  have hn : ¬ (∀ e ∈ L1, (2 + (m - 2)) % e.1 ≠ e.2) := fun hall =>
    Bool.false_ne_true (hb.mpr ⟨by omega, hall⟩)
  push Not at hn
  obtain ⟨e, he, hm⟩ := hn
  refine ⟨e, hsub e he, (h0' e he).1, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [show 2 + (m - 2) = m by omega, (h0' e he).1] at hm
  exact hm

theorem okE_spec (lo : ℕ) (e : ℕ × ℕ) (h : okE lo e = true) :
    1 ≤ e.1 ∧ e.2 < e.1 ∧
      ((e.2 = 0 ∧ 2 ≤ e.1 ∧ e.1 < lo) ∨ (e.2 * e.2 % e.1 = 2 ∧ e.1 + 2 < lo * lo)) := by
  unfold okE at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem good_pass (lo p : ℕ) (e : ℕ × ℕ) (hok : okE lo e = true) (hlo : lo ≤ p)
    (hp : p.Prime) (hq : (p * p - 2).Prime) : p % e.1 ≠ e.2 := by
  obtain ⟨h1, h2, h3 | h3⟩ := okE_spec lo e hok
  · intro h
    rw [h3.1] at h
    rcases hp.eq_one_or_self_of_dvd e.1 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  · intro h
    have hl2 : 2 < e.1 := by
      have := Nat.mod_lt (e.2 * e.2) (show 0 < e.1 by omega)
      omega
    have hpp : p * p % e.1 = 2 % e.1 := by
      rw [Nat.mul_mod, h, h3.1, Nat.mod_eq_of_lt hl2]
    have hd : e.1 ∣ p * p - 2 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hpp)
    have hle : lo * lo ≤ p * p := Nat.mul_le_mul hlo hlo
    rcases hq.eq_one_or_self_of_dvd e.1 hd with h' | h' <;> omega

theorem surv_prime (B1 p : ℕ) (L : List (ℕ × ℕ))
    (hc : ∀ m, 2 ≤ m → m < B1 → ∃ e ∈ L, e.2 = 0 ∧ e.1 ∣ m) (h2 : 2 ≤ p)
    (hB : p < B1 * B1) (hs : ∀ e ∈ L, p % e.1 ≠ e.2) : p.Prime := by
  by_contra hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  rw [sq] at hsq
  have hmB : p.minFac < B1 := by
    by_contra hge
    have := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
    omega
  obtain ⟨e, he, h0, hd⟩ := hc p.minFac hmp.two_le hmB
  apply hs e he
  rw [h0]
  exact Nat.mod_eq_zero_of_dvd (hd.trans (Nat.minFac_dvd p))

theorem F_eq (R q : ℕ) : F R q = if Nat.gcd (R % q) q = 1 then 1 else 0 := by
  unfold F
  show 1 / Nat.gcd (R % q) q = _
  split_ifs with h
  · rw [h]
  · rcases Nat.eq_zero_or_pos (Nat.gcd (R % q) q) with h0 | h0
    · rw [h0, Nat.div_zero]
    · exact Nat.div_eq_of_lt (by omega)

theorem qq_eq (p : ℕ) : qq p = p * p - 2 := rfl

/-- The sieve and the gcd test count exactly the statement on `[lo, lo + w)`. -/
theorem slice (lo w d B1 : ℕ) (ds : List ℕ) (L : List (ℕ × ℕ)) (hL : L.all (okE lo) = true)
    (hc : ∀ m, 2 ≤ m → m < B1 → ∃ e ∈ L, e.2 = 0 ∧ e.1 ∣ m) (hw : w ≤ 2 ^ d)
    (hB : lo + w ≤ B1 * B1) (hlo : 3 ≤ lo) (hY1 : 840 * tot ds + 2 ≤ lo * lo)
    (hY2 : (lo + w) * (lo + w) ≤ (840 * tot ds) * (840 * tot ds)) :
    tcnt (M2 ds) d lo (surv lo w (2 ^ d) L) = C lo (lo + w) := by
  have hok : ∀ e ∈ L, okE lo e = true := List.all_eq_true.mp hL
  have hL' : ∀ e ∈ L, 1 ≤ e.1 ∧ e.2 < e.1 := fun e he =>
    ⟨(okE_spec lo e (hok e he)).1, (okE_spec lo e (hok e he)).2.1⟩
  rw [tcnt_spec, C_sum]
  unfold cnt
  have key : ∀ i ∈ Finset.range (2 ^ d),
      (if (surv lo w (2 ^ d) L).testBit i then F (M2 ds) (qq (lo + i)) else 0) =
      (if i < w ∧ ((lo + i).Prime ∧ ((lo + i) ^ 2 - 2).Prime) then 1 else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hb := testBit_surv lo w (2 ^ d) i L hi hL'
    have hpp : lo * lo ≤ (lo + i) * (lo + i) := Nat.mul_le_mul (by omega) (by omega)
    by_cases hS : (surv lo w (2 ^ d) L).testBit i = true
    · obtain ⟨hiw, hpass⟩ := hb.mp hS
      have hP : (lo + i).Prime := surv_prime B1 (lo + i) L hc (by omega) (by omega) hpass
      have hup : (lo + i) * (lo + i) ≤ (840 * tot ds) * (840 * tot ds) :=
        le_trans (Nat.mul_le_mul (by omega) (by omega)) hY2
      have hqt := qtest ds (lo + i) hP (by omega) (by omega) hup
      rw [if_pos hS, F_eq, qq_eq, sq]
      by_cases hq : ((lo + i) * (lo + i) - 2).Prime
      · rw [if_pos (hqt.mpr hq), if_pos ⟨hiw, hP, hq⟩]
      · rw [if_neg (fun h => hq (hqt.mp h)), if_neg (fun h => hq h.2.2)]
    · rw [if_neg hS, if_neg]
      rintro ⟨hiw, hP, hQ⟩
      apply hS
      apply hb.mpr
      refine ⟨hiw, fun e he => good_pass lo (lo + i) e (hok e he) (by omega) hP ?_⟩
      rwa [sq] at hQ
  rw [Finset.sum_congr rfl key]
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ d = w + k := ⟨2 ^ d - w, by omega⟩
  rw [hk, Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range k, if w + x < w ∧ ((lo + (w + x)).Prime ∧
      ((lo + (w + x)) ^ 2 - 2).Prime) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun x _ => if_neg (fun h => absurd h.1 (by omega)))
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [hi, true_and]

theorem C_yes (x s : ℕ) (h0 : C 0 x = s) (hP : x.Prime ∧ (x ^ 2 - 2).Prime) :
    C 0 (x + 1) = s + 1 := by
  rw [C_split 0 x (x + 1) (Nat.zero_le _) (Nat.le_succ _), h0]
  unfold C
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton, if_pos hP]
  rfl

theorem C_no (x s : ℕ) (h0 : C 0 x = s) (hP : ¬ (x.Prime ∧ (x ^ 2 - 2).Prime)) :
    C 0 (x + 1) = s := by
  rw [C_split 0 x (x + 1) (Nat.zero_le _) (Nat.le_succ _), h0]
  unfold C
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton, if_neg hP]
  rfl

/-- Primes below `64`, for `[64, 3360)`. -/
def Ls1 : List (ℕ × ℕ) := [(2, 0), (3, 0), (5, 0), (7, 0), (11, 0), (13, 0), (17, 0), (19, 0), (23, 0), (29, 0), (31, 0), (37, 0), (41, 0), (43, 0), (47, 0), (53, 0), (59, 0), (61, 0)]

/-- Square roots of `2` modulo the primes up to `1000` that are `1` or `7` mod `8`. -/
def Ls2 : List (ℕ × ℕ) := [(7, 3), (7, 4), (17, 6), (17, 11), (23, 5), (23, 18), (31, 8), (31, 23), (41, 17), (41, 24), (47, 7), (47, 40), (71, 12), (71, 59), (73, 32), (73, 41), (79, 9), (79, 70), (89, 25), (89, 64), (97, 14), (97, 83), (103, 38), (103, 65), (113, 51), (113, 62), (127, 16), (127, 111), (137, 31), (137, 106), (151, 46), (151, 105), (167, 13), (167, 154), (191, 57), (191, 134), (193, 52), (193, 141), (199, 20), (199, 179), (223, 15), (223, 208), (233, 85), (233, 148), (239, 99), (239, 140), (241, 22), (241, 219), (257, 60), (257, 197), (263, 110), (263, 153), (271, 96), (271, 175), (281, 132), (281, 149), (311, 66), (311, 245), (313, 120), (313, 193), (337, 26), (337, 311), (353, 167), (353, 186), (359, 19), (359, 340), (367, 79), (367, 288), (383, 137), (383, 246), (401, 53), (401, 348), (409, 97), (409, 312), (431, 188), (431, 243), (433, 206), (433, 227), (439, 21), (439, 418), (449, 30), (449, 419), (457, 80), (457, 377), (463, 203), (463, 260), (479, 187), (479, 292), (487, 91), (487, 396), (503, 157), (503, 346), (521, 249), (521, 272), (569, 201), (569, 368), (577, 34), (577, 543), (593, 142), (593, 451), (599, 166), (599, 433), (601, 222), (601, 379), (607, 194), (607, 413), (617, 296), (617, 321), (631, 94), (631, 537), (641, 67), (641, 574), (647, 36), (647, 611), (673, 283), (673, 390), (719, 324), (719, 395), (727, 27), (727, 700), (743, 102), (743, 641), (751, 113), (751, 638), (761, 73), (761, 688), (769, 133), (769, 636), (809, 195), (809, 614), (823, 284), (823, 539), (839, 29), (839, 810), (857, 163), (857, 694), (863, 251), (863, 612), (881, 42), (881, 839), (887, 202), (887, 685), (911, 176), (911, 735), (919, 125), (919, 794), (929, 240), (929, 689), (937, 81), (937, 856), (953, 461), (953, 492), (967, 44), (967, 923), (977, 212), (977, 765), (983, 450), (983, 533), (991, 420), (991, 571)]

def Ls : List (ℕ × ℕ) := Ls1 ++ Ls2

/-- Primes below `3164`, for `[3360, 10^7)`. -/
def Lb1 : List (ℕ × ℕ) := [(2, 0), (3, 0), (5, 0), (7, 0), (11, 0), (13, 0), (17, 0), (19, 0), (23, 0), (29, 0), (31, 0), (37, 0), (41, 0), (43, 0), (47, 0), (53, 0), (59, 0), (61, 0), (67, 0), (71, 0), (73, 0), (79, 0), (83, 0), (89, 0), (97, 0), (101, 0), (103, 0), (107, 0), (109, 0), (113, 0), (127, 0), (131, 0), (137, 0), (139, 0), (149, 0), (151, 0), (157, 0), (163, 0), (167, 0), (173, 0), (179, 0), (181, 0), (191, 0), (193, 0), (197, 0), (199, 0), (211, 0), (223, 0), (227, 0), (229, 0), (233, 0), (239, 0), (241, 0), (251, 0), (257, 0), (263, 0), (269, 0), (271, 0), (277, 0), (281, 0), (283, 0), (293, 0), (307, 0), (311, 0), (313, 0), (317, 0), (331, 0), (337, 0), (347, 0), (349, 0), (353, 0), (359, 0), (367, 0), (373, 0), (379, 0), (383, 0), (389, 0), (397, 0), (401, 0), (409, 0), (419, 0), (421, 0), (431, 0), (433, 0), (439, 0), (443, 0), (449, 0), (457, 0), (461, 0), (463, 0), (467, 0), (479, 0), (487, 0), (491, 0), (499, 0), (503, 0), (509, 0), (521, 0), (523, 0), (541, 0), (547, 0), (557, 0), (563, 0), (569, 0), (571, 0), (577, 0), (587, 0), (593, 0), (599, 0), (601, 0), (607, 0), (613, 0), (617, 0), (619, 0), (631, 0), (641, 0), (643, 0), (647, 0), (653, 0), (659, 0), (661, 0), (673, 0), (677, 0), (683, 0), (691, 0), (701, 0), (709, 0), (719, 0), (727, 0), (733, 0), (739, 0), (743, 0), (751, 0), (757, 0), (761, 0), (769, 0), (773, 0), (787, 0), (797, 0), (809, 0), (811, 0), (821, 0), (823, 0), (827, 0), (829, 0), (839, 0), (853, 0), (857, 0), (859, 0), (863, 0), (877, 0), (881, 0), (883, 0), (887, 0), (907, 0), (911, 0), (919, 0), (929, 0), (937, 0), (941, 0), (947, 0), (953, 0), (967, 0), (971, 0), (977, 0), (983, 0), (991, 0), (997, 0), (1009, 0), (1013, 0), (1019, 0), (1021, 0), (1031, 0), (1033, 0), (1039, 0), (1049, 0), (1051, 0), (1061, 0), (1063, 0), (1069, 0), (1087, 0), (1091, 0), (1093, 0), (1097, 0), (1103, 0), (1109, 0), (1117, 0), (1123, 0), (1129, 0), (1151, 0), (1153, 0), (1163, 0), (1171, 0), (1181, 0), (1187, 0), (1193, 0), (1201, 0), (1213, 0), (1217, 0), (1223, 0), (1229, 0), (1231, 0), (1237, 0), (1249, 0), (1259, 0), (1277, 0), (1279, 0), (1283, 0), (1289, 0), (1291, 0), (1297, 0), (1301, 0), (1303, 0), (1307, 0), (1319, 0), (1321, 0), (1327, 0), (1361, 0), (1367, 0), (1373, 0), (1381, 0), (1399, 0), (1409, 0), (1423, 0), (1427, 0), (1429, 0), (1433, 0), (1439, 0), (1447, 0), (1451, 0), (1453, 0), (1459, 0), (1471, 0), (1481, 0), (1483, 0), (1487, 0), (1489, 0), (1493, 0), (1499, 0), (1511, 0), (1523, 0), (1531, 0), (1543, 0), (1549, 0), (1553, 0), (1559, 0), (1567, 0), (1571, 0), (1579, 0), (1583, 0), (1597, 0), (1601, 0), (1607, 0), (1609, 0), (1613, 0), (1619, 0), (1621, 0), (1627, 0), (1637, 0), (1657, 0), (1663, 0), (1667, 0), (1669, 0), (1693, 0), (1697, 0), (1699, 0), (1709, 0), (1721, 0), (1723, 0), (1733, 0), (1741, 0), (1747, 0), (1753, 0), (1759, 0), (1777, 0), (1783, 0), (1787, 0), (1789, 0), (1801, 0), (1811, 0), (1823, 0), (1831, 0), (1847, 0), (1861, 0), (1867, 0), (1871, 0), (1873, 0), (1877, 0), (1879, 0), (1889, 0), (1901, 0), (1907, 0), (1913, 0), (1931, 0), (1933, 0), (1949, 0), (1951, 0), (1973, 0), (1979, 0), (1987, 0), (1993, 0), (1997, 0), (1999, 0), (2003, 0), (2011, 0), (2017, 0), (2027, 0), (2029, 0), (2039, 0), (2053, 0), (2063, 0), (2069, 0), (2081, 0), (2083, 0), (2087, 0), (2089, 0), (2099, 0), (2111, 0), (2113, 0), (2129, 0), (2131, 0), (2137, 0), (2141, 0), (2143, 0), (2153, 0), (2161, 0), (2179, 0), (2203, 0), (2207, 0), (2213, 0), (2221, 0), (2237, 0), (2239, 0), (2243, 0), (2251, 0), (2267, 0), (2269, 0), (2273, 0), (2281, 0), (2287, 0), (2293, 0), (2297, 0), (2309, 0), (2311, 0), (2333, 0), (2339, 0), (2341, 0), (2347, 0), (2351, 0), (2357, 0), (2371, 0), (2377, 0), (2381, 0), (2383, 0), (2389, 0), (2393, 0), (2399, 0), (2411, 0), (2417, 0), (2423, 0), (2437, 0), (2441, 0), (2447, 0), (2459, 0), (2467, 0), (2473, 0), (2477, 0), (2503, 0), (2521, 0), (2531, 0), (2539, 0), (2543, 0), (2549, 0), (2551, 0), (2557, 0), (2579, 0), (2591, 0), (2593, 0), (2609, 0), (2617, 0), (2621, 0), (2633, 0), (2647, 0), (2657, 0), (2659, 0), (2663, 0), (2671, 0), (2677, 0), (2683, 0), (2687, 0), (2689, 0), (2693, 0), (2699, 0), (2707, 0), (2711, 0), (2713, 0), (2719, 0), (2729, 0), (2731, 0), (2741, 0), (2749, 0), (2753, 0), (2767, 0), (2777, 0), (2789, 0), (2791, 0), (2797, 0), (2801, 0), (2803, 0), (2819, 0), (2833, 0), (2837, 0), (2843, 0), (2851, 0), (2857, 0), (2861, 0), (2879, 0), (2887, 0), (2897, 0), (2903, 0), (2909, 0), (2917, 0), (2927, 0), (2939, 0), (2953, 0), (2957, 0), (2963, 0), (2969, 0), (2971, 0), (2999, 0), (3001, 0), (3011, 0), (3019, 0), (3023, 0), (3037, 0), (3041, 0), (3049, 0), (3061, 0), (3067, 0), (3079, 0), (3083, 0), (3089, 0), (3109, 0), (3119, 0), (3121, 0), (3137, 0), (3163, 0)]

/-- Square roots of `2` modulo the primes up to `2500` that are `1` or `7` mod `8`. -/
def Lb2 : List (ℕ × ℕ) := [(7, 3), (7, 4), (17, 6), (17, 11), (23, 5), (23, 18), (31, 8), (31, 23), (41, 17), (41, 24), (47, 7), (47, 40), (71, 12), (71, 59), (73, 32), (73, 41), (79, 9), (79, 70), (89, 25), (89, 64), (97, 14), (97, 83), (103, 38), (103, 65), (113, 51), (113, 62), (127, 16), (127, 111), (137, 31), (137, 106), (151, 46), (151, 105), (167, 13), (167, 154), (191, 57), (191, 134), (193, 52), (193, 141), (199, 20), (199, 179), (223, 15), (223, 208), (233, 85), (233, 148), (239, 99), (239, 140), (241, 22), (241, 219), (257, 60), (257, 197), (263, 110), (263, 153), (271, 96), (271, 175), (281, 132), (281, 149), (311, 66), (311, 245), (313, 120), (313, 193), (337, 26), (337, 311), (353, 167), (353, 186), (359, 19), (359, 340), (367, 79), (367, 288), (383, 137), (383, 246), (401, 53), (401, 348), (409, 97), (409, 312), (431, 188), (431, 243), (433, 206), (433, 227), (439, 21), (439, 418), (449, 30), (449, 419), (457, 80), (457, 377), (463, 203), (463, 260), (479, 187), (479, 292), (487, 91), (487, 396), (503, 157), (503, 346), (521, 249), (521, 272), (569, 201), (569, 368), (577, 34), (577, 543), (593, 142), (593, 451), (599, 166), (599, 433), (601, 222), (601, 379), (607, 194), (607, 413), (617, 296), (617, 321), (631, 94), (631, 537), (641, 67), (641, 574), (647, 36), (647, 611), (673, 283), (673, 390), (719, 324), (719, 395), (727, 27), (727, 700), (743, 102), (743, 641), (751, 113), (751, 638), (761, 73), (761, 688), (769, 133), (769, 636), (809, 195), (809, 614), (823, 284), (823, 539), (839, 29), (839, 810), (857, 163), (857, 694), (863, 251), (863, 612), (881, 42), (881, 839), (887, 202), (887, 685), (911, 176), (911, 735), (919, 125), (919, 794), (929, 240), (929, 689), (937, 81), (937, 856), (953, 461), (953, 492), (967, 44), (967, 923), (977, 212), (977, 765), (983, 450), (983, 533), (991, 420), (991, 571), (1009, 439), (1009, 570), (1031, 473), (1031, 558), (1033, 404), (1033, 629), (1039, 409), (1039, 630), (1049, 365), (1049, 684), (1063, 122), (1063, 941), (1087, 33), (1087, 1054), (1097, 407), (1097, 690), (1103, 322), (1103, 781), (1129, 406), (1129, 723), (1151, 48), (1151, 1103), (1153, 198), (1153, 955), (1193, 307), (1193, 886), (1201, 336), (1201, 865), (1217, 591), (1217, 626), (1223, 35), (1223, 1188), (1231, 331), (1231, 900), (1249, 50), (1249, 1199), (1279, 229), (1279, 1050), (1289, 95), (1289, 1194), (1297, 210), (1297, 1087), (1303, 551), (1303, 752), (1319, 535), (1319, 784), (1321, 136), (1321, 1185), (1327, 255), (1327, 1072), (1361, 662), (1361, 699), (1367, 37), (1367, 1330), (1399, 650), (1399, 749), (1409, 209), (1409, 1200), (1423, 401), (1423, 1022), (1433, 584), (1433, 849), (1439, 527), (1439, 912), (1447, 258), (1447, 1189), (1471, 302), (1471, 1169), (1481, 144), (1481, 1337), (1487, 159), (1487, 1328), (1489, 382), (1489, 1107), (1511, 352), (1511, 1159), (1543, 606), (1543, 937), (1553, 189), (1553, 1364), (1559, 501), (1559, 1058), (1567, 56), (1567, 1511), (1583, 232), (1583, 1351), (1601, 718), (1601, 883), (1607, 150), (1607, 1457), (1609, 275), (1609, 1334), (1657, 343), (1657, 1314), (1663, 568), (1663, 1095), (1697, 109), (1697, 1588), (1721, 640), (1721, 1081), (1753, 679), (1753, 1074), (1759, 824), (1759, 935), (1777, 289), (1777, 1488), (1783, 158), (1783, 1625), (1801, 813), (1801, 988), (1823, 855), (1823, 968), (1831, 596), (1831, 1235), (1847, 43), (1847, 1804), (1871, 716), (1871, 1155), (1873, 544), (1873, 1329), (1879, 294), (1879, 1585), (1889, 115), (1889, 1774), (1913, 617), (1913, 1296), (1951, 517), (1951, 1434), (1993, 487), (1993, 1506), (1999, 562), (1999, 1437), (2017, 986), (2017, 1031), (2039, 701), (2039, 1338), (2063, 631), (2063, 1432), (2081, 266), (2081, 1815), (2087, 552), (2087, 1535), (2089, 656), (2089, 1433), (2111, 898), (2111, 1213), (2113, 172), (2113, 1941), (2129, 903), (2129, 1226), (2137, 364), (2137, 1773), (2143, 819), (2143, 1324), (2153, 848), (2153, 1305), (2161, 123), (2161, 2038), (2207, 47), (2207, 2160), (2239, 503), (2239, 1736), (2273, 278), (2273, 1995), (2281, 521), (2281, 1760), (2287, 471), (2287, 1816), (2297, 434), (2297, 1863), (2311, 68), (2311, 2243), (2351, 480), (2351, 1871), (2377, 129), (2377, 2248), (2383, 778), (2383, 1605), (2393, 1172), (2393, 1221), (2399, 49), (2399, 2350), (2417, 867), (2417, 1550), (2423, 740), (2423, 1683), (2441, 837), (2441, 1604), (2447, 579), (2447, 1868), (2473, 921), (2473, 1552)]

def Lb : List (ℕ × ℕ) := Lb1 ++ Lb2

theorem covLs : ∀ m, 2 ≤ m → m < 64 → ∃ e ∈ Ls, e.2 = 0 ∧ e.1 ∣ m :=
  cover 64 Ls1 Ls (fun e he => List.mem_append_left _ he) (by decide +kernel) (by decide +kernel)

theorem covLb : ∀ m, 2 ≤ m → m < 3164 → ∃ e ∈ Lb, e.2 = 0 ∧ e.1 ∣ m :=
  cover 3164 Lb1 Lb (fun e he => List.mem_append_left _ he) (by decide +kernel) (by decide +kernel)

theorem s0 : C 0 64 = 11 := by
  have h0 : C 0 0 = 0 := C_self 0
  have h1 : C 0 1 = 0 := C_no 0 0 h0 (by norm_num)
  have h2 : C 0 2 = 0 := C_no 1 0 h1 (by norm_num)
  have h3 : C 0 3 = 1 := C_yes 2 0 h2 (by norm_num)
  have h4 : C 0 4 = 2 := C_yes 3 1 h3 (by norm_num)
  have h5 : C 0 5 = 2 := C_no 4 2 h4 (by norm_num)
  have h6 : C 0 6 = 3 := C_yes 5 2 h5 (by norm_num)
  have h7 : C 0 7 = 3 := C_no 6 3 h6 (by norm_num)
  have h8 : C 0 8 = 4 := C_yes 7 3 h7 (by norm_num)
  have h9 : C 0 9 = 4 := C_no 8 4 h8 (by norm_num)
  have h10 : C 0 10 = 4 := C_no 9 4 h9 (by norm_num)
  have h11 : C 0 11 = 4 := C_no 10 4 h10 (by norm_num)
  have h12 : C 0 12 = 4 := C_no 11 4 h11 (by norm_num)
  have h13 : C 0 13 = 4 := C_no 12 4 h12 (by norm_num)
  have h14 : C 0 14 = 5 := C_yes 13 4 h13 (by norm_num)
  have h15 : C 0 15 = 5 := C_no 14 5 h14 (by norm_num)
  have h16 : C 0 16 = 5 := C_no 15 5 h15 (by norm_num)
  have h17 : C 0 17 = 5 := C_no 16 5 h16 (by norm_num)
  have h18 : C 0 18 = 5 := C_no 17 5 h17 (by norm_num)
  have h19 : C 0 19 = 5 := C_no 18 5 h18 (by norm_num)
  have h20 : C 0 20 = 6 := C_yes 19 5 h19 (by norm_num)
  have h21 : C 0 21 = 6 := C_no 20 6 h20 (by norm_num)
  have h22 : C 0 22 = 6 := C_no 21 6 h21 (by norm_num)
  have h23 : C 0 23 = 6 := C_no 22 6 h22 (by norm_num)
  have h24 : C 0 24 = 6 := C_no 23 6 h23 (by norm_num)
  have h25 : C 0 25 = 6 := C_no 24 6 h24 (by norm_num)
  have h26 : C 0 26 = 6 := C_no 25 6 h25 (by norm_num)
  have h27 : C 0 27 = 6 := C_no 26 6 h26 (by norm_num)
  have h28 : C 0 28 = 6 := C_no 27 6 h27 (by norm_num)
  have h29 : C 0 29 = 6 := C_no 28 6 h28 (by norm_num)
  have h30 : C 0 30 = 7 := C_yes 29 6 h29 (by norm_num)
  have h31 : C 0 31 = 7 := C_no 30 7 h30 (by norm_num)
  have h32 : C 0 32 = 7 := C_no 31 7 h31 (by norm_num)
  have h33 : C 0 33 = 7 := C_no 32 7 h32 (by norm_num)
  have h34 : C 0 34 = 7 := C_no 33 7 h33 (by norm_num)
  have h35 : C 0 35 = 7 := C_no 34 7 h34 (by norm_num)
  have h36 : C 0 36 = 7 := C_no 35 7 h35 (by norm_num)
  have h37 : C 0 37 = 7 := C_no 36 7 h36 (by norm_num)
  have h38 : C 0 38 = 8 := C_yes 37 7 h37 (by norm_num)
  have h39 : C 0 39 = 8 := C_no 38 8 h38 (by norm_num)
  have h40 : C 0 40 = 8 := C_no 39 8 h39 (by norm_num)
  have h41 : C 0 41 = 8 := C_no 40 8 h40 (by norm_num)
  have h42 : C 0 42 = 8 := C_no 41 8 h41 (by norm_num)
  have h43 : C 0 43 = 8 := C_no 42 8 h42 (by norm_num)
  have h44 : C 0 44 = 9 := C_yes 43 8 h43 (by norm_num)
  have h45 : C 0 45 = 9 := C_no 44 9 h44 (by norm_num)
  have h46 : C 0 46 = 9 := C_no 45 9 h45 (by norm_num)
  have h47 : C 0 47 = 9 := C_no 46 9 h46 (by norm_num)
  have h48 : C 0 48 = 10 := C_yes 47 9 h47 (by norm_num)
  have h49 : C 0 49 = 10 := C_no 48 10 h48 (by norm_num)
  have h50 : C 0 50 = 10 := C_no 49 10 h49 (by norm_num)
  have h51 : C 0 51 = 10 := C_no 50 10 h50 (by norm_num)
  have h52 : C 0 52 = 10 := C_no 51 10 h51 (by norm_num)
  have h53 : C 0 53 = 10 := C_no 52 10 h52 (by norm_num)
  have h54 : C 0 54 = 10 := C_no 53 10 h53 (by norm_num)
  have h55 : C 0 55 = 10 := C_no 54 10 h54 (by norm_num)
  have h56 : C 0 56 = 10 := C_no 55 10 h55 (by norm_num)
  have h57 : C 0 57 = 10 := C_no 56 10 h56 (by norm_num)
  have h58 : C 0 58 = 10 := C_no 57 10 h57 (by norm_num)
  have h59 : C 0 59 = 10 := C_no 58 10 h58 (by norm_num)
  have h60 : C 0 60 = 10 := C_no 59 10 h59 (by norm_num)
  have h61 : C 0 61 = 10 := C_no 60 10 h60 (by norm_num)
  have h62 : C 0 62 = 11 := C_yes 61 10 h61 (by norm_num)
  have h63 : C 0 63 = 11 := C_no 62 11 h62 (by norm_num)
  have h64 : C 0 64 = 11 := C_no 63 11 h63 (by norm_num)
  exact h64

set_option maxHeartbeats 0 in
def k0 : PLift (tcnt (M2 [2]) 12 64 (surv 64 3296 (2 ^ 12) Ls) = 108) :=
  ⟨by decide +kernel⟩

theorem c0 : C 64 3360 = 108 :=
  (slice 64 3296 12 64 [2] Ls (by decide +kernel) covLs (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k0.down

theorem t0 : C 0 3360 = 119 := by
  rw [C_split 0 64 3360 (by norm_num) (by norm_num), s0, c0]

set_option maxHeartbeats 0 in
def k1 : PLift (tcnt (M2 [10, 7, 6, 5, 2, 0]) 20 3360 (surv 3360 1048576 (2 ^ 20) Lb) = 10904) :=
  ⟨by decide +kernel⟩

theorem c1 : C 3360 1051936 = 10904 :=
  (slice 3360 1048576 20 3164 [10, 7, 6, 5, 2, 0] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k1.down

theorem t1 : C 0 1051936 = 11023 := by
  rw [C_split 0 3360 1051936 (by norm_num) (by norm_num), t0, c1]

set_option maxHeartbeats 0 in
def k2 : PLift (tcnt (M2 [11, 8, 7, 6, 2, 0]) 20 1051936 (surv 1051936 1048576 (2 ^ 20) Lb) = 8739) :=
  ⟨by decide +kernel⟩

theorem c2 : C 1051936 2100512 = 8739 :=
  (slice 1051936 1048576 20 3164 [11, 8, 7, 6, 2, 0] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k2.down

theorem t2 : C 0 2100512 = 19762 := by
  rw [C_split 0 1051936 2100512 (by norm_num) (by norm_num), t1, c2]

set_option maxHeartbeats 0 in
def k3 : PLift (tcnt (M2 [11, 10, 9, 7, 5, 2, 0]) 20 2100512 (surv 2100512 1048576 (2 ^ 20) Lb) = 8139) :=
  ⟨by decide +kernel⟩

theorem c3 : C 2100512 3149088 = 8139 :=
  (slice 2100512 1048576 20 3164 [11, 10, 9, 7, 5, 2, 0] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k3.down

theorem t3 : C 0 3149088 = 27901 := by
  rw [C_split 0 2100512 3149088 (by norm_num) (by norm_num), t2, c3]

set_option maxHeartbeats 0 in
def k4 : PLift (tcnt (M2 [12, 9, 8, 7, 2, 1]) 20 3149088 (surv 3149088 1048576 (2 ^ 20) Lb) = 7750) :=
  ⟨by decide +kernel⟩

theorem c4 : C 3149088 4197664 = 7750 :=
  (slice 3149088 1048576 20 3164 [12, 9, 8, 7, 2, 1] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k4.down

theorem t4 : C 0 4197664 = 35651 := by
  rw [C_split 0 3149088 4197664 (by norm_num) (by norm_num), t3, c4]

set_option maxHeartbeats 0 in
def k5 : PLift (tcnt (M2 [12, 11, 6, 5, 2, 1]) 20 4197664 (surv 4197664 1048576 (2 ^ 20) Lb) = 7469) :=
  ⟨by decide +kernel⟩

theorem c5 : C 4197664 5246240 = 7469 :=
  (slice 4197664 1048576 20 3164 [12, 11, 6, 5, 2, 1] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k5.down

theorem t5 : C 0 5246240 = 43120 := by
  rw [C_split 0 4197664 5246240 (by norm_num) (by norm_num), t4, c5]

set_option maxHeartbeats 0 in
def k6 : PLift (tcnt (M2 [12, 11, 10, 8, 6, 2, 1]) 20 5246240 (surv 5246240 1048576 (2 ^ 20) Lb) = 7211) :=
  ⟨by decide +kernel⟩

theorem c6 : C 5246240 6294816 = 7211 :=
  (slice 5246240 1048576 20 3164 [12, 11, 10, 8, 6, 2, 1] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k6.down

theorem t6 : C 0 6294816 = 50331 := by
  rw [C_split 0 5246240 6294816 (by norm_num) (by norm_num), t5, c6]

set_option maxHeartbeats 0 in
def k7 : PLift (tcnt (M2 [13, 9, 5, 2, 1, 0]) 20 6294816 (surv 6294816 1048576 (2 ^ 20) Lb) = 7100) :=
  ⟨by decide +kernel⟩

theorem c7 : C 6294816 7343392 = 7100 :=
  (slice 6294816 1048576 20 3164 [13, 9, 5, 2, 1, 0] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k7.down

theorem t7 : C 0 7343392 = 57431 := by
  rw [C_split 0 6294816 7343392 (by norm_num) (by norm_num), t6, c7]

set_option maxHeartbeats 0 in
def k8 : PLift (tcnt (M2 [13, 10, 9, 8, 2, 1, 0]) 20 7343392 (surv 7343392 1048576 (2 ^ 20) Lb) = 6971) :=
  ⟨by decide +kernel⟩

theorem c8 : C 7343392 8391968 = 6971 :=
  (slice 7343392 1048576 20 3164 [13, 10, 9, 8, 2, 1, 0] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k8.down

theorem t8 : C 0 8391968 = 64402 := by
  rw [C_split 0 7343392 8391968 (by norm_num) (by norm_num), t7, c8]

set_option maxHeartbeats 0 in
def k9 : PLift (tcnt (M2 [13, 11, 9, 8, 7, 6, 5, 2, 1, 0]) 20 8391968 (surv 8391968 1048576 (2 ^ 20) Lb) = 6867) :=
  ⟨by decide +kernel⟩

theorem c9 : C 8391968 9440544 = 6867 :=
  (slice 8391968 1048576 20 3164 [13, 11, 9, 8, 7, 6, 5, 2, 1, 0] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k9.down

theorem t9 : C 0 9440544 = 71269 := by
  rw [C_split 0 8391968 9440544 (by norm_num) (by norm_num), t8, c9]

set_option maxHeartbeats 0 in
def k10 : PLift (tcnt (M2 [13, 11, 10, 9, 7, 0]) 20 9440544 (surv 9440544 559456 (2 ^ 20) Lb) = 3645) :=
  ⟨by decide +kernel⟩

theorem c10 : C 9440544 10000000 = 3645 :=
  (slice 9440544 559456 20 3164 [13, 11, 10, 9, 7, 0] Lb (by decide +kernel) covLb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans k10.down

theorem t10 : C 0 10000000 = 74914 := by
  rw [C_split 0 9440544 10000000 (by norm_num) (by norm_num), t9, c10]

theorem a7 : OMA.S_oeis_a140454.a 7 = 74914 := by
  unfold OMA.S_oeis_a140454.a
  rw [Finset.range_eq_Ico]
  exact t10

end OMA.P_oeis_a140454_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a140454_R1_H3_R1.H1 := OMA.P_oeis_a140454_R1_H3_R1_H1.a7
