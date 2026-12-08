module

public import Mathlib
public import Erdos372.Reduction
public import Erdos372.MertensMod8
public import Erdos372.Roots

/-!
# Chebyshev step on `∏ (x² − 2)` (Section 7 of the article)

Notation: `f(x) = x² − 2`, `I = [3, X]`, `A_X = {x ∈ I : P(f(x)) > X + 1}` (`setA X`, the set of
`DensityHypothesis`), `N_X(d) = #{x ∈ I : d ∣ f(x)}` (`rootsUpTo X d`, `Roots.lean`).

* `smoothWeight X d = Λ(d)` if `d ≤ X + 1` or `d` is not prime, `0` otherwise; the smooth part
  `sm X x = ∑_{d ∣ f(x)} smoothWeight X d` is the logarithm of the part of `f(x)` made of the
  primes `≤ X + 1`: `sm_le_log` (`sm ≤ log f(x)`), `sm_eq_log` (equality if `x ∉ A_X`),
  `log_le_sm` (`log q ≤ sm` for every prime `q ≤ X + 1` that divides `f(x)`);
* `sum_sm_eq`: `∑_{x ∈ I} sm X x = ∑_{d ≤ X²} smoothWeight X d · N_X(d)` (exchange of sums);
* `sum_sm_le`: `∑_{x ∈ I} sm X x ≤ X log X + C X`. For `d ≤ X + 1`, the local bound of `Roots.lean`
  and Lemma 4.9; for `d > X + 1`, `d` is not prime, `N_X(d) ≤ 2` and
  `∑_{d ≤ X², d not prime} Λ(d) = ψ(X²) − θ(X²) ≤ C X` (Mathlib);
* `sum_log_ge`: `∑_{x ∈ I} log f(x) ≥ 2 X log X − 3 X` (`f(x) ≥ x²/2`, Stirling's lower bound);
* `star_inequality` (★): `X log X − C X + ∑_{x ∈ A_X} sm X x ≤ 2 log X · |A_X|`.

Numerical check done beforehand: `scripts/check_chebyshev_step.py`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the critique and the Lean plan of Claude Fable 5.2 (round 2); checked
by `lake build` and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

@[expose] public section

namespace Erdos372Project

open Finset
open scoped ArithmeticFunction.vonMangoldt

/- ### The smooth part -/

/-- Weight of `d` in the smooth part: `Λ(d)` if `d ≤ X + 1` or `d` is not prime. -/
noncomputable def smoothWeight (X d : ℕ) : ℝ := if d ≤ X + 1 ∨ ¬ d.Prime then Λ d else 0

/-- Smooth part of `x² − 2`, as a logarithm: `∑_{d ∣ x² − 2} smoothWeight X d`. -/
noncomputable def sm (X x : ℕ) : ℝ := ∑ d ∈ (x ^ 2 - 2).divisors, smoothWeight X d

/-- `A_X = {x ∈ [3, X] : P(x² − 2) > X + 1}`, the set of `DensityHypothesis`. -/
def setA (X : ℕ) : Finset ℕ := (Icc 3 X).filter (fun x => X + 1 < Nat.maxPrimeFac (x ^ 2 - 2))

lemma smoothWeight_nonneg (X d : ℕ) : 0 ≤ smoothWeight X d := by
  unfold smoothWeight
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_refl 0

lemma smoothWeight_le (X d : ℕ) : smoothWeight X d ≤ Λ d := by
  unfold smoothWeight
  split_ifs
  · exact le_refl _
  · exact ArithmeticFunction.vonMangoldt_nonneg

lemma sm_nonneg (X x : ℕ) : 0 ≤ sm X x := sum_nonneg fun d _ => smoothWeight_nonneg X d

/-- `sm X x ≤ log (x² − 2)`, since `∑_{d ∣ n} Λ(d) = log n`. -/
lemma sm_le_log (X x : ℕ) : sm X x ≤ Real.log ((x ^ 2 - 2 : ℕ) : ℝ) := by
  rw [sm, ← ArithmeticFunction.vonMangoldt_sum]
  exact sum_le_sum fun d _ => smoothWeight_le X d

/-- If `P(x² − 2) ≤ X + 1`, the smooth part is the whole of `log (x² − 2)`. -/
lemma sm_eq_log {X x : ℕ} (hx : 2 ≤ x) (h : ¬ X + 1 < Nat.maxPrimeFac (x ^ 2 - 2)) :
    sm X x = Real.log ((x ^ 2 - 2 : ℕ) : ℝ) := by
  have h4 : 4 ≤ x ^ 2 := by nlinarith
  have hne : x ^ 2 - 2 ≠ 0 := by omega
  rw [sm, ← ArithmeticFunction.vonMangoldt_sum]
  refine sum_congr rfl fun d hd => ?_
  have hcond : d ≤ X + 1 ∨ ¬ d.Prime := by
    by_cases hp : d.Prime
    · left
      have hdvd : d ∣ x ^ 2 - 2 := (Nat.mem_divisors.mp hd).1
      have := Nat.le_maxPrimeFac hne hp hdvd
      omega
    · right
      exact hp
  rw [smoothWeight, ite_eq_left hcond]

/-- `log q ≤ sm X x` for every prime `q ≤ X + 1` that divides `x² − 2`. -/
lemma log_le_sm {X x q : ℕ} (hx : 2 ≤ x) (hq : q.Prime) (hqX : q ≤ X + 1)
    (hd : q ∣ x ^ 2 - 2) : Real.log q ≤ sm X x := by
  have h4 : 4 ≤ x ^ 2 := by nlinarith
  have hne : x ^ 2 - 2 ≠ 0 := by omega
  have hmem : q ∈ (x ^ 2 - 2).divisors := Nat.mem_divisors.mpr ⟨hd, hne⟩
  have hw : smoothWeight X q = Real.log q := by
    rw [smoothWeight, ite_eq_left (Or.inl hqX : q ≤ X + 1 ∨ ¬ q.Prime),
      ArithmeticFunction.vonMangoldt_apply_prime hq]
  rw [← hw, sm]
  exact single_le_sum (fun d _ => smoothWeight_nonneg X d) hmem

/- ### Exchange of sums -/

/-- `∑_{x ∈ [3, X]} sm X x = ∑_{d ≤ X²} smoothWeight X d · N_X(d)`. -/
lemma sum_sm_eq (X : ℕ) :
    ∑ x ∈ Icc 3 X, sm X x = ∑ d ∈ Ioc 0 (X ^ 2), smoothWeight X d * (rootsUpTo X d).card := by
  -- for `x ∈ [3, X]`, the divisors of `x² − 2` are the `d ∈ ]0, X²]` that divide it
  have hdiv : ∀ x ∈ Icc 3 X,
      (x ^ 2 - 2).divisors = (Ioc 0 (X ^ 2)).filter (fun d => d ∣ x ^ 2 - 2) := by
    intro x hx
    have hx' := mem_Icc.mp hx
    have h9 : 9 ≤ x ^ 2 := by nlinarith
    have hpos : 0 < x ^ 2 - 2 := by omega
    have hle : x ^ 2 - 2 ≤ X ^ 2 := by
      have := Nat.pow_le_pow_left hx'.2 2
      omega
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, le_trans (Nat.le_of_dvd hpos hd) hle⟩, hd⟩
    · rintro ⟨-, hd⟩
      exact ⟨hd, hpos.ne'⟩
  calc ∑ x ∈ Icc 3 X, sm X x
      = ∑ x ∈ Icc 3 X, ∑ d ∈ Ioc 0 (X ^ 2), if d ∣ x ^ 2 - 2 then smoothWeight X d else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [sm, hdiv x hx, sum_filter]
    _ = ∑ d ∈ Ioc 0 (X ^ 2), ∑ x ∈ Icc 3 X, if d ∣ x ^ 2 - 2 then smoothWeight X d else 0 :=
        sum_comm
    _ = ∑ d ∈ Ioc 0 (X ^ 2), smoothWeight X d * (rootsUpTo X d).card := by
        refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, rootsUpTo]

/- ### Upper bound for `∑ sm` (Proposition 7.3) -/

/-- **Proposition 7.3**: `∑_{x ∈ [3, X]} sm X x ≤ X log X + C X`. -/
theorem sum_sm_le : ∃ C : ℝ, ∀ X : ℕ, 3 ≤ X →
    ∑ x ∈ Icc 3 X, sm X x ≤ X * Real.log X + C * X := by
  obtain ⟨C₁, hC₁⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨1 + (7 * Real.log 4 + 34) + 4 * (Real.log 4 + 4) + 2 * max C₁ 0, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX1 : X + 1 ≤ X ^ 2 := by nlinarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [sum_sm_eq, ← sum_Ioc_consecutive _ (Nat.zero_le (X + 1)) hX1]
  -- (1) the `d ≤ X + 1`: local bound and Lemma 4.9
  have h1 : ∑ d ∈ Ioc 0 (X + 1), smoothWeight X d * (rootsUpTo X d).card
      ≤ X * (Real.log ((X + 1 : ℕ) : ℝ) + (7 * Real.log 4 + 34))
        + 2 * ((Real.log 4 + 4) * ((X + 1 : ℕ) : ℝ)) := by
    have hloc : ∑ d ∈ Ioc 0 (X + 1), smoothWeight X d * (rootsUpTo X d).card
        ≤ ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d * ((X : ℝ) / d + 1) := by
      refine sum_le_sum fun d hd => ?_
      rw [smoothWeight, ite_eq_left (Or.inl (mem_Ioc.mp hd).2 : d ≤ X + 1 ∨ ¬ d.Prime)]
      exact vonMangoldt_mul_card_rootsUpTo_le X d
    have hsplit : ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d * ((X : ℝ) / d + 1)
        = X * ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d / d
          + ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      ring
    have hU := sum_one_add_chi_vonMangoldt_le (N := X + 1) (by omega)
    have hU' := mul_le_mul_of_nonneg_left hU hX0.le
    have hψ : ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d
        ≤ 2 * ((Real.log 4 + 4) * ((X + 1 : ℕ) : ℝ)) := by
      calc ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d ≤ ∑ d ∈ Ioc 0 (X + 1), 2 * Λ d := by
            refine sum_le_sum fun d _ => ?_
            have hc := (abs_le.mp (abs_chi_le_one d)).2
            have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
            nlinarith
        _ = 2 * ∑ d ∈ Ioc 0 (X + 1), Λ d := by rw [mul_sum]
        _ ≤ 2 * ((Real.log 4 + 4) * ((X + 1 : ℕ) : ℝ)) := by
            have := sum_vonMangoldt_le (X + 1)
            linarith
    linarith
  -- (2) the `d > X + 1`: `d` not prime, `N_X(d) ≤ 2`, and `ψ(X²) − θ(X²) ≤ C₁ X`
  have h2 : ∑ d ∈ Ioc (X + 1) (X ^ 2), smoothWeight X d * (rootsUpTo X d).card
      ≤ 2 * (max C₁ 0 * X) := by
    have hterm : ∀ d ∈ Ioc (X + 1) (X ^ 2), smoothWeight X d * (rootsUpTo X d).card
        ≤ 2 * (if ¬ d.Prime then Λ d else 0) := by
      intro d hd
      have hdX : X + 1 < d := (mem_Ioc.mp hd).1
      by_cases hp : d.Prime
      · have hc : ¬ (d ≤ X + 1 ∨ ¬ d.Prime) := by
          rintro (h' | h')
          · omega
          · exact h' hp
        have h0 : smoothWeight X d = 0 := by rw [smoothWeight, ite_eq_right hc]
        rw [h0, ite_eq_right (not_not.mpr hp)]
        simp
      · rw [smoothWeight, ite_eq_left (Or.inr hp : d ≤ X + 1 ∨ ¬ d.Prime), ite_eq_left hp]
        by_cases hpp : IsPrimePow d
        · have hN : ((rootsUpTo X d).card : ℝ) ≤ 2 := by
            exact_mod_cast card_rootsUpTo_le_two hpp (by omega)
          have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          calc Λ d * ((rootsUpTo X d).card : ℝ) ≤ Λ d * 2 := mul_le_mul_of_nonneg_left hN hΛ
            _ = 2 * Λ d := mul_comm _ _
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
          simp
    have hsub : ∑ d ∈ Ioc (X + 1) (X ^ 2), 2 * (if ¬ d.Prime then Λ d else 0)
        ≤ ∑ d ∈ Ioc 0 (X ^ 2), 2 * (if ¬ d.Prime then Λ d else 0) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro d hd
        rw [mem_Ioc] at hd ⊢
        omega
      · intro d _ _
        have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
        split_ifs <;> linarith
    have hpt : ∑ d ∈ Ioc 0 (X ^ 2), (if ¬ d.Prime then Λ d else 0)
        = Chebyshev.psi ((X ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((X ^ 2 : ℕ) : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    have hC : Chebyshev.psi ((X ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((X ^ 2 : ℕ) : ℝ)
        ≤ max C₁ 0 * X := by
      have h := hC₁ ((X ^ 2 : ℕ) : ℝ)
      have hsq : Real.sqrt ((X ^ 2 : ℕ) : ℝ) = X := by
        rw [Nat.cast_pow, Real.sqrt_sq hX0.le]
      rw [hsq] at h
      have : C₁ * X ≤ max C₁ 0 * X := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hX0.le
      linarith
    calc ∑ d ∈ Ioc (X + 1) (X ^ 2), smoothWeight X d * (rootsUpTo X d).card
        ≤ ∑ d ∈ Ioc (X + 1) (X ^ 2), 2 * (if ¬ d.Prime then Λ d else 0) := sum_le_sum hterm
      _ ≤ ∑ d ∈ Ioc 0 (X ^ 2), 2 * (if ¬ d.Prime then Λ d else 0) := hsub
      _ = 2 * (Chebyshev.psi ((X ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((X ^ 2 : ℕ) : ℝ)) := by
          rw [← mul_sum, hpt]
      _ ≤ 2 * (max C₁ 0 * X) := by linarith
  -- (3) `log (X + 1) ≤ log X + 1` and `X + 1 ≤ 2X`
  have hX2 : ((X + 1 : ℕ) : ℝ) ≤ 2 * X := by
    push_cast
    have : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    linarith
  have hlog : Real.log ((X + 1 : ℕ) : ℝ) ≤ Real.log X + 1 := by
    have h := Real.log_le_log (by positivity) hX2
    rw [Real.log_mul (by norm_num) hX0.ne'] at h
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hlog' := mul_le_mul_of_nonneg_left hlog hX0.le
  have hX2' := mul_le_mul_of_nonneg_left hX2 (by linarith : (0 : ℝ) ≤ Real.log 4 + 4)
  linarith

/- ### Lower bound for `∑ log (x² − 2)` -/

/-- `∑_{x ≤ n} log x = log n!`. -/
lemma sum_log_eq_log_factorial (n : ℕ) :
    ∑ x ∈ Ioc 0 n, Real.log x = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

/-- `∑_{x ∈ [3, X]} log (x² − 2) ≥ 2 X log X − 3 X`. -/
lemma sum_log_ge {X : ℕ} (hX : 3 ≤ X) :
    2 * X * Real.log X - 3 * X ≤ ∑ x ∈ Icc 3 X, Real.log ((x ^ 2 - 2 : ℕ) : ℝ) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  -- term by term: `log (x² − 2) ≥ 2 log x − log 2`, since `x² − 2 ≥ x²/2`
  have hterm : ∀ x ∈ Icc 3 X,
      2 * Real.log x - Real.log 2 ≤ Real.log ((x ^ 2 - 2 : ℕ) : ℝ) := by
    intro x hx
    have hx3 : 3 ≤ x := (mem_Icc.mp hx).1
    have hx2 : 2 ≤ x ^ 2 := by nlinarith
    have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx3
    have hcast : ((x ^ 2 - 2 : ℕ) : ℝ) = (x : ℝ) ^ 2 - 2 :=
      (Nat.cast_sub hx2).trans (by norm_num)
    rw [hcast]
    have h1 : (x : ℝ) ^ 2 / 2 ≤ (x : ℝ) ^ 2 - 2 := by nlinarith
    have h2 : 0 < (x : ℝ) ^ 2 / 2 := by positivity
    have h3 : Real.log ((x : ℝ) ^ 2 / 2) = 2 * Real.log x - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
      norm_num
    rw [← h3]
    exact Real.log_le_log h2 h1
  -- `∑_{x ∈ [3, X]} log x = log X! − log 2`
  have hIcc : Icc 3 X = Ioc 2 X := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  have hsplit : ∑ x ∈ Ioc 0 X, Real.log x = Real.log 2 + ∑ x ∈ Icc 3 X, Real.log x := by
    rw [hIcc, ← sum_Ioc_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ X)]
    congr 1
    norm_num [sum_Ioc_zero_eq_range, Finset.sum_range_succ]
  have hcalc : ∑ x ∈ Icc 3 X, (2 * Real.log x - Real.log 2)
      = 2 * ∑ x ∈ Icc 3 X, Real.log x - X * Real.log 2 + 2 * Real.log 2 := by
    have hcard : ((Icc 3 X).card : ℝ) = (X : ℝ) - 2 := by
      have h3X : 3 ≤ X + 1 := by omega
      rw [Nat.card_Icc, Nat.cast_sub h3X]
      push_cast
      ring
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard]
    ring
  have hsum := sum_le_sum hterm
  have hfact := sum_log_eq_log_factorial X
  have hst := Stirling.le_log_factorial_stirling (n := X) (by omega)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hXlog2 : (X : ℝ) * Real.log 2 ≤ X * 1 := mul_le_mul_of_nonneg_left hlog2 hX0.le
  linarith

/- ### The inequality (★) (Proposition 7.5) -/

/-- **(★)**: `X log X − C X + ∑_{x ∈ A_X} sm X x ≤ 2 log X · |A_X|` for `X ≥ 3`. -/
theorem star_inequality : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 3 ≤ X →
    X * Real.log X - C * X + ∑ x ∈ setA X, sm X x ≤ 2 * Real.log X * (setA X).card := by
  obtain ⟨C, hC⟩ := sum_sm_le
  refine ⟨max C 0 + 3, by have := le_max_right C 0; linarith, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  -- `log (x² − 2) ≤ 2 log X` for `x ∈ [3, X]`
  have hlogf : ∀ x ∈ Icc 3 X, Real.log ((x ^ 2 - 2 : ℕ) : ℝ) ≤ 2 * Real.log X := by
    intro x hx
    have hx' := mem_Icc.mp hx
    have h9 : 9 ≤ x ^ 2 := by nlinarith
    have hpos : 0 < x ^ 2 - 2 := by omega
    have hle : x ^ 2 - 2 ≤ X ^ 2 := by
      have := Nat.pow_le_pow_left hx'.2 2
      omega
    have hposR : (0 : ℝ) < ((x ^ 2 - 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hleR : ((x ^ 2 - 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast hle
    calc Real.log ((x ^ 2 - 2 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log hposR hleR
      _ = 2 * Real.log X := (Real.log_pow (X : ℝ) 2).trans (by norm_num)
  -- `∑_I log f = ∑_I sm + ∑_A (log f − sm)`: outside `A`, `sm = log f`
  have hsplit : ∑ x ∈ Icc 3 X, Real.log ((x ^ 2 - 2 : ℕ) : ℝ)
      = ∑ x ∈ Icc 3 X, sm X x + ∑ x ∈ setA X, (Real.log ((x ^ 2 - 2 : ℕ) : ℝ) - sm X x) := by
    rw [setA, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have h2x : 2 ≤ x := le_trans (by norm_num) (mem_Icc.mp hx).1
    split_ifs with h
    · ring
    · rw [sm_eq_log h2x h]
      ring
  have hA : ∑ x ∈ setA X, (Real.log ((x ^ 2 - 2 : ℕ) : ℝ) - sm X x)
      ≤ 2 * Real.log X * (setA X).card - ∑ x ∈ setA X, sm X x := by
    calc ∑ x ∈ setA X, (Real.log ((x ^ 2 - 2 : ℕ) : ℝ) - sm X x)
        ≤ ∑ x ∈ setA X, (2 * Real.log X - sm X x) := by
          refine sum_le_sum fun x hx => ?_
          have hxI : x ∈ Icc 3 X := (mem_filter.mp hx).1
          linarith [hlogf x hxI]
      _ = 2 * Real.log X * (setA X).card - ∑ x ∈ setA X, sm X x := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
          ring
  have hlow := sum_log_ge hX
  have hup := hC X hX
  have hCX : C * X ≤ max C 0 * X := mul_le_mul_of_nonneg_right (le_max_left C 0) hX0
  linarith

end Erdos372Project
