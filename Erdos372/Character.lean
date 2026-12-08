module

public import Mathlib

/-!
# The character `χ₈`, its partial sums, summation by parts (Section 4.2 of the article)

Building blocks of the "mod 8" version of Mertens' theorem, entirely with finite sums:

* `chi n`: Mathlib's real character `χ₈` (`ZMod.χ₈`), seen as a function `ℕ → ℝ` (`0` on even
  numbers, `1` if `n ≡ ±1 (mod 8)`, `−1` if `n ≡ ±3 (mod 8)`), completely multiplicative;
* `abs_sum_Ioc_chi_le`: `|∑_{M < n ≤ k} χ₈(n)| ≤ 2`;
* `abel_ineq`: summation by parts, `|∑_{M < n ≤ N} c(n) a(n)| ≤ B · a(M + 1)` if the partial
  sums of `c` are bounded by `B` and `a ≥ 0` is decreasing;
* `Lchi N = ∑_{m ≤ N} χ₈(m)/m`: `Lchi_ge` (`≥ 1/3` for `N ≥ 1`, instead of `L(1, χ₈) ≠ 0`),
  `abs_Lchi_sub_le` (`|Lchi N − Lchi M| ≤ 2/(M + 1)`), `abs_Lchi_le` (`≤ 2`);
* `abs_sum_chi_log_le`: `|∑_{n ≤ N} χ₈(n) log n / n| ≤ 2`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the plan of Claude Fable 5.2 (round 2); checked by `lake build` and
`#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

@[expose] public section

namespace Erdos372Project

open Finset

/- ### The character -/

/-- The real character `χ₈` (Mathlib: `ZMod.χ₈`), seen as a function `ℕ → ℝ`. -/
noncomputable def chi (n : ℕ) : ℝ := ((ZMod.χ₈ (n : ZMod 8) : ℤ) : ℝ)

lemma chi_mul (m n : ℕ) : chi (m * n) = chi m * chi n := by
  simp only [chi, Nat.cast_mul, map_mul, Int.cast_mul]

lemma chi_pow (m j : ℕ) : chi (m ^ j) = chi m ^ j := by
  simp only [chi, Nat.cast_pow, map_pow, Int.cast_pow]

lemma chi_eq (n : ℕ) :
    chi n = if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  rw [chi, ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> simp

lemma chi_mod (n : ℕ) : chi (n % 8) = chi n := by
  simp only [chi, ZMod.natCast_mod]

lemma abs_chi_le_one (n : ℕ) : |chi n| ≤ 1 := by
  rw [chi_eq]
  split_ifs <;> norm_num

/- ### Partial sums -/

/-- Value of `∑_{n < k} χ₈(n)` as a function of `k mod 8`. -/
noncomputable def chiTable (r : ℕ) : ℝ :=
  if r = 2 ∨ r = 3 then 1 else if r = 6 ∨ r = 7 then -1 else 0

lemma abs_chiTable_le (r : ℕ) : |chiTable r| ≤ 1 := by
  unfold chiTable
  split_ifs <;> norm_num

lemma chiTable_succ (k : ℕ) : chiTable (k % 8) + chi k = chiTable ((k + 1) % 8) := by
  rw [← chi_mod k]
  have hr : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hk : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
  rw [hk]
  generalize k % 8 = r at hr ⊢
  interval_cases r <;> norm_num [chiTable, chi_eq]

lemma sum_Ioc_chi {M k : ℕ} (h : M ≤ k) :
    ∑ n ∈ Ioc M k, chi n = chiTable ((k + 1) % 8) - chiTable ((M + 1) % 8) := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top hk, ih]
    have := chiTable_succ (k + 1)
    linarith

/-- `|∑_{M < n ≤ k} χ₈(n)| ≤ 2`. -/
lemma abs_sum_Ioc_chi_le (M k : ℕ) : |∑ n ∈ Ioc M k, chi n| ≤ 2 := by
  rcases le_or_gt M k with h | h
  · rw [sum_Ioc_chi h]
    have h1 := abs_le.mp (abs_chiTable_le ((k + 1) % 8))
    have h2 := abs_le.mp (abs_chiTable_le ((M + 1) % 8))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [Finset.Ioc_eq_empty_of_le h.le, Finset.sum_empty, abs_zero]
    norm_num

/- ### Summation by parts -/

lemma sum_Ioc_telescope (a : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ n ∈ Ioc M N, (a n - a (n + 1)) = a (M + 1) - a (N + 1) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN, ih]
    ring

lemma abel_identity (c a : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ n ∈ Ioc M N, c n * a n =
      (∑ i ∈ Ioc M N, c i) * a (N + 1) +
        ∑ n ∈ Ioc M N, (∑ i ∈ Ioc M n, c i) * (a n - a (n + 1)) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    simp only [Finset.sum_Ioc_succ_top hN]
    rw [ih]
    ring

/-- **Summation by parts.** If `|∑_{M < n ≤ k} c(n)| ≤ B` for every `k` and `a ≥ 0` is
decreasing on `]M, ∞[`, then `|∑_{M < n ≤ N} c(n) a(n)| ≤ B · a(M + 1)`. -/
lemma abel_ineq (c a : ℕ → ℝ) (M N : ℕ) (B : ℝ)
    (hB : ∀ k, |∑ n ∈ Ioc M k, c n| ≤ B)
    (hmono : ∀ n, M < n → a (n + 1) ≤ a n) (hpos : ∀ n, M < n → 0 ≤ a n) :
    |∑ n ∈ Ioc M N, c n * a n| ≤ B * a (M + 1) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB M)
  have ha1 : 0 ≤ a (M + 1) := hpos (M + 1) (by omega)
  rcases le_or_gt M N with h | h
  · rw [abel_identity c a h]
    have haN : 0 ≤ a (N + 1) := hpos (N + 1) (by omega)
    have h1 : |(∑ i ∈ Ioc M N, c i) * a (N + 1)| ≤ B * a (N + 1) := by
      rw [abs_mul, abs_of_nonneg haN]
      exact mul_le_mul_of_nonneg_right (hB N) haN
    have h2 : |∑ n ∈ Ioc M N, (∑ i ∈ Ioc M n, c i) * (a n - a (n + 1))| ≤
        ∑ n ∈ Ioc M N, B * (a n - a (n + 1)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n hn => ?_)
      have hn' : M < n := (Finset.mem_Ioc.mp hn).1
      have hd : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (hmono n hn')
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (hB n) hd
    rw [← Finset.mul_sum, sum_Ioc_telescope a h] at h2
    calc _ ≤ |(∑ i ∈ Ioc M N, c i) * a (N + 1)| +
          |∑ n ∈ Ioc M N, (∑ i ∈ Ioc M n, c i) * (a n - a (n + 1))| := abs_add_le _ _
      _ ≤ B * a (N + 1) + B * (a (M + 1) - a (N + 1)) := add_le_add h1 h2
      _ = B * a (M + 1) := by ring
  · rw [Finset.Ioc_eq_empty_of_le h.le, Finset.sum_empty, abs_zero]
    exact mul_nonneg hB0 ha1

/- ### The sums `L(N) = ∑_{m ≤ N} χ₈(m)/m` -/

/-- `∑_{0 < m ≤ N} f(m) = ∑_{i < N} f(i + 1)`. -/
lemma sum_Ioc_zero_eq_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, f m = ∑ i ∈ range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih, Finset.sum_range_succ]

/-- `L(N) = ∑_{m ≤ N} χ₈(m)/m`, partial sums of `L(1, χ₈)`. -/
noncomputable def Lchi (N : ℕ) : ℝ := ∑ m ∈ Ioc 0 N, chi m / m

lemma abs_Lchi_sub_le {M N : ℕ} (h : M ≤ N) : |Lchi N - Lchi M| ≤ 2 / ((M : ℝ) + 1) := by
  have hsplit : Lchi N - Lchi M = ∑ m ∈ Ioc M N, chi m / m := by
    rw [Lchi, Lchi, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) h]
    ring
  have key := abel_ineq chi (fun m : ℕ => 1 / (m : ℝ)) M N 2 (abs_sum_Ioc_chi_le M)
    (fun n hn => by
      show 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact one_div_le_one_div_of_le hn0 (by push_cast; linarith))
    (fun n _ => by
      show (0 : ℝ) ≤ 1 / (n : ℝ)
      positivity)
  simp only [mul_one_div] at key
  rw [hsplit]
  refine le_trans key (le_of_eq ?_)
  norm_num

lemma Lchi_zero : Lchi 0 = 0 := by
  simp [Lchi]

lemma abs_Lchi_le (N : ℕ) : |Lchi N| ≤ 2 := by
  have h := abs_Lchi_sub_le (Nat.zero_le N)
  rw [Lchi_zero, sub_zero] at h
  simpa using h

/-- `L(N) ≥ 1/3` for `N ≥ 1`: replaces `L(1, χ₈) ≠ 0`. Values `1, 1, 2/3, 2/3, 7/15, 7/15,
64/105` for `N ≤ 7`, then `L(N) ≥ L(8) − 2/9 = 64/105 − 2/9`. -/
lemma Lchi_ge {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) / 3 ≤ Lchi N := by
  rcases lt_or_ge N 8 with h | h
  · interval_cases N <;>
      norm_num [Lchi, sum_Ioc_zero_eq_range, Finset.sum_range_succ, chi_eq]
  · have h8 : Lchi 8 = 64 / 105 := by
      norm_num [Lchi, sum_Ioc_zero_eq_range, Finset.sum_range_succ, chi_eq]
    have hd := abs_Lchi_sub_le h
    rw [h8] at hd
    have h1 := (abs_le.mp hd).1
    norm_num at h1
    linarith

/- ### The sum `∑_{n ≤ N} χ₈(n) log n / n` -/

/-- `|∑_{n ≤ N} χ₈(n) log n / n| ≤ 2`: the terms `n = 1, 2` vanish and `log x / x` is
decreasing for `x ≥ 3 > e`. -/
lemma abs_sum_chi_log_le (N : ℕ) : |∑ n ∈ Ioc 0 N, chi n * (Real.log n / n)| ≤ 2 := by
  rcases le_or_gt 2 N with h | h
  · have h02 : ∑ n ∈ Ioc 0 2, chi n * (Real.log n / n) = 0 := by
      norm_num [sum_Ioc_zero_eq_range, Finset.sum_range_succ, chi_eq]
    have hsplit : ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n) =
        ∑ n ∈ Ioc 2 N, chi n * (Real.log n / n) := by
      rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 2) h, h02, zero_add]
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have key := abel_ineq chi (fun n : ℕ => Real.log n / n) 2 N 2 (abs_sum_Ioc_chi_le 2)
      (fun n hn => by
        show Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log n / n
        have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
        apply Real.log_div_self_antitoneOn
        · show Real.exp 1 ≤ (n : ℝ)
          linarith
        · show Real.exp 1 ≤ ((n + 1 : ℕ) : ℝ)
          push_cast
          linarith
        · push_cast
          linarith)
      (fun n hn => by
        show 0 ≤ Real.log n / n
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        exact div_nonneg (Real.log_nonneg h1) (by linarith))
    rw [hsplit]
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    calc _ ≤ 2 * (Real.log ((2 + 1 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ)) := key
      _ ≤ 2 := by
        norm_num
        linarith
  · have hsub : ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hn1 : n = 1 := by
        rw [Finset.mem_Ioc] at hn
        omega
      subst hn1
      simp
    rw [hsub, abs_zero]
    norm_num

end Erdos372Project
