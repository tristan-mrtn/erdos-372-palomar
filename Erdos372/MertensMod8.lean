module

public import Mathlib
public import Erdos372.Mertens
public import Erdos372.Character

/-!
# Mertens for the primes `≡ ±1 (mod 8)` (upper bound; Sections 4.3 and 4.4 of the article)

Lemmas 4.6 to 4.9 of the article, with finite sums, using Mathlib's von Mangoldt
function `Λ` (`ArithmeticFunction.vonMangoldt`):

* `sum_chi_log_eq` (Lemma 4.6): `∑_{n ≤ N} χ₈(n) log n / n = ∑_{d ≤ N} χ₈(d) Λ(d)/d · Lchi ⌊N/d⌋`,
  by the Dirichlet convolution `(χ₈ Λ / n) ∗ (χ₈ / n) = χ₈ log / n` and Mathlib's exchange of
  sums `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum`;
* `abs_sum_fChi_le` (Lemma 4.7): `|∑_{d ≤ N} χ₈(d) Λ(d)/d| ≤ 3 (2 + 2 (log 4 + 4))`, since
  `|Lchi ⌊N/d⌋ − Lchi N| ≤ 2d/N`, `ψ(N) ≤ (log 4 + 4) N` (Mathlib) and `Lchi N ≥ 1/3`;
* `sum_vonMangoldt_div_le` (Lemma 4.8): `∑_{d ≤ N} Λ(d)/d ≤ log N + log 4 + 4` (Mertens for `Λ`, by
  `log = Λ ∗ 1`);
* `sum_one_add_chi_vonMangoldt_le` (Lemma 4.9):
  `∑_{d ≤ N} (1 + χ₈(d)) Λ(d)/d ≤ log N + 7 log 4 + 34`;
* `sum_primesLE_one_add_chi_le`: the same bound for `∑_{p ≤ N} (1 + χ₈(p)) log p / p`, where the
  weight `1 + χ₈(p)` is `2` if `p ≡ ±1 (mod 8)`, `0` if `p ≡ ±3 (mod 8)` and `1` for `p = 2`.

The constants are not optimized: only their independence of `N` matters. Numerical check done
beforehand: `scripts/check_mertens_mod8.py`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the critique of Claude Fable 5.2 (round 2); checked by `lake build`
and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

@[expose] public section

namespace Erdos372Project

open Finset
open scoped ArithmeticFunction.vonMangoldt

/- ### The arithmetic functions `χ₈ Λ / n` and `χ₈ / n` -/

/-- `d ↦ χ₈(d) Λ(d) / d`. -/
noncomputable def fChi : ArithmeticFunction ℝ := ⟨fun n => chi n * (Λ n / n), by simp⟩

/-- `m ↦ χ₈(m) / m`. -/
noncomputable def gChi : ArithmeticFunction ℝ := ⟨fun n => chi n / n, by simp⟩

lemma fChi_apply (n : ℕ) : fChi n = chi n * (Λ n / n) := rfl

lemma gChi_apply (n : ℕ) : gChi n = chi n / n := rfl

/-- Dirichlet convolution: `(χ₈ Λ / n) ∗ (χ₈ / n) = χ₈ log / n`, since `χ₈` is completely
multiplicative and `∑_{d ∣ n} Λ(d) = log n`. -/
lemma fChi_mul_gChi (n : ℕ) : (fChi * gChi) n = chi n * (Real.log n / n) := by
  rw [ArithmeticFunction.mul_apply]
  have hterm : ∀ x ∈ n.divisorsAntidiagonal, fChi x.1 * gChi x.2 = chi n / n * Λ x.1 := by
    intro x hx
    have hx1 : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    rw [fChi_apply, gChi_apply, ← hx1, chi_mul, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ x ∈ n.divisorsAntidiagonal, Λ x.1 = ∑ d ∈ n.divisors, Λ d :=
    Nat.sum_divisorsAntidiagonal (fun a _ => Λ a)
  rw [hsum, ArithmeticFunction.vonMangoldt_sum]
  ring

/-- **Lemma 4.6** (convolution identity):
`∑_{n ≤ N} χ₈(n) log n / n = ∑_{d ≤ N} χ₈(d) Λ(d)/d · Lchi ⌊N/d⌋`. -/
lemma sum_chi_log_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n) = ∑ d ∈ Ioc 0 N, fChi d * Lchi (N / d) :=
  calc ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n) = ∑ n ∈ Ioc 0 N, (fChi * gChi) n :=
        Finset.sum_congr rfl fun n _ => (fChi_mul_gChi n).symm
    _ = ∑ d ∈ Ioc 0 N, fChi d * ∑ m ∈ Ioc 0 (N / d), gChi m :=
        ArithmeticFunction.sum_Ioc_mul_eq_sum_sum fChi gChi N
    _ = ∑ d ∈ Ioc 0 N, fChi d * Lchi (N / d) := rfl

/- ### Elementary upper bounds -/

/-- `|χ₈(d) Λ(d)/d| ≤ Λ(d)/d`. -/
lemma abs_fChi_le (d : ℕ) : |fChi d| ≤ Λ d / d := by
  have h0 : 0 ≤ Λ d / d := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  rw [fChi_apply, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left h0 (abs_chi_le_one d)

/-- Chebyshev's bound for `ψ` (Mathlib): `∑_{d ≤ N} Λ(d) ≤ (log 4 + 4) N`. -/
lemma sum_vonMangoldt_le (N : ℕ) : ∑ d ∈ Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have e : Chebyshev.psi N = ∑ d ∈ Ioc 0 N, Λ d := by
    rw [Chebyshev.psi, Nat.floor_natCast]
  rw [e] at h
  exact h

/-- `|Lchi ⌊N/d⌋ − Lchi N| ≤ 2d/N`. -/
lemma abs_Lchi_div_sub_le {N d : ℕ} (hd : 0 < d) (hN : 0 < N) :
    |Lchi (N / d) - Lchi N| ≤ 2 * d / N := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : |Lchi N - Lchi (N / d)| ≤ 2 / (((N / d : ℕ) : ℝ) + 1) :=
    abs_Lchi_sub_le (Nat.div_le_self N d)
  have h2 : (N : ℝ) ≤ (((N / d : ℕ) : ℝ) + 1) * d := by
    have h := sub_one_le_nat_div N d hd
    have h' : (N : ℝ) / d ≤ ((N / d : ℕ) : ℝ) + 1 := by linarith
    exact (div_le_iff₀ hd').mp h'
  have h3 : 2 / (((N / d : ℕ) : ℝ) + 1) ≤ 2 * d / N :=
    (div_le_div_iff₀ (by positivity) hN').mpr (by nlinarith [h2])
  calc |Lchi (N / d) - Lchi N| = |Lchi N - Lchi (N / d)| := abs_sub_comm _ _
    _ ≤ 2 * d / N := h1.trans h3

/- ### Lemma 4.7: `∑ χ₈(d) Λ(d)/d` is bounded -/

/-- **Lemma 4.7**: `|∑_{d ≤ N} χ₈(d) Λ(d)/d| ≤ 3 (2 + 2 (log 4 + 4))`.

We write `∑_{n ≤ N} χ₈(n) log n / n = Lchi N · S + E` (Lemma 4.6), with
`S = ∑_{d ≤ N} χ₈(d) Λ(d)/d` and `|E| ≤ ∑_{d ≤ N} Λ(d)/d · 2d/N = 2 ψ(N)/N ≤ 2 (log 4 + 4)`;
the left-hand side is bounded by `2` and `Lchi N ≥ 1/3`. -/
theorem abs_sum_fChi_le (N : ℕ) :
    |∑ d ∈ Ioc 0 N, fChi d| ≤ 3 * (2 + 2 * (Real.log 4 + 4)) := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    linarith
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Error made by replacing `Lchi ⌊N/d⌋` with `Lchi N`.
  have hE : |∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N)| ≤ 2 * (Real.log 4 + 4) := by
    calc |∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N)|
        ≤ ∑ d ∈ Ioc 0 N, |fChi d * (Lchi (N / d) - Lchi N)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Ioc 0 N, Λ d / d * (2 * d / N) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul]
          exact mul_le_mul (abs_fChi_le d) (abs_Lchi_div_sub_le (Finset.mem_Ioc.mp hd).1 hN)
            (abs_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
      _ = 2 / N * ∑ d ∈ Ioc 0 N, Λ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hd).1.ne'
          calc Λ d / d * (2 * d / N) = 2 / N * Λ d * ((d : ℝ) / d) := by ring
            _ = 2 / N * Λ d := by rw [div_self hd0, mul_one]
      _ ≤ 2 / N * ((Real.log 4 + 4) * N) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_le N) (by positivity)
      _ = 2 * (Real.log 4 + 4) * ((N : ℝ) / N) := by ring
      _ = 2 * (Real.log 4 + 4) := by rw [div_self hN'.ne', mul_one]
  -- `∑_{n ≤ N} χ₈(n) log n / n = Lchi N · S + E`, of absolute value at most `2`.
  have hT : ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n)
      = Lchi N * (∑ d ∈ Ioc 0 N, fChi d)
        + ∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N) := by
    rw [sum_chi_log_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hTabs := abs_sum_chi_log_le N
  rw [hT] at hTabs
  -- `|Lchi N · S| ≤ |Lchi N · S + E| + |E|`.
  have hLS : |Lchi N * (∑ d ∈ Ioc 0 N, fChi d)| ≤ 2 + 2 * (Real.log 4 + 4) := by
    have h := abs_add_le (Lchi N * (∑ d ∈ Ioc 0 N, fChi d)
      + ∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N))
      (-∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N))
    rw [add_neg_cancel_right, abs_neg] at h
    linarith
  -- Divide by `Lchi N ≥ 1/3`.
  have hL := Lchi_ge (by omega : 1 ≤ N)
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Lchi N)] at hLS
  have hS := abs_nonneg (∑ d ∈ Ioc 0 N, fChi d)
  nlinarith [mul_le_mul_of_nonneg_right hL hS]

/- ### Mertens for `Λ` and Lemma 4.9 -/

/-- **Mertens for `Λ`** (Lemma 4.8): `∑_{d ≤ N} Λ(d)/d ≤ log N + log 4 + 4` for `N ≥ 1`.

`∑_{d ≤ N} Λ(d) ⌊N/d⌋ = ∑_{n ≤ N} log n ≤ N log N` (since `log = Λ ∗ 1`), `⌊N/d⌋ ≥ N/d − 1` and
`ψ(N) ≤ (log 4 + 4) N`. -/
theorem sum_vonMangoldt_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, Λ d / d ≤ Real.log N + (Real.log 4 + 4) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  -- `∑_{d ≤ N} Λ(d) ⌊N/d⌋ = ∑_{n ≤ N} log n`.
  have h1 : ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) = ∑ n ∈ Ioc 0 N, Real.log n := by
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ N]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.vonMangoldt_sum]
  -- `∑_{n ≤ N} log n ≤ N log N`.
  have h2 : ∑ n ∈ Ioc 0 N, Real.log n ≤ N * Real.log N := by
    calc ∑ n ∈ Ioc 0 N, Real.log n ≤ ∑ _n ∈ Ioc 0 N, Real.log N := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h := Finset.mem_Ioc.mp hn
          exact Real.log_le_log (Nat.cast_pos.mpr h.1) (Nat.cast_le.mpr h.2)
      _ = N * Real.log N := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  -- `⌊N/d⌋ ≥ N/d − 1`.
  have h3 : ∑ d ∈ Ioc 0 N, Λ d * ((N : ℝ) / d - 1) ≤ ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) :=
    Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
      (sub_one_le_nat_div N d (Finset.mem_Ioc.mp hd).1) ArithmeticFunction.vonMangoldt_nonneg
  have h4 : ∑ d ∈ Ioc 0 N, Λ d * ((N : ℝ) / d - 1)
      = (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d) - ∑ d ∈ Ioc 0 N, Λ d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have h5 := sum_vonMangoldt_le N
  have key : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d) ≤ N * (Real.log N + (Real.log 4 + 4)) := by
    nlinarith [h1, h2, h3, h4, h5]
  exact le_of_mul_le_mul_left key hN'

/-- **Lemma 4.9**: `∑_{d ≤ N} (1 + χ₈(d)) Λ(d)/d ≤ log N + 7 log 4 + 34` for `N ≥ 1`. -/
theorem sum_one_add_chi_vonMangoldt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, (1 + chi d) * Λ d / d ≤ Real.log N + (7 * Real.log 4 + 34) := by
  have h1 := sum_vonMangoldt_div_le hN
  have h2 := abs_sum_fChi_le N
  have h3 : ∑ d ∈ Ioc 0 N, (1 + chi d) * Λ d / d
      = (∑ d ∈ Ioc 0 N, Λ d / d) + ∑ d ∈ Ioc 0 N, fChi d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [fChi_apply]
    ring
  have h4 := le_abs_self (∑ d ∈ Ioc 0 N, fChi d)
  rw [h3]
  linarith

/-- **Mertens for the primes `≡ ±1 (mod 8)`, upper bound**:
`∑_{p ≤ N} (1 + χ₈(p)) log p / p ≤ log N + 7 log 4 + 34` for `N ≥ 1`. The weight `1 + χ₈(p)` is
`2` if `p ≡ ±1 (mod 8)`, `0` if `p ≡ ±3 (mod 8)` and `1` for `p = 2`. -/
theorem sum_primesLE_one_add_chi_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, (1 + chi p) * Real.log p / p ≤ Real.log N + (7 * Real.log 4 + 34) := by
  have hsub : Nat.primesLE N ⊆ Ioc 0 N := fun p hp => by
    have h := Nat.mem_primesLE.mp hp
    exact Finset.mem_Ioc.mpr ⟨h.2.pos, h.1⟩
  have hnonneg : ∀ d ∈ Ioc 0 N, d ∉ Nat.primesLE N → 0 ≤ (1 + chi d) * Λ d / d := by
    intro d _ _
    have h1 : 0 ≤ 1 + chi d := by linarith [(abs_le.mp (abs_chi_le_one d)).1]
    exact div_nonneg (mul_nonneg h1 ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg d)
  calc ∑ p ∈ Nat.primesLE N, (1 + chi p) * Real.log p / p
      = ∑ p ∈ Nat.primesLE N, (1 + chi p) * Λ p / p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]
    _ ≤ ∑ d ∈ Ioc 0 N, (1 + chi d) * Λ d / d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ ≤ Real.log N + (7 * Real.log 4 + 34) := sum_one_add_chi_vonMangoldt_le hN

end Erdos372Project
