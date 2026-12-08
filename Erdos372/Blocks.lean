module

public import Mathlib
public import Erdos372.MertensMod8
public import Erdos372.ChebyshevStep

/-!
# Blocks of primes `q ≡ ±1 (mod 8)` (Section 8 of the article)

We build, for every `K`, a finite set `S` of primes `q ≡ ±1 (mod 8)`, all `> K`, with
`∑_{q ∈ S} 1/q ≥ 1` (this is what the sieve of `Density.lean` needs).

* `sum_vonMangoldt_div_ge`: `∑_{d ≤ N} Λ(d)/d ≥ log N − 1` (Mertens for `Λ`, lower bound:
  `log N! = ∑_{d ≤ N} Λ(d) ⌊N/d⌋ ≤ N ∑ Λ(d)/d` and Stirling);
* `sum_block_ge`: `∑_{N < d ≤ N²} (1 + χ₈(d)) Λ(d)/d ≥ log N − (13 log 4 + 65)` (with the
  previous lower bound, Lemma 4.7 at `N²` and Lemma 4.9 at `N`);
* `sum_block_le`: the same sum is at most `4 log N ∑_{q ∈ blockPrimes N} 1/q + 2B` if
  `ψ(N²) − θ(N²) ≤ B N`: a prime `q ≡ ±1 (mod 8)` of the block weighs at most `4 log N / q`, a
  prime `q ≡ ±3 (mod 8)` weighs nothing, and the prime powers that are not prime cost at most
  `2 (ψ − θ)(N²)/N`;
* `block_ge`: `∑_{q ∈ blockPrimes N} 1/q ≥ 1/8` for `N` large enough (Mathlib:
  `ψ(x) − θ(x) ≤ C √x`);
* `exists_primeSet`: by induction, successive disjoint blocks give the set `S`.

Numerical check done beforehand: `scripts/check_blocks.py`.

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

/- ### Mertens for `Λ`, lower bound -/

/-- `∑_{d ≤ N} Λ(d) ⌊N/d⌋ = ∑_{n ≤ N} log n`, since `log = Λ ∗ 1`. -/
lemma sum_vonMangoldt_mul_div_eq (N : ℕ) :
    ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) = ∑ n ∈ Ioc 0 N, Real.log n := by
  rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.vonMangoldt_sum]

/-- **Mertens for `Λ`, lower bound**: `log N − 1 ≤ ∑_{d ≤ N} Λ(d)/d` for `N ≥ 1`. -/
theorem sum_vonMangoldt_div_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ d ∈ Ioc 0 N, Λ d / d := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) ≤ N * ∑ d ∈ Ioc 0 N, Λ d / d := by
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = N * (Λ d / d) := by ring
  have h2 := sum_vonMangoldt_mul_div_eq N
  have h3 := sum_log_eq_log_factorial N
  have hst := Stirling.le_log_factorial_stirling (n := N) (by omega)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have key : (N : ℝ) * (Real.log N - 1) ≤ N * ∑ d ∈ Ioc 0 N, Λ d / d := by
    linarith
  exact le_of_mul_le_mul_left key hN'

/- ### Lower bound on a block `]N, N²]` -/

/-- **Lower bound on a block**: for `N ≥ 1`,
`log N − (13 log 4 + 65) ≤ ∑_{N < d ≤ N²} (1 + χ₈(d)) Λ(d)/d`. -/
theorem sum_block_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - (13 * Real.log 4 + 65) ≤ ∑ d ∈ Ioc N (N ^ 2), (1 + chi d) * Λ d / d := by
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h1N2 : 1 ≤ N ^ 2 := le_trans hN hNN
  have hsplit : ∑ d ∈ Ioc 0 N, (1 + chi d) * Λ d / d
      + ∑ d ∈ Ioc N (N ^ 2), (1 + chi d) * Λ d / d
      = ∑ d ∈ Ioc 0 (N ^ 2), (1 + chi d) * Λ d / d :=
    sum_Ioc_consecutive _ (Nat.zero_le N) hNN
  have hdec : ∑ d ∈ Ioc 0 (N ^ 2), (1 + chi d) * Λ d / d
      = ∑ d ∈ Ioc 0 (N ^ 2), Λ d / d + ∑ d ∈ Ioc 0 (N ^ 2), fChi d := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [fChi_apply]
    ring
  have hup := sum_one_add_chi_vonMangoldt_le hN
  have hM := sum_vonMangoldt_div_ge h1N2
  have hF := (abs_le.mp (abs_sum_fChi_le (N ^ 2))).1
  have hlog : Real.log ((N ^ 2 : ℕ) : ℝ) = 2 * Real.log N := by
    rw [Nat.cast_pow]
    exact (Real.log_pow (N : ℝ) 2).trans (by norm_num)
  linarith

/- ### Upper bound on a block -/

/-- The primes `q ≡ ±1 (mod 8)` of `]N, N²]`. -/
def blockPrimes (N : ℕ) : Finset ℕ :=
  (Ioc N (N ^ 2)).filter (fun q => q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7))

lemma mem_blockPrimes {N q : ℕ} :
    q ∈ blockPrimes N ↔ (N < q ∧ q ≤ N ^ 2) ∧ q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) := by
  simp only [blockPrimes, Finset.mem_filter, Finset.mem_Ioc]

/-- For a prime `q ≠ 2`, `1 + χ₈(q)` is `2` if `q ≡ ±1 (mod 8)` and `0` otherwise. -/
lemma one_add_chi_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    1 + chi q = if q % 8 = 1 ∨ q % 8 = 7 then 2 else 0 := by
  have hodd : ¬ q % 2 = 0 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  rw [chi_eq, ite_eq_right hodd]
  split_ifs <;> norm_num

/-- Prime term of a block: `(1 + χ₈(q)) Λ(q)/q ≤ 4 log N · 1/q` if `q ≡ ±1 (mod 8)`, and `0`
otherwise (for `N ≥ 2`, so `q ≠ 2`). -/
lemma prime_term_le {N d : ℕ} (hN : 2 ≤ N) (hd : d ∈ Ioc N (N ^ 2)) :
    (if d.Prime then (1 + chi d) * Λ d / d else 0)
      ≤ 4 * Real.log N * (if d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7) then 1 / (d : ℝ) else 0) := by
  have hNd : N < d := (mem_Ioc.mp hd).1
  have hdN : d ≤ N ^ 2 := (mem_Ioc.mp hd).2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  by_cases hp : d.Prime
  · have hd2 : d ≠ 2 := by omega
    have hchi := one_add_chi_prime hp hd2
    by_cases h8 : d % 8 = 1 ∨ d % 8 = 7
    · have hc : d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7) := ⟨hp, h8⟩
      rw [ite_eq_left hp, ite_eq_left hc, hchi, ite_eq_left h8, ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hlogd : Real.log d ≤ 2 * Real.log N := by
        have h1 : (d : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hdN
        calc Real.log d ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hd0 h1
          _ = 2 * Real.log N := (Real.log_pow (N : ℝ) 2).trans (by norm_num)
      have hinv : 0 ≤ 1 / (d : ℝ) := by positivity
      calc 2 * Real.log d / d = 2 * Real.log d * (1 / d) := by ring
        _ ≤ 4 * Real.log N * (1 / d) := mul_le_mul_of_nonneg_right (by linarith) hinv
    · have hc : ¬ (d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7)) := fun h => h8 h.2
      rw [ite_eq_left hp, ite_eq_right hc, hchi, ite_eq_right h8]
      simp
  · have hc : ¬ (d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7)) := fun h => hp h.1
    rw [ite_eq_right hp, ite_eq_right hc]
    simp

/-- Non-prime term of a block: `(1 + χ₈(d)) Λ(d)/d ≤ (2/N) Λ(d)` for `d > N`. -/
lemma nonprime_term_le {N d : ℕ} (hN : 2 ≤ N) (hd : d ∈ Ioc N (N ^ 2)) :
    (if ¬ d.Prime then (1 + chi d) * Λ d / d else 0)
      ≤ 2 / (N : ℝ) * (if ¬ d.Prime then Λ d else 0) := by
  by_cases hp : d.Prime
  · simp [hp]
  · rw [ite_eq_left hp, ite_eq_left hp]
    have hNd : N < d := (mem_Ioc.mp hd).1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNdR : (N : ℝ) ≤ d := by exact_mod_cast hNd.le
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have hc1 := (abs_le.mp (abs_chi_le_one d)).1
    have hc2 := (abs_le.mp (abs_chi_le_one d)).2
    have h1 : (1 + chi d) * Λ d ≤ 2 * Λ d := by nlinarith
    have h2 : 0 ≤ (1 + chi d) * Λ d := mul_nonneg (by linarith) hΛ
    calc (1 + chi d) * Λ d / d ≤ (1 + chi d) * Λ d / N := div_le_div_of_nonneg_left h2 hN0 hNdR
      _ ≤ 2 * Λ d / N := div_le_div_of_nonneg_right h1 hN0.le
      _ = 2 / (N : ℝ) * Λ d := by ring

/-- `∑_{d ≤ M, d not prime} Λ(d) = ψ(M) − θ(M)` (Mathlib). -/
lemma sum_not_prime_eq (M : ℕ) :
    ∑ d ∈ Ioc 0 M, (if ¬ d.Prime then Λ d else 0)
      = Chebyshev.psi (M : ℝ) - Chebyshev.theta (M : ℝ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]

/-- **Upper bound on a block**: if `ψ(N²) − θ(N²) ≤ B N` and `N ≥ 2`, then
`∑_{N < d ≤ N²} (1 + χ₈(d)) Λ(d)/d ≤ 4 log N ∑_{q ∈ blockPrimes N} 1/q + 2B`. -/
theorem sum_block_le {N : ℕ} (hN : 2 ≤ N) {B : ℝ}
    (hψ : Chebyshev.psi ((N ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((N ^ 2 : ℕ) : ℝ) ≤ B * N) :
    ∑ d ∈ Ioc N (N ^ 2), (1 + chi d) * Λ d / d
      ≤ 4 * Real.log N * ∑ q ∈ blockPrimes N, 1 / (q : ℝ) + 2 * B := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- prime part and non-prime part
  have hdec : ∑ d ∈ Ioc N (N ^ 2), (1 + chi d) * Λ d / d
      = ∑ d ∈ Ioc N (N ^ 2), (if d.Prime then (1 + chi d) * Λ d / d else 0)
        + ∑ d ∈ Ioc N (N ^ 2), (if ¬ d.Prime then (1 + chi d) * Λ d / d else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    by_cases hp : d.Prime
    · rw [ite_eq_left hp, ite_eq_right (not_not.mpr hp), add_zero]
    · rw [ite_eq_right hp, ite_eq_left hp, zero_add]
  have hP : ∑ d ∈ Ioc N (N ^ 2), (if d.Prime then (1 + chi d) * Λ d / d else 0)
      ≤ 4 * Real.log N * ∑ q ∈ blockPrimes N, 1 / (q : ℝ) := by
    calc ∑ d ∈ Ioc N (N ^ 2), (if d.Prime then (1 + chi d) * Λ d / d else 0)
        ≤ ∑ d ∈ Ioc N (N ^ 2),
            4 * Real.log N * (if d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7) then 1 / (d : ℝ) else 0) :=
          sum_le_sum fun d hd => prime_term_le hN hd
      _ = 4 * Real.log N * ∑ q ∈ blockPrimes N, 1 / (q : ℝ) := by
          rw [← mul_sum, blockPrimes, sum_filter]
  have hNP : ∑ d ∈ Ioc N (N ^ 2), (if ¬ d.Prime then (1 + chi d) * Λ d / d else 0)
      ≤ 2 * B := by
    calc ∑ d ∈ Ioc N (N ^ 2), (if ¬ d.Prime then (1 + chi d) * Λ d / d else 0)
        ≤ ∑ d ∈ Ioc N (N ^ 2), 2 / (N : ℝ) * (if ¬ d.Prime then Λ d else 0) :=
          sum_le_sum fun d hd => nonprime_term_le hN hd
      _ = 2 / (N : ℝ) * ∑ d ∈ Ioc N (N ^ 2), (if ¬ d.Prime then Λ d else 0) := by
          rw [mul_sum]
      _ ≤ 2 / (N : ℝ) * ∑ d ∈ Ioc 0 (N ^ 2), (if ¬ d.Prime then Λ d else 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro d hd
            rw [mem_Ioc] at hd ⊢
            omega
          · intro d _ _
            have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
            split_ifs <;> linarith
      _ = 2 / (N : ℝ) * (Chebyshev.psi ((N ^ 2 : ℕ) : ℝ)
            - Chebyshev.theta ((N ^ 2 : ℕ) : ℝ)) := by
          rw [sum_not_prime_eq]
      _ ≤ 2 / (N : ℝ) * (B * N) := mul_le_mul_of_nonneg_left hψ (by positivity)
      _ = 2 * B * ((N : ℝ) / N) := by ring
      _ = 2 * B := by rw [div_self hN0.ne', mul_one]
  rw [hdec]
  linarith

/- ### A block far enough weighs at least `1/8` -/

/-- **Blocks**: there is `N₀` such that `∑_{q ∈ blockPrimes N} 1/q ≥ 1/8` for every `N ≥ N₀`. -/
theorem block_ge : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (1 : ℝ) / 8 ≤ ∑ q ∈ blockPrimes N, 1 / (q : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hB0 : 0 ≤ max C₁ 0 := le_max_right C₁ 0
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ C = 13 * Real.log 4 + 65 + 2 * max C₁ 0 :=
    ⟨_, by linarith, rfl⟩
  refine ⟨max 2 ⌈Real.exp (2 * C)⌉₊, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hexp : Real.exp (2 * C) ≤ N := by
    have h1 := Nat.le_ceil (Real.exp (2 * C))
    have h2 : ⌈Real.exp (2 * C)⌉₊ ≤ N := le_trans (le_max_right _ _) hN
    have h2' : (⌈Real.exp (2 * C)⌉₊ : ℝ) ≤ N := by exact_mod_cast h2
    linarith
  have hlogN : 2 * C ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  -- `ψ(N²) − θ(N²) ≤ max C₁ 0 · N`
  have hψ : Chebyshev.psi ((N ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((N ^ 2 : ℕ) : ℝ)
      ≤ max C₁ 0 * N := by
    have h := hC₁ ((N ^ 2 : ℕ) : ℝ)
    have hsq : Real.sqrt ((N ^ 2 : ℕ) : ℝ) = N := by
      rw [Nat.cast_pow, Real.sqrt_sq hN0.le]
    rw [hsq] at h
    have : C₁ * N ≤ max C₁ 0 * N := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hN0.le
    linarith
  have hlow := sum_block_ge (by omega : 1 ≤ N)
  have hup := sum_block_le hN2 hψ
  have hpos : 0 < Real.log N := by linarith
  have key : Real.log N * (1 / 8) ≤ Real.log N * ∑ q ∈ blockPrimes N, 1 / (q : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left key hpos

/- ### Finite set of primes for the sieve -/

/-- For all `K` and `m`, there is a finite set `S` of primes `q ≡ ±1 (mod 8)`, all `> K`, with
`∑_{q ∈ S} 1/q ≥ m/8`: we add a block `]N, N²]` beyond `K` and `S`. -/
theorem exists_primeSet_aux (K m : ℕ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧ K < q)
      ∧ (m : ℝ) / 8 ≤ ∑ q ∈ S, 1 / (q : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := block_ge
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S, hS, hsum⟩ := ih
    obtain ⟨N, hN₀N, hKN, hSN⟩ : ∃ N : ℕ, N₀ ≤ N ∧ K ≤ N ∧ ∀ q ∈ S, q ≤ N :=
      ⟨max N₀ (max K (S.sup id)), le_max_left _ _,
        le_trans (le_max_left K (S.sup id)) (le_max_right N₀ _),
        fun q hq => le_trans (Finset.le_sup (f := id) hq)
          (le_trans (le_max_right K (S.sup id)) (le_max_right N₀ _))⟩
    have hdisj : Disjoint S (blockPrimes N) := by
      rw [Finset.disjoint_left]
      intro q hqS hqB
      have h1 : N < q := (mem_blockPrimes.mp hqB).1.1
      have h2 := hSN q hqS
      omega
    refine ⟨S ∪ blockPrimes N, fun q hq => ?_, ?_⟩
    · rcases Finset.mem_union.mp hq with h | h
      · exact hS q h
      · have h' := mem_blockPrimes.mp h
        have h1 : N < q := h'.1.1
        exact ⟨h'.2.1, h'.2.2, by omega⟩
    · rw [Finset.sum_union hdisj]
      have hB := hN₀ N hN₀N
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      linarith

/-- **Set of primes for the sieve**: for every `K`, there is a finite set `S` of primes
`q ≡ ±1 (mod 8)`, all `> K`, with `∑_{q ∈ S} 1/q ≥ 1`. -/
theorem exists_primeSet (K : ℕ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧ K < q)
      ∧ 1 ≤ ∑ q ∈ S, 1 / (q : ℝ) := by
  obtain ⟨S, hS, hsum⟩ := exists_primeSet_aux K 8
  refine ⟨S, hS, ?_⟩
  have h8 : ((8 : ℕ) : ℝ) / 8 = 1 := by norm_num
  linarith

end Erdos372Project
