module

public import Mathlib
public import Erdos372.Reduction
public import Erdos372.Sieve
public import Erdos372.ChebyshevStep
public import Erdos372.Blocks

/-!
# `DensityHypothesis`, then `erdos_372` without hypothesis (Section 9 of the article)

Assembly of the previous files. Let `C` be the constant of (★) (`star_inequality`), `D = 12 C + 12`,
and `S` a finite set of primes `q ≡ ±1 (mod 8)`, all `> e^D`, with `∑_{q ∈ S} 1/q ≥ 1`
(`exists_primeSet`). For `X` large enough (`X ≥ max S`, `X ≥ 12 ∏_{q ∈ S} q`, `log X ≥ D/2`),
assume `2 |A_X| ≤ X`, where `A_X = {x ∈ [3, X] : P(x² − 2) > X + 1}`:

* if some `q ∈ S` divides `x² − 2` for `x ∈ A_X`, the smooth part satisfies
  `sm X x ≥ log q > D` (`log_le_sm`);
* the other `x ∈ [3, X]` number at most `X e^{−2} + ∏ q ≤ 5X/12` (sieve, `card_sieve_le_exp`);
* (★) then gives `X log X − C X + D (|A_X| − 5X/12) ≤ 2 log X · |A_X|`, hence `D ≤ 12 C`:
  contradiction.

Hence `DensityHypothesis`, then `erdos_372` without hypothesis by the reduction of `Reduction.lean`
(`erdos_372_of_densityHypothesis`). `Solution.lean` states it under the name `Erdos372.erdos_372` of
the statement of Formal Conjectures (references in `Reduction.lean` and `docs/erdos-372.bib`).

Numerical check done beforehand: `scripts/check_density.py`.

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

/-- `exp(−2) ≤ 1/3`, since `exp 2 ≥ 2 + 1`. -/
lemma exp_neg_two_le : Real.exp (-2) ≤ 1 / 3 := by
  have h2 : 3 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2
    linarith
  have hprod : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos := Real.exp_pos (-2)
  have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
  linarith

/-- **`DensityHypothesis`**: for infinitely many `X`, more than half of the integers
`x ∈ [3, X]` have a prime factor of `x² − 2` larger than `X + 1`. -/
theorem densityHypothesis_holds : DensityHypothesis := by
  obtain ⟨C, hC0, hstarC⟩ := star_inequality
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 12 * C + 12 := ⟨_, rfl⟩
  have hD0 : 0 < D := by linarith
  obtain ⟨S, hS, hsumS⟩ := exists_primeSet ⌈Real.exp D⌉₊
  have hS' : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) :=
    fun q hq => ⟨(hS q hq).1, (hS q hq).2.1⟩
  -- every `q ∈ S` satisfies `log q > D`
  have hlogq : ∀ q ∈ S, D < Real.log q := by
    intro q hq
    have h1 := Nat.le_ceil (Real.exp D)
    have h2 : ((⌈Real.exp D⌉₊ : ℕ) : ℝ) < q := Nat.cast_lt.mpr (hS q hq).2.2
    have h3 : Real.exp D < q := lt_of_le_of_lt h1 h2
    have h4 := Real.log_lt_log (Real.exp_pos D) h3
    rwa [Real.log_exp] at h4
  unfold DensityHypothesis
  intro N
  -- choice of `X`
  obtain ⟨X, hXN, hX3, hXS, hXQ, hXD⟩ : ∃ X : ℕ, N ≤ X ∧ 3 ≤ X ∧ (∀ q ∈ S, q ≤ X)
      ∧ 12 * (∏ q ∈ S, q) ≤ X ∧ Real.exp (D / 2) ≤ X := by
    refine ⟨N + 3 + S.sup id + 12 * (∏ q ∈ S, q) + ⌈Real.exp (D / 2)⌉₊, by omega, by omega,
      fun q hq => ?_, by omega, ?_⟩
    · have h : q ≤ S.sup id := Finset.le_sup (f := id) hq
      omega
    · have h1 := Nat.le_ceil (Real.exp (D / 2))
      have h2 : ((⌈Real.exp (D / 2)⌉₊ : ℕ) : ℝ)
          ≤ ((N + 3 + S.sup id + 12 * (∏ q ∈ S, q) + ⌈Real.exp (D / 2)⌉₊ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      linarith
  refine ⟨X, hXN, ?_⟩
  show X < 2 * (setA X).card
  by_contra hcon
  have hA : 2 * (setA X).card ≤ X := not_lt.mp hcon
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlogX : D / 2 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos _) hXD
    rwa [Real.log_exp] at h
  -- `A_X ⊆ A' ∪ E`: `A'` = those whose `x² − 2` has a divisor in `S`, `E` = the sieved set
  have hsub : setA X ⊆ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)
      ∪ (Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2) := by
    intro x hx
    rw [Finset.mem_union]
    by_cases h : ∃ q ∈ S, q ∣ x ^ 2 - 2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, fun q hq hdvd => h ⟨q, hq, hdvd⟩⟩)
  have hcardA : (setA X).card ≤ ((setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)).card
      + ((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- on `A'`, the smooth part exceeds `D`
  have hD_le : ∀ x ∈ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2), D ≤ sm X x := by
    intro x hx
    obtain ⟨hxA, q, hqS, hqd⟩ := Finset.mem_filter.mp hx
    have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxA).1).1
    have hqX : q ≤ X + 1 := by
      have := hXS q hqS
      omega
    have hlog := log_le_sm (X := X) (by omega) (hS q hqS).1 hqX hqd
    linarith [hlogq q hqS]
  have hsum1 : D * (((setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ ∑ x ∈ setA X, sm X x := by
    have h1 : ∑ _x ∈ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2), D
        ≤ ∑ x ∈ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2), sm X x :=
      Finset.sum_le_sum hD_le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ x ∈ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2), sm X x
        ≤ ∑ x ∈ setA X, sm X x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => sm_nonneg X x)
    linarith
  -- sieve: `|E| ≤ X e^{−2} + ∏ q ≤ 5X/12`
  have hE := card_sieve_le_exp S hS' X
  have hexpS : Real.exp (-2 * ∑ q ∈ S, 1 / (q : ℝ)) ≤ 1 / 3 :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) exp_neg_two_le
  have hXe := mul_le_mul_of_nonneg_left hexpS hX0.le
  have hQ : (12 : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) ≤ X := by exact_mod_cast hXQ
  -- inequalities in `ℝ`
  have hstar := hstarC X hX3
  have hA' : (2 : ℝ) * ((setA X).card : ℝ) ≤ X := by exact_mod_cast hA
  have hcardA' : ((setA X).card : ℝ)
      ≤ (((setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)).card : ℝ)
        + (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ) := by
    exact_mod_cast hcardA
  have h3 : D * (((setA X).card : ℝ)
        - (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ))
      ≤ D * (((setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)).card : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have h4 : (2 * Real.log X - D) * ((setA X).card : ℝ) ≤ (2 * Real.log X - D) * ((X : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : D * (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ D * (5 * (X : ℝ) / 12) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have hDX : D * X = (12 * C + 12) * X := by rw [hD]
  linarith

/-- **Erdős #372, without hypothesis**: there are infinitely many integers `n` such that
`P(n) > P(n + 1) > P(n + 2)`, where `P` is the largest prime factor. -/
theorem erdos_372 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite :=
  erdos_372_of_densityHypothesis densityHypothesis_holds

end Erdos372Project
