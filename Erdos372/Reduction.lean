module

public import Mathlib

/-!
# The family `n = x² − 2`: combinatorial core and reduction (Section 3 of the article)

With `n = x² − 2`, we have `n + 1 = (x − 1)(x + 1)` and `n + 2 = x²`, hence
`P(n + 1) = max(P(x − 1), P(x + 1)) ≤ x + 1` and `P(n + 2) = P(x)`.

* **Triplet lemma**: if `x ≥ 3` is not a *peak* (`P(x) > P(x − 1)` and `P(x) > P(x + 1)`)
  and `P(x² − 2) > x + 1`, then `P(n) > P(n + 1) > P(n + 2)`.
* **Peaks are never adjacent**: `x` and `x + 1` are never both peaks. Hence a subset of
  `[3, X]` with more than `X / 2` elements contains some `x` that is not a peak.
* **Reduction**: the hypothesis `DensityHypothesis` (for infinitely many `X`, more than half of
  the `x ∈ [3, X]` have `P(x² − 2) > X + 1`) implies `erdos_372`.

`DensityHypothesis` is the analytic part of the proof (Chebyshev's argument on `∏ (x² − 2)`,
Mertens for the primes `≡ ±1 (mod 8)` and a finite sieve). It is proved in `Density.lean`; here
it is an argument of the theorem, not an axiom. The family `x² − 2` is Balog's (2001).

## References

The statement `Erdos372.erdos_372`, restated in `Challenge.lean` and proved in `Solution.lean`,
is the one of Formal Conjectures:

* The Formal Conjectures Authors,
  [*The Formal Conjectures Repository*](https://github.com/google-deepmind/formal-conjectures),
  2025;
* M. Firsching, P. Lezeau, S. Mercuri, M. Z. Horváth, Y. Dillies, C. Sönne, E. Wieser,
  F. Zhang, T. Hubert, B. Agüera y Arcas and P. Kohli, *Formal Conjectures: An Open and
  Evolving Benchmark for Verified Discovery in Mathematics*, 2026,
  [arXiv:2605.13171](https://arxiv.org/abs/2605.13171v1).

`P` is `Nat.maxPrimeFac` from Mathlib (`Mathlib/Data/Nat/MaxPrimeFac.lean`, upstreamed from
formal-conjectures). `maxPrimeFac_eq_formalConjectures` checks that it agrees with the
definition of formal-conjectures.

The other references of the article, among them Balog's paper, are in `docs/erdos-372.bib`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the answers of Claude Fable 5.2 in round 1; checked by `lake build`
and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

@[expose] public section

namespace Erdos372Project

open Nat

/-- `x` is a *peak* of `P`: `P(x)` is strictly greater than `P(x − 1)` and `P(x + 1)`. -/
def IsPeak (x : ℕ) : Prop :=
  maxPrimeFac (x - 1) < maxPrimeFac x ∧ maxPrimeFac (x + 1) < maxPrimeFac x

/-- Two consecutive integers `≥ 2` never have the same largest prime factor. -/
lemma maxPrimeFac_ne_succ {m : ℕ} (hm : 2 ≤ m) : maxPrimeFac m ≠ maxPrimeFac (m + 1) := by
  intro h
  have hp : (maxPrimeFac m).Prime := prime_maxPrimeFac_of_one_lt (by omega)
  have h1 : maxPrimeFac m ∣ m := maxPrimeFac_dvd
  have h2 : maxPrimeFac m ∣ m + 1 := by
    rw [h]
    exact maxPrimeFac_dvd
  have h3 : maxPrimeFac m ∣ 1 := by
    exact (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- Two consecutive integers are never both peaks. -/
lemma not_isPeak_and_isPeak_succ (x : ℕ) : ¬ (IsPeak x ∧ IsPeak (x + 1)) := by
  intro h
  simp only [IsPeak] at h
  obtain ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ := h
  have h2' : maxPrimeFac x < maxPrimeFac (x + 1) := by simpa using h2
  exact lt_asymm h1 h2'

/-- **Triplet lemma.** If `x ≥ 3` is not a peak and `x² − 2` has a prime factor `> x + 1`,
then `n = x² − 2` satisfies `P(n) > P(n + 1) > P(n + 2)`. -/
theorem triplet {x : ℕ} (hx : 3 ≤ x) (hpeak : ¬ IsPeak x)
    (hbig : x + 1 < maxPrimeFac (x ^ 2 - 2)) :
    maxPrimeFac (x ^ 2 - 2) > maxPrimeFac (x ^ 2 - 2 + 1) ∧
      maxPrimeFac (x ^ 2 - 2 + 1) > maxPrimeFac (x ^ 2 - 2 + 2) := by
  have h1 : 1 ≤ x := by omega
  have h2 : 2 ≤ x ^ 2 := by
    nlinarith
  have e1 : x ^ 2 - 2 + 1 = (x - 1) * (x + 1) := by
    zify [h1, h2]
    ring
  have e2 : x ^ 2 - 2 + 2 = x ^ 2 := Nat.sub_add_cancel h2
  have hP1 : maxPrimeFac (x ^ 2 - 2 + 1) = max (maxPrimeFac (x - 1)) (maxPrimeFac (x + 1)) := by
    rw [e1]
    exact maxPrimeFac_mul (by omega) (by omega)
  have hP2 : maxPrimeFac (x ^ 2 - 2 + 2) = maxPrimeFac x := by
    rw [e2]
    exact maxPrimeFac_pow (by norm_num) x
  have hne1 : maxPrimeFac (x - 1) ≠ maxPrimeFac x := by
    have h := maxPrimeFac_ne_succ (m := x - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at h
  have hne2 : maxPrimeFac x ≠ maxPrimeFac (x + 1) := maxPrimeFac_ne_succ (by omega)
  simp only [IsPeak, not_and_or, not_lt] at hpeak
  constructor
  · rw [hP1]
    have hle1 : maxPrimeFac (x - 1) ≤ x + 1 := le_trans maxPrimeFac_le (by omega)
    have hle2 : maxPrimeFac (x + 1) ≤ x + 1 := maxPrimeFac_le
    exact lt_of_le_of_lt (max_le hle1 hle2) hbig
  · rw [hP1, hP2]
    rcases hpeak with h | h
    · exact lt_of_lt_of_le (lt_of_le_of_ne h (Ne.symm hne1)) (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_of_le_of_ne h hne2) (le_max_right _ _)

/-- A subset of `[3, X]` with more than `X / 2` elements contains an integer that is not a
peak: otherwise `x ↦ x / 2` would be injective on that subset (two peaks are never adjacent),
with values in `[1, X / 2]`. -/
lemma exists_not_isPeak {A : Finset ℕ} {X : ℕ} (hA : ∀ x ∈ A, 3 ≤ x ∧ x ≤ X)
    (hcard : X < 2 * A.card) : ∃ x ∈ A, ¬ IsPeak x := by
  by_contra hcon
  push Not at hcon
  have hmaps : ∀ x ∈ A, x / 2 ∈ Finset.Icc 1 (X / 2) := by
    intro x hx
    have hx' := hA x hx
    rw [Finset.mem_Icc]
    omega
  have hinj : Set.InjOn (fun x => x / 2) (A : Set ℕ) := by
    intro a ha b hb hab
    have hab' : a / 2 = b / 2 := hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hb' : b = a + 1 := by omega
      subst hb'
      exact not_isPeak_and_isPeak_succ a ⟨hcon a ha, hcon (a + 1) hb⟩
    · have ha' : a = b + 1 := by omega
      subst ha'
      exact not_isPeak_and_isPeak_succ b ⟨hcon b hb, hcon (b + 1) ha⟩
  have hle : A.card ≤ (Finset.Icc 1 (X / 2)).card := by
    exact Finset.card_le_card_of_injOn (fun x => x / 2) (fun x hx => hmaps x hx) hinj
  rw [Nat.card_Icc] at hle
  omega

/-- **Density hypothesis**: for infinitely many `X`, more than half of the
integers `x ∈ [3, X]` have a prime factor of `x² − 2` larger than `X + 1`.
Numerically, the proportion is about `0.70` for `X` from `10³` to `10⁶`
(`scripts/check_x2_minus_2.py`). -/
def DensityHypothesis : Prop :=
  ∀ N : ℕ, ∃ X ≥ N,
    X < 2 * ((Finset.Icc 3 X).filter (fun x => X + 1 < maxPrimeFac (x ^ 2 - 2))).card

/-- **Reduction**: `DensityHypothesis` implies `erdos_372`. -/
theorem erdos_372_of_densityHypothesis (h : DensityHypothesis) :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨X, hXN, hX⟩ := h N
  obtain ⟨x, hxA, hxpeak⟩ := exists_not_isPeak
    (A := (Finset.Icc 3 X).filter (fun x => X + 1 < maxPrimeFac (x ^ 2 - 2))) (X := X)
    (fun x hx => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      exact hx.1) hX
  rw [Finset.mem_filter, Finset.mem_Icc] at hxA
  obtain ⟨⟨hx3, hxX⟩, hbig⟩ := hxA
  have ht := triplet hx3 hxpeak (by omega)
  have hle : x ^ 2 - 2 ≤ N := @hN (x ^ 2 - 2) ht
  have hPle : maxPrimeFac (x ^ 2 - 2) ≤ x ^ 2 - 2 := maxPrimeFac_le
  omega

/-- Check: `Nat.maxPrimeFac` (Mathlib, `n.primeFactorsList.getLastD n`) agrees with the definition
of `Nat.maxPrimeFac` in formal-conjectures (`FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean`,
commits `599cfdf` to `d061a3a`), which its statement of `Erdos372.erdos_372` uses: both are `0` at
`0`, `1` at `1`, and the largest prime factor of `n` for `n ≥ 2`. -/
theorem maxPrimeFac_eq_formalConjectures (n : ℕ) :
    maxPrimeFac n = if n = 1 then 1 else n.primeFactorsList.getLastI := by
  rcases n with _ | _ | n
  · simp [maxPrimeFac, List.getLastI]
  · simp [maxPrimeFac]
  · have hne : (n + 2).primeFactorsList ≠ [] := by simp
    simp [maxPrimeFac, List.getLastI_eq_getLast?_getD, List.getLast?_eq_getLast_of_ne_nil hne]

end Erdos372Project
