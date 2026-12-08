module

public import Mathlib
public import Erdos372.Roots

/-!
# Finite sieve by the Chinese remainder theorem (Section 6 of the article)

For a finite set `S` of primes `q ≡ ±1 (mod 8)`, with product `Q = ∏_{q ∈ S} q`:

* `card_goodResidues_le`: at most `∏_{q ∈ S} (q − 2)` residues `r ∈ [0, Q)` satisfy
  `r² ≢ 2 (mod q)` for every `q ∈ S` (induction on `S`: `r ↦ (r mod q, r mod Q')` is injective
  by the Chinese remainder theorem, and there are at most `q − 2` non-roots modulo `q`,
  `card_nonRoots_le` from `Roots.lean`);
* `card_sieve_le`: `#{x ∈ [3, X] : no q ∈ S divides x² − 2} ≤ (⌊X/Q⌋ + 1) ∏ (q − 2)`
  (injection `x ↦ (⌊x/Q⌋, x mod Q)`);
* `card_sieve_le_real`: the same quantity is `≤ X ∏ (1 − 2/q) + Q`;
* `prod_one_sub_le_exp`: `∏ (1 − 2/q) ≤ exp(−2 ∑ 1/q)`, hence `card_sieve_le_exp`.

Numerical check done beforehand: `scripts/check_sieve.py`.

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

/-- Residues `r ∈ [0, Q)`, `Q = ∏_{q ∈ S} q`, such that `r² ≢ 2 (mod q)` for every `q ∈ S`. -/
def goodResidues (S : Finset ℕ) : Finset ℕ :=
  (range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, ¬ r ^ 2 ≡ 2 [MOD q])

/-- At most `∏_{q ∈ S} (q − 2)` good residues modulo `∏_{q ∈ S} q` (Chinese remainder
theorem). -/
lemma card_goodResidues_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7)) :
    (goodResidues S).card ≤ ∏ q ∈ S, (q - 2) := by
  revert hS
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    calc (goodResidues ∅).card ≤ (range (∏ q ∈ (∅ : Finset ℕ), q)).card := card_filter_le _ _
      _ = 1 := by rw [Finset.prod_empty, card_range]
  | insert q S hqS ih =>
    intro hS
    have hS' : ∀ q' ∈ S, q'.Prime ∧ (q' % 8 = 1 ∨ q' % 8 = 7) :=
      fun q' hq' => hS q' (Finset.mem_insert_of_mem hq')
    have hq := hS q (Finset.mem_insert_self q S)
    have hqpos : 0 < q := hq.1.pos
    have hQpos : 0 < ∏ q' ∈ S, q' := Finset.prod_pos fun q' hq' => (hS' q' hq').1.pos
    have hcop : Nat.Coprime q (∏ q' ∈ S, q') := Nat.Coprime.prod_right fun q' hq' =>
      (Nat.coprime_primes hq.1 (hS' q' hq').1).mpr (fun h => hqS (by rw [h]; exact hq'))
    -- `r ↦ (r mod q, r mod Q')` maps the good residues modulo `q Q'` into the product
    have hmaps : ∀ r ∈ goodResidues (insert q S), (r % q, r % (∏ q' ∈ S, q')) ∈
        ((range q).filter (fun r => ¬ r ^ 2 ≡ 2 [MOD q])) ×ˢ goodResidues S := by
      intro r hr
      simp only [goodResidues, mem_filter] at hr
      simp only [mem_product, goodResidues, mem_filter, mem_range]
      refine ⟨⟨Nat.mod_lt r hqpos, ?_⟩, Nat.mod_lt r hQpos, ?_⟩
      · intro h
        exact hr.2 q (Finset.mem_insert_self q S) (((Nat.mod_modEq r q).pow 2).symm.trans h)
      · intro q' hq' h
        have hmod : r % (∏ q' ∈ S, q') ≡ r [MOD q'] :=
          (Nat.mod_modEq r _).of_dvd (Finset.dvd_prod_of_mem (fun q' => q') hq')
        exact hr.2 q' (Finset.mem_insert_of_mem hq') ((hmod.pow 2).symm.trans h)
    -- injectivity: Chinese remainder theorem
    have hinj : Set.InjOn (fun r => (r % q, r % (∏ q' ∈ S, q')))
        (goodResidues (insert q S) : Set ℕ) := by
      intro r hr s hs hrs
      have hrs' : (r % q, r % (∏ q' ∈ S, q')) = (s % q, s % (∏ q' ∈ S, q')) := hrs
      obtain ⟨h1, h2⟩ : r % q = s % q ∧ r % (∏ q' ∈ S, q') = s % (∏ q' ∈ S, q') :=
        Prod.mk.inj hrs'
      have hmod : r ≡ s [MOD q * ∏ q' ∈ S, q'] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      have hr1 : r ∈ goodResidues (insert q S) := hr
      have hs1 : s ∈ goodResidues (insert q S) := hs
      simp only [goodResidues, mem_filter, mem_range, Finset.prod_insert hqS] at hr1 hs1
      exact Nat.ModEq.eq_of_lt_of_lt hmod hr1.1 hs1.1
    calc (goodResidues (insert q S)).card
        ≤ (((range q).filter (fun r => ¬ r ^ 2 ≡ 2 [MOD q])) ×ˢ goodResidues S).card :=
          card_le_card_of_injOn (fun r => (r % q, r % (∏ q' ∈ S, q')))
            (fun r hr => hmaps r hr) hinj
      _ = ((range q).filter (fun r => ¬ r ^ 2 ≡ 2 [MOD q])).card * (goodResidues S).card :=
          card_product _ _
      _ ≤ (q - 2) * ∏ q' ∈ S, (q' - 2) :=
          Nat.mul_le_mul (card_nonRoots_le hq.1 hq.2) (ih hS')
      _ = ∏ q' ∈ insert q S, (q' - 2) :=
          (Finset.prod_insert (f := fun q' => q' - 2) hqS).symm

/-- **Finite sieve**: `#{x ∈ [3, X] : no q ∈ S divides x² − 2} ≤ (⌊X/Q⌋ + 1) ∏ (q − 2)`,
by the injection `x ↦ (⌊x/Q⌋, x mod Q)` into `[0, ⌊X/Q⌋] × goodResidues S`. -/
theorem card_sieve_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7))
    (X : ℕ) :
    ((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card
      ≤ (X / (∏ q ∈ S, q) + 1) * ∏ q ∈ S, (q - 2) := by
  have hQpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS q hq).1.pos
  have hmaps : ∀ x ∈ (Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2),
      (x / (∏ q ∈ S, q), x % (∏ q ∈ S, q)) ∈ range (X / (∏ q ∈ S, q) + 1) ×ˢ goodResidues S := by
    intro x hx
    rw [mem_filter, mem_Icc] at hx
    have h2x : 2 ≤ x := le_trans (by norm_num) hx.1.1
    simp only [mem_product, goodResidues, mem_filter, mem_range]
    refine ⟨Nat.lt_add_one_of_le (Nat.div_le_div_right hx.1.2), Nat.mod_lt x hQpos, ?_⟩
    intro q hq h
    have hmod : x % (∏ q ∈ S, q) ≡ x [MOD q] :=
      (Nat.mod_modEq x _).of_dvd (Finset.dvd_prod_of_mem (fun q => q) hq)
    exact hx.2 q hq ((dvd_sq_sub_two_iff h2x).mpr ((hmod.pow 2).symm.trans h))
  have hinj : Set.InjOn (fun x => (x / (∏ q ∈ S, q), x % (∏ q ∈ S, q)))
      ((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2) : Set ℕ) := by
    intro x _ y _ hxy
    have hxy' : (x / (∏ q ∈ S, q), x % (∏ q ∈ S, q)) = (y / (∏ q ∈ S, q), y % (∏ q ∈ S, q)) :=
      hxy
    obtain ⟨h1, h2⟩ : x / (∏ q ∈ S, q) = y / (∏ q ∈ S, q) ∧
        x % (∏ q ∈ S, q) = y % (∏ q ∈ S, q) := Prod.mk.inj hxy'
    calc x = (∏ q ∈ S, q) * (x / (∏ q ∈ S, q)) + x % (∏ q ∈ S, q) := (Nat.div_add_mod x _).symm
      _ = (∏ q ∈ S, q) * (y / (∏ q ∈ S, q)) + y % (∏ q ∈ S, q) := by rw [h1, h2]
      _ = y := Nat.div_add_mod y _
  calc ((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card
      ≤ (range (X / (∏ q ∈ S, q) + 1) ×ˢ goodResidues S).card :=
        card_le_card_of_injOn (fun x => (x / (∏ q ∈ S, q), x % (∏ q ∈ S, q)))
          (fun x hx => hmaps x hx) hinj
    _ = (X / (∏ q ∈ S, q) + 1) * (goodResidues S).card := by rw [card_product, card_range]
    _ ≤ (X / (∏ q ∈ S, q) + 1) * ∏ q ∈ S, (q - 2) :=
        Nat.mul_le_mul (le_refl _) (card_goodResidues_le S hS)

/-- **Finite sieve, real version**:
`#{x ∈ [3, X] : no q ∈ S divides x² − 2} ≤ X ∏ (1 − 2/q) + Q`. -/
theorem card_sieve_le_real (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7))
    (X : ℕ) :
    (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ X * ∏ q ∈ S, (1 - 2 / (q : ℝ)) + ((∏ q ∈ S, q : ℕ) : ℝ) := by
  have hQpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS q hq).1.pos
  have hQ : (0 : ℝ) < ((∏ q ∈ S, q : ℕ) : ℝ) := by exact_mod_cast hQpos
  have hP0 : (0 : ℝ) ≤ ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPQn : ∏ q ∈ S, (q - 2) ≤ ∏ q ∈ S, q :=
    Finset.prod_le_prod₀ (fun q _ => Nat.zero_le (q - 2)) (fun q _ => Nat.sub_le q 2)
  have hPQ : ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) ≤ ((∏ q ∈ S, q : ℕ) : ℝ) := Nat.cast_le.mpr hPQn
  -- `∏ (q − 2) = Q ∏ (1 − 2/q)` in `ℝ`
  have hfact : ((∏ q ∈ S, (q - 2) : ℕ) : ℝ)
      = ((∏ q ∈ S, q : ℕ) : ℝ) * ∏ q ∈ S, (1 - 2 / (q : ℝ)) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have h2 : 2 ≤ q := (hS q hq).1.two_le
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (hS q hq).1.ne_zero
    rw [Nat.cast_sub h2, one_sub_div hq0, mul_div_cancel₀ _ hq0]
    norm_num
  have hdiv : ((X / (∏ q ∈ S, q) : ℕ) : ℝ) ≤ (X : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) := Nat.cast_div_le
  have hcard : (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ (((X / (∏ q ∈ S, q) : ℕ) : ℝ) + 1) * ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) := by
    exact_mod_cast card_sieve_le S hS X
  calc (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ (((X / (∏ q ∈ S, q) : ℕ) : ℝ) + 1) * ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) := hcard
    _ = ((X / (∏ q ∈ S, q) : ℕ) : ℝ) * ((∏ q ∈ S, (q - 2) : ℕ) : ℝ)
          + ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) := by ring
    _ ≤ (X : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) * ((∏ q ∈ S, (q - 2) : ℕ) : ℝ)
          + ((∏ q ∈ S, q : ℕ) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hdiv hP0) hPQ
    _ = X * ∏ q ∈ S, (1 - 2 / (q : ℝ)) + ((∏ q ∈ S, q : ℕ) : ℝ) := by
        rw [hfact, ← mul_assoc, div_mul_cancel₀ _ hQ.ne']

/-- `∏ (1 − 2/q) ≤ exp(−2 ∑ 1/q)` for `q ≥ 2`, since `1 + t ≤ exp t`. -/
lemma prod_one_sub_le_exp (S : Finset ℕ) (hS : ∀ q ∈ S, 2 ≤ q) :
    ∏ q ∈ S, (1 - 2 / (q : ℝ)) ≤ Real.exp (-2 * ∑ q ∈ S, 1 / (q : ℝ)) := by
  have h : Real.exp (-2 * ∑ q ∈ S, 1 / (q : ℝ)) = ∏ q ∈ S, Real.exp (-2 * (1 / (q : ℝ))) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [h]
  refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q _ => ?_)
  · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hS q hq
    have hq0 : (0 : ℝ) < q := by linarith
    have hle : 2 / (q : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hq0]
      linarith
    linarith
  · have e : 1 - 2 / (q : ℝ) = -2 * (1 / (q : ℝ)) + 1 := by ring
    rw [e]
    exact Real.add_one_le_exp _

/-- **Finite sieve, form used**:
`#{x ∈ [3, X] : no q ∈ S divides x² − 2} ≤ X exp(−2 ∑ 1/q) + Q`. -/
theorem card_sieve_le_exp (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7))
    (X : ℕ) :
    (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ X * Real.exp (-2 * ∑ q ∈ S, 1 / (q : ℝ)) + ((∏ q ∈ S, q : ℕ) : ℝ) := by
  have h1 := card_sieve_le_real S hS X
  have h2 := prod_one_sub_le_exp S (fun q hq => (hS q hq).1.two_le)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
  linarith

end Erdos372Project
