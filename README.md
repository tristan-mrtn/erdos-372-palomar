# Erdős problem #372 in Lean 4, packaged for Palomar

[![CI](https://github.com/tristan-mrtn/erdos-372-palomar/actions/workflows/ci.yml/badge.svg)](https://github.com/tristan-mrtn/erdos-372-palomar/actions/workflows/ci.yml)

A complete Lean 4 formalization of an elementary proof that there are infinitely many integers $n$ with

$$P(n) > P(n+1) > P(n+2),$$

where $P(n)$ is the largest prime factor of $n$. Erdős and Pomerance asked this question in 1978 ([Erdős problem #372](https://www.erdosproblems.com/372)); Balog answered it in 2001.

## Verification & Provenance

* **Merged Upstream (`google-deepmind/formal-conjectures`):** The formal statement of the conjecture was reviewed and merged into Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) repository, providing independent validation that the Lean 4 specification accurately captures the mathematical problem under Mathlib standards.
* **Timestamped Registry Record (Palomar Registry):** Archived under the permanent identifier [`PALOMAR-2026-12-09-000012` (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000012&version=1).
* **Kernel-Verified Proof:** The full proof in this repository resolves the frozen target statement (`Challenge.lean` / `Verify.lean`) with zero `sorry`s, relying strictly on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), enforced in CI via axiom checking (`scripts/check_axioms.sh`) and independent kernel replay (`scripts/replay_kernel.sh`).

## Statement

[`Challenge.lean`](Challenge.lean) is the statement to audit. It imports only Mathlib.

```lean
theorem Erdos372.erdos_372 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite
```

- The theorem and its docstring are copied verbatim from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d061a3a6bc2ca2132f378996f5476aec7d0a6e3c/FormalConjectures/ErdosProblems/372.lean), where the problem is stated without proof.
- $P$ is Mathlib's `Nat.maxPrimeFac`, defined as `n.primeFactorsList.getLastD n`: the largest prime factor of $n$ for $n \ge 2$, with the values $P(0) = 0$ and $P(1) = 1$. These two values cannot matter: $n = 0$ and $n = 1$ never satisfy $P(n) > P(n+1) > P(n+2)$, and otherwise $n, n+1, n+2 \ge 2$.
- Formal Conjectures states the problem with its own `Nat.maxPrimeFac`, defined as `if n = 1 then 1 else n.primeFactorsList.getLastI`. Mathlib's definition was upstreamed from it. The theorem `Erdos372Project.maxPrimeFac_eq_formalConjectures` ([`Erdos372/Reduction.lean`](Erdos372/Reduction.lean)) proves that the two agree at every $n$, so the theorem proved here is the Formal Conjectures statement.
- [`Solution.lean`](Solution.lean) proves the same declaration from `Erdos372Project.erdos_372`. [`comparator.json`](comparator.json) asks [Comparator](https://github.com/leanprover/comparator) to check that it has exactly the type of the Challenge and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## The proof

The proof follows the article [*Infinitely many n with P(n) > P(n+1) > P(n+2): an elementary proof, formalized in Lean*](https://github.com/tristan-mrtn/erdos-372/blob/3a68a3e594f31d3bcea6d5d8136689ea82e4b925/docs/erdos-372.pdf) (T. Martin, 2026), section by section; the section numbers below are the article's. All constants are explicit, and all sums are finite.

1. **Reduction** (§ 3, [`Reduction.lean`](Erdos372/Reduction.lean)). Take $n = x^2 - 2$, so that $n + 1 = (x-1)(x+1)$ and $n + 2 = x^2$. Call $x$ a *peak* if $P(x) > P(x-1)$ and $P(x) > P(x+1)$. If $x \ge 3$ is not a peak and $P(x^2 - 2) > x + 1$, then $n = x^2 - 2$ is a solution (`triplet`), because $P(m) \ne P(m+1)$ for $m \ge 2$. Two consecutive integers are never both peaks, so a subset of $[3, X]$ with more than $X/2$ elements contains a non-peak (`exists_not_isPeak`). Hence it is enough that, for infinitely many $X$, more than half of the $x \in [3, X]$ satisfy $P(x^2 - 2) > X + 1$ (`DensityHypothesis`, `erdos_372_of_densityHypothesis`).
2. **Mertens-type estimates** (§ 4, [`Mertens.lean`](Erdos372/Mertens.lean), [`Character.lean`](Erdos372/Character.lean), [`MertensMod8.lean`](Erdos372/MertensMod8.lean)). With the real character $\chi_8$, summation by parts and the explicit bound $\sum_{m \le N} \chi_8(m)/m \ge 1/3$, the convolution identity for $\sum \chi_8(n) \log n / n$ gives $\bigl|\sum_{d \le N} \chi_8(d)\Lambda(d)/d\bigr| \le 3(2 + 2(\log 4 + 4))$, hence $\sum_{d \le N} (1 + \chi_8(d))\Lambda(d)/d \le \log N + 7\log 4 + 34$: the primes $p \equiv \pm 1 \pmod 8$ carry half of the weight in Mertens' theorem.
3. **Roots of $x^2 \equiv 2$** (§ 5, [`Roots.lean`](Erdos372/Roots.lean)). The odd primes dividing some $x^2 - 2$ are the primes $p \equiv \pm 1 \pmod 8$ (supplementary law for 2, Mathlib's `ZMod.exists_sq_eq_two_iff`), $4 \nmid x^2 - 2$, and the roots modulo $p^j$ lie in two classes $\pm x_0$. Hence the number $N_X(d)$ of $x \in [3, X]$ with $d \mid x^2 - 2$ satisfies $\Lambda(d) N_X(d) \le (1 + \chi_8(d))\Lambda(d)(X/d + 1)$.
4. **Finite sieve** (§ 6, [`Sieve.lean`](Erdos372/Sieve.lean)). For a finite set $S$ of primes $q \equiv \pm 1 \pmod 8$, by induction on $S$ and the Chinese remainder theorem, at most $X e^{-2\sum_{q \in S} 1/q} + \prod_{q \in S} q$ integers $x \in [3, X]$ have no $q \in S$ dividing $x^2 - 2$.
5. **Chebyshev step** (§ 7, [`ChebyshevStep.lean`](Erdos372/ChebyshevStep.lean)). The smooth part $s_X(x)$ of $x^2 - 2$ (the sum of $\Lambda(d)$ over $d \mid x^2 - 2$, without the primes larger than $X + 1$) satisfies $\sum_{x \in [3, X]} s_X(x) \le X \log X + C X$, by the local bound of step 3, step 2 and Mathlib's Chebyshev bounds ($\psi(y) \le (\log 4 + 4) y$, $\psi(y) - \theta(y) \le C_1\sqrt y$). With $\sum_x \log(x^2 - 2) \ge 2X\log X - 3X$ (Stirling), this gives the inequality $(\star)$: $X\log X - C_\star X + \sum_{x \in A_X} s_X(x) \le 2\log X \cdot |A_X|$, where $A_X$ is the set of $x$ with $P(x^2 - 2) > X + 1$.
6. **Blocks** (§ 8, [`Blocks.lean`](Erdos372/Blocks.lean)). Upper and lower bounds on $\sum_{N < d \le N^2} (1 + \chi_8(d))\Lambda(d)/d$ show that $\sum 1/q \ge 1/8$ over the primes $q \equiv \pm 1 \pmod 8$ in $(N, N^2]$, for $N$ large; hence, for every $K$, a finite set $S$ of such primes, all larger than $K$, with $\sum_{q \in S} 1/q \ge 1$ (`exists_primeSet`).
7. **Assembly** (§ 9, [`Density.lean`](Erdos372/Density.lean)). Take $D = 12 C_\star + 12$ and $S$ as in step 6 with every $q > e^D$. If $2|A_X| \le X$ for a large $X$, the $x \in A_X$ whose $x^2 - 2$ has a divisor in $S$ have $s_X(x) > D$, and the others number at most $5X/12$ by step 4; with $(\star)$, the terms cancel and leave $X \le 0$. So $2|A_X| > X$ for every large $X$ (`densityHypothesis_holds`), and step 1 gives `erdos_372`.

The threshold is astronomically large (about $10^{267}$), so the proof produces no explicit solution; as written, it gives one solution $n \le X^2$ for each large $X$, and it does not prove Balog's quantitative bound.

## Relation to other work

- **Balog (2001)** proved the theorem, in the stronger form that it holds for $\gg \sqrt{x}$ integers $n \le x$ of the form $m^2 - 2$. The proof formalized here was developed independently and works in the same family; its ingredients are Chebyshev- and Mertens-type estimates, the supplementary law of quadratic reciprocity for 2 and the Chinese remainder theorem. It has not been compared with Balog's paper, so how its method relates to Balog's, and whether it is new, are open.
- **Kim (2020)** gave a short proof from the Maynard–Tao theorem. [plby/lean-proofs](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos372.lean) formalized that route in Lean in August 2026, with its own definition of $P$: it is an earlier and independent Lean proof of the same theorem, by a different method, and it was not built for this submission.
- **The original development**, [tristan-mrtn/erdos-372](https://github.com/tristan-mrtn/erdos-372) at commit `3a68a3e`, runs on Lean v4.33.1 and Mathlib `0df444a`. It imports Formal Conjectures (commit `599cfdf`) and checks with `type_of%` that its theorem has exactly the type of `Erdos372.erdos_372` there. It also holds the article, a numerical check of every lemma (`scripts/check_*.py`) and an independent audit of the formalization (`AUDIT.md`). This repository ports it: the Lean files keep their declarations and proofs, with module headers, Mathlib's `Nat.maxPrimeFac` instead of the copy of Formal Conjectures, and the Formal Conjectures `type_of%` checks replaced by `Challenge.lean`, `Solution.lean` and `maxPrimeFac_eq_formalConjectures`. The file headers cite paths of that repository, such as `docs/…` and `scripts/…`.

## Layout

| Path | Content |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement, Mathlib imports only |
| [`Solution.lean`](Solution.lean) | The same declaration, proved |
| [`comparator.json`](comparator.json) | The Comparator configuration |
| [`formalization.yaml`](formalization.yaml) | Provenance, sources, authorship and AI use ([formalization.yaml v0.4](https://github.com/mathlib-initiative/formalization.yaml)) |
| [`Erdos372/`](Erdos372) | The proof, one file per section of the article |
| [`Verify.lean`](Verify.lean) | `#print axioms` for the finished theorems |
| [`scripts/`](scripts) | `check_axioms.sh` and `replay_kernel.sh` |

## How to verify

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get              # download the compiled Mathlib
lake build                      # check the proof (the Challenge's `sorry` is expected)
bash scripts/check_axioms.sh    # fails on sorry or on a non-standard axiom
bash scripts/replay_kernel.sh   # replays every declaration in the Lean kernel (leanchecker)
```

The [CI](.github/workflows/ci.yml) runs these steps and Palomar's own mechanical preflight, which runs Comparator on `comparator.json` and replays the proof in Lean's kernel and in an independent second kernel.

## Use of AI

This project was carried out with Claude models (Anthropic), under the direction of Tristan Martin.

- The proof in the family $x^2 - 2$ was proposed by Claude Fable 5.2 (`claude-fable-5-2`, Anthropic API), in answers to prompts prepared by Tristan Martin; a second round of the same model critiqued it and proposed a formalization plan.
- The Lean formalization, the numerical checks, the article and the documentation were written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai and Claude Code). The same model ported the formalization to Lean v4.36.0 and the module system, and prepared this repository, in Claude Code on 8 December 2026.
- An independent audit of the original development was carried out by Claude Sonnet 5.5 (`claude-sonnet-5-5`, Claude Code), run as a separate agent without access to the conversations that produced the proof.
- Nothing was accepted on a model's word: every lemma was tested numerically before it was formalized, and the whole proof is checked by Lean. The statement comes from Formal Conjectures and was written by humans. No human expert has reviewed the mathematical argument yet.

## License

[Apache License 2.0](LICENSE). [`Challenge.lean`](Challenge.lean) reproduces the statement and docstring of `Erdos372.erdos_372` from Formal Conjectures, © The Formal Conjectures Authors, under the same license.

## References

- P. Erdős and C. Pomerance, [*On the largest prime factors of n and n+1*](https://doi.org/10.1007/BF01818569), Aequationes Math. 17 (1978), 311–321.
- A. Balog, [*On triplets with descending largest prime factors*](https://doi.org/10.1556/sscmath.38.2001.1-4.3), Studia Sci. Math. Hungar. 38 (2001), 45–50.
- S. Kim, [*Two remarks on the largest prime factors of n and n+1*](https://cs.uwaterloo.ca/journals/JIS/VOL23/Kim/kim22.html), J. Integer Seq. 23 (2020), Article 20.10.1.
- [Erdős problem #372](https://www.erdosproblems.com/372).
- The Formal Conjectures Authors, [*The Formal Conjectures Repository*](https://github.com/google-deepmind/formal-conjectures), 2025.
- [Mathlib](https://github.com/leanprover-community/mathlib4), the Lean mathematical library.
