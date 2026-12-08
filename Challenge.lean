/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Tristan Martin.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Nat.MaxPrimeFac

/-!
# Erdős Problem 372

*Reference:* [erdosproblems.com/372](https://www.erdosproblems.com/372)

Erdős and Pomerance (1978) asked whether the largest prime factor `P(n)` of `n` satisfies
`P(n) > P(n + 1) > P(n + 2)` for infinitely many `n`. Balog (2001) proved it, with sieve methods.

The theorem below is the statement `Erdos372.erdos_372` of Formal Conjectures
(`FormalConjectures/ErdosProblems/372.lean`, identical at commits `599cfdf` and `d061a3a`),
copied verbatim with its docstring.

`P` is `Nat.maxPrimeFac` from Mathlib (`Mathlib/Data/Nat/MaxPrimeFac.lean`), defined as
`n.primeFactorsList.getLastD n`: the largest prime factor of `n` for `n ≥ 2`, with the values
`0` at `0` and `1` at `1`. These two values do not matter here: `P(n) > P(n + 1) > P(n + 2)`
fails for `n = 0` and `n = 1`, and `n + 1, n + 2 ≥ 2` otherwise. Formal Conjectures states the
problem with its own `Nat.maxPrimeFac`, defined as `if n = 1 then 1 else n.primeFactorsList.getLastI`;
Mathlib's definition was upstreamed from it, and the two agree at every `n`
(`Erdos372Project.maxPrimeFac_eq_formalConjectures` in `Erdos372/Reduction.lean`).
-/

public section

namespace Erdos372

/--
Let $P(n)$ denote the largest prime factor of $n$. There are infinitely many $n$ such that
$P(n)>P(n+1)>P(n+2)$.
-/
theorem erdos_372 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite := by
  sorry

end Erdos372
