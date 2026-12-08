module

public import Erdos372

/-!
# Erdős Problem 372: solution

Comparator checks that `Erdos372.erdos_372` below has exactly the type of its counterpart in
`Challenge.lean` and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
The proof is `Erdos372Project.erdos_372` (`Erdos372/Density.lean`); the README summarizes it.
-/

public section

namespace Erdos372

/--
Let $P(n)$ denote the largest prime factor of $n$. There are infinitely many $n$ such that
$P(n)>P(n+1)>P(n+2)$.
-/
theorem erdos_372 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite :=
  Erdos372Project.erdos_372

end Erdos372
