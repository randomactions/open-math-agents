import Mathlib

/-!
# Mean square displacement of cubic-lattice self-avoiding walks

Sources: https://oeis.org/A078605 and equation (16) at
https://mathworld.wolfram.com/Self-AvoidingWalkConnectiveConstant.html

The OEIS numerator fixes the first step. Signed coordinate permutations act transitively
on first steps and preserve squared displacement, so the mean is the same either way.
The exponent in dimension three is given numerically in the sources, so the statement
quantifies over the exponent and asks for a positive, finite limiting amplitude.
-/

open Filter
open scoped BigOperators

namespace OMA.S_oeis_a078605

def step (direction : Fin 6) : ℤ × ℤ × ℤ :=
  match direction.val with
  | 0 => (1, 0, 0)
  | 1 => (-1, 0, 0)
  | 2 => (0, 1, 0)
  | 3 => (0, -1, 0)
  | 4 => (0, 0, 1)
  | _ => (0, 0, -1)

def vertex {n : ℕ} (walk : Fin n → Fin 6) (j : Fin (n + 1)) : ℤ × ℤ × ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), step (walk i)

noncomputable def selfAvoidingWalks (n : ℕ) : Finset (Fin n → Fin 6) := by
  classical
  exact Finset.univ.filter fun walk =>
    Function.Injective (vertex walk) ∧ ∀ i : Fin n, i.val = 0 → walk i = 0

def squaredDisplacement {n : ℕ} (walk : Fin n → Fin 6) : ℤ :=
  let (x, y, z) := vertex walk (Fin.last n)
  x ^ 2 + y ^ 2 + z ^ 2

noncomputable def meanSquareDisplacement (n : ℕ) : ℝ :=
  (∑ walk ∈ selfAvoidingWalks n, (squaredDisplacement walk : ℝ)) /
    (selfAvoidingWalks n).card

theorem main :
    ∃ (ν amplitude : ℝ), 0 < ν ∧ 0 < amplitude ∧
      Tendsto (fun n : ℕ => meanSquareDisplacement n / Real.rpow n (2 * ν))
        atTop (nhds amplitude) := by
  sorry

end OMA.S_oeis_a078605
