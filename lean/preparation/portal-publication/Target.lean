import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Bernoulli

open scoped BigOperators
open Finset Nat

/-- The profiles of the partial ordinary Bell polynomial in (1.20)–(1.21). -/
noncomputable def RosenzweigStanfill.bellProfiles (n k : ℕ) :
    Finset (Fin (n - k + 1) → Fin (k + 1)) :=
  Finset.univ.filter fun j =>
    (∑ i, (j i : ℕ)) = k ∧ (∑ i, (i.val + 1) * (j i : ℕ)) = n

noncomputable def RosenzweigStanfill.bell (n k : ℕ) (s : ℕ → ℂ) : ℂ :=
  ∑ j ∈ RosenzweigStanfill.bellProfiles n k,
    ((k.factorial : ℂ) / ∏ i, ((j i).val.factorial : ℂ)) *
      ∏ i, s (i.val + 1) ^ (j i).val

/-- The negative-integer polylogarithm in (2.49). -/
noncomputable def RosenzweigStanfill.negativePolylog (j : ℕ) (z : ℂ) : ℂ :=
  ((fun (f : ℂ → ℂ) (w : ℂ) => w * deriv f w)^[j]) (fun w => w / (1 - w)) z

noncomputable def RosenzweigStanfill.s2 (n : ℕ) : ℂ :=
  if n = 0 then 0 else -(bernoulli n : ℂ) / n

/-- The polynomial in (1.5) for the Bernoulli sequence in Theorem 1.5. -/
noncomputable def RosenzweigStanfill.p (j : ℕ) (t : ℂ) : ℂ :=
  ∑ k ∈ range (j + 1),
    (-1 : ℂ)^k / (k ! : ℂ) * RosenzweigStanfill.bell j k RosenzweigStanfill.s2 * t^k

/-- The primary recurrence in (1.14), as given in Lemma 2.11. -/
noncomputable def RosenzweigStanfill.c (α : ℝ) : ℕ → ℂ
  | 0 => 1 / (2 * (Real.sin α : ℂ))
  | j + 1 =>
      if α = Real.pi / 2 then
        ((2 : ℂ)^(j + 2) - 1) * (bernoulli (j + 2) : ℂ) / ((j + 2)! : ℂ)
      else
        (Real.sin α : ℂ) *
          (-(Complex.I * (Real.cos (2 * α) / Real.sin (2 * α) : ℂ))^
              (if Even (j + 1) then 1 else 0) / ((j + 1)! : ℂ) *
              RosenzweigStanfill.negativePolylog (j + 1) (Complex.exp (2 * α * Complex.I)) -
            ∑ q : Fin j,
              RosenzweigStanfill.c α (q.val + 1) * RosenzweigStanfill.c α (j - q.val))
  termination_by n => n
  decreasing_by all_goals omega

noncomputable def RosenzweigStanfill.d (α : ℝ) (j k : ℕ) : ℂ :=
  if k = 0 then
    if j = 0 then 1 else 0
  else if k ≤ j then
    (1 / ((2 * j)! : ℂ)) * ∑ ell ∈ Icc k j,
      (Nat.choose (ell - 1) (k - 1) : ℂ) * (-1 : ℂ)^(ell - k) /
        (4 : ℂ)^ell / (Real.sin α : ℂ)^(2 * ell) *
        ∑ v ∈ range (2 * ell + 1), (-1 : ℂ)^v * (Nat.choose (2 * ell) v : ℂ) *
          ((ell : ℂ) - v)^(2 * j)
  else 0

noncomputable def RosenzweigStanfill.b (α : ℝ) (i k : ℕ) : ℂ :=
  ∑ j ∈ range (i / 2 + 1),
    RosenzweigStanfill.d α (k + j) k * RosenzweigStanfill.c α (i - 2 * j)

noncomputable def RosenzweigStanfill.w (k : ℕ) : ℂ :=
  (∏ q ∈ range k, ((1 / 2 : ℂ) + q))^2 / (k ! : ℂ)^2

noncomputable def RosenzweigStanfill.A (α : ℝ) (ell : ℕ) : ℂ :=
  ∑ k ∈ range (ell / 2 + 1),
    RosenzweigStanfill.w k * RosenzweigStanfill.b α (ell - 2 * k) k

/-- The two sums inside the bracket in (1.13). -/
noncomputable def RosenzweigStanfill.paperBracket (m : ℕ) (α : ℝ) : ℂ :=
  (∑ ell ∈ Icc 1 (m + 1),
    (-1 : ℂ)^ell * (ell ! : ℂ) * RosenzweigStanfill.p (m + 1 - ell) (-m) *
      RosenzweigStanfill.A α ell) +
  (1 / 2 : ℂ) * ∑ ell ∈ range (m + 1),
    (-1 : ℂ)^ell * (ell ! : ℂ) * RosenzweigStanfill.p (m - ell) (-m) *
      RosenzweigStanfill.A α ell

/-- Rosenzweig–Stanfill Open Problem 1.6(iv) in arXiv:2606.04225v1. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, Even m → ∀ α : ℝ, 0 < α → α < Real.pi →
    RosenzweigStanfill.paperBracket m α = 0
