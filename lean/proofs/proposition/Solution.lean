-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.ArithSums.LogLaplacianEvenResidueVanishing

open scoped BigOperators
open D5.S3.ArithSums

private theorem rosenzweigStanfillCoefficients_eq (α : ℝ) (n : ℕ) :
    RosenzweigStanfill.c α n = LogLaplacianEvenResidueVanishing.c α n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [RosenzweigStanfill.c, LogLaplacianEvenResidueVanishing.c]
    | succ j =>
      by_cases h : α = Real.pi / 2
      · rw [RosenzweigStanfill.c, LogLaplacianEvenResidueVanishing.c] <;>
          simp only [if_pos h]
      · have hsum :
            (∑ q : Fin j,
              RosenzweigStanfill.c α (q.val + 1) * RosenzweigStanfill.c α (j - q.val)) =
            ∑ q : Fin j,
              LogLaplacianEvenResidueVanishing.c α (q.val + 1) *
                LogLaplacianEvenResidueVanishing.c α (j - q.val) := by
          apply Finset.sum_congr rfl
          intro q _
          have hq := q.isLt
          rw [ih (q.val + 1) (by omega), ih (j - q.val) (by omega)]
        rw [RosenzweigStanfill.c, LogLaplacianEvenResidueVanishing.c] <;>
          simp only [if_neg h, hsum, RosenzweigStanfill.negativePolylog,
            LogLaplacianEvenResidueVanishing.negativePolylog]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, LogLaplacianEvenResidueVanishing.claim,
    RosenzweigStanfill.paperBracket, LogLaplacianEvenResidueVanishing.paperBracket,
    RosenzweigStanfill.A, LogLaplacianEvenResidueVanishing.A,
    RosenzweigStanfill.b, LogLaplacianEvenResidueVanishing.b,
    RosenzweigStanfill.d, LogLaplacianEvenResidueVanishing.d,
    RosenzweigStanfill.w, LogLaplacianEvenResidueVanishing.w,
    RosenzweigStanfill.p, LogLaplacianEvenResidueVanishing.p,
    RosenzweigStanfill.bell, LogLaplacianEvenResidueVanishing.bell,
    RosenzweigStanfill.bellProfiles, LogLaplacianEvenResidueVanishing.bellProfiles,
    RosenzweigStanfill.s2, LogLaplacianEvenResidueVanishing.s2,
    rosenzweigStanfillCoefficients_eq] using LogLaplacianEvenResidueVanishing.result
