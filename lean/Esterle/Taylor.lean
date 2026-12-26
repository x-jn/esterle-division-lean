/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Basic

@[expose] public section
noncomputable section
open Filter Topology
open scoped NNReal

namespace Esterle

/-- A convergent scalar expansion throughout the disc has the usual Taylor
coefficients. It suffices to check the convergence radius at one interior point. -/
theorem iteratedDeriv_zero_of_hasSum {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disc)
    (a : ℕ → ℂ) (hs : ∀ z ∈ disc, HasSum (fun n : ℕ => z ^ n * a n) (f z))
    (n : ℕ) : iteratedDeriv n f 0 = (n.factorial : ℂ) * a n := by
  let r : ℝ≥0 := 1 / 2
  have hr : 0 < (r : ℝ) := by norm_num [r]
  have hr' : (r : ℝ) < 1 := by norm_num [r]
  have hpow : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    refine ⟨r, ?_, ?_, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable_norm
      have hmem : ((r : ℝ) : ℂ) ∈ disc := by
        rwa [mem_disc, Complex.norm_real, Real.norm_of_nonneg hr.le]
      simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm] using
        (hs _ hmem).summable.norm
    · exact_mod_cast hr
    · intro z hz
      rw [Metric.eball_coe, mem_ball_iff_norm, sub_zero] at hz
      have hz' := hs z (mem_disc.mpr (hz.trans hr'))
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm,
        zero_add] using hz'
  have he := hpow.eq_formalMultilinearSeries (hf 0 zero_mem_disc).hasFPowerSeriesAt
  have hc := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ he) n
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp hc.symm
    |>.trans (mul_comm _ _)

end Esterle
