/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Forward

/-! Perturbations of normalized zero-free vectors along their polynomial orbits. -/

@[expose] public section
noncomputable section

namespace Esterle.Forward

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (E : Forward X)

/-- A polynomial orbit direction vanishing at the base point admits a positive step
that preserves normalization and zero-freeness on the whole open disc. -/
theorem orbit_tangent {a : ℂ} {v h : X} (hv : E.ev a v = 1) (hz : ∀ z ∈ disc, E.ev z v ≠ 0)
    (hh : h ∈ E.orbit v) (h0 : E.ev a h = 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ E.ev a (v + (t : ℂ) • h) = 1 ∧
      ∀ z ∈ disc, E.ev z (v + (t : ℂ) • h) ≠ 0 := by
  obtain ⟨p, hp⟩ := E.poly_mul_of_mem hh
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn p.continuousOn
  let t := (|C| + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, inv_le_one_of_one_le₀ (le_add_of_nonneg_left (abs_nonneg C)), ?_, ?_⟩
  · rw [map_add, map_smul, hv, h0, smul_zero, add_zero]
  intro z hzd
  have hbound : ‖(t : ℂ) * p.eval z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    unfold t
    rw [inv_mul_eq_div, div_lt_one (by positivity)]
    exact ((hC z (Metric.ball_subset_closedBall hzd)).trans (le_abs_self C)).trans_lt
      (lt_add_one _)
  have hne : 1 + (t : ℂ) * p.eval z ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hbound
    exact lt_irrefl _ hbound
  rw [map_add, map_smul, smul_eq_mul, hp z hzd, ← mul_assoc, ← one_add_mul]
  exact mul_ne_zero hne (hz z hzd)

end Esterle.Forward
