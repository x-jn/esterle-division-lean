/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Basic

/-! The bounded difference quotient and its removable value on the disc. -/

@[expose] public section
noncomputable section
open Filter Topology

namespace Esterle
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace Model
variable (E : Model X)

/-- Inside the disc the ring inverse used in `DQ` is an actual inverse. -/
theorem DQ_resolvent {a : ℂ} (ha : a ∈ disc) : IsUnit (1 - a • E.B) := by
  apply isUnit_one_sub_smul_of_lt_inv_spectralRadius
  rw [E.radiusB, inv_one, ← ofReal_norm, ENNReal.ofReal_lt_one]
  exact mem_disc.mp ha

/-- The equation for the difference quotient in the operator algebra. -/
theorem DQ_mul {a : ℂ} (ha : a ∈ disc) : (1 - a • E.B) * E.DQ a = E.B :=
  Ring.mul_inverse_cancel_left _ _ (E.DQ_resolvent ha)

section
variable [CompleteSpace X]

/-- Holomorphic dependence in the operator norm. -/
theorem DQ_differentiable : DifferentiableOn ℂ E.DQ disc := by
  have h : Differentiable ℂ (fun a : ℂ => 1 - a • E.B) :=
    (differentiable_id.smul_const E.B).const_sub 1
  exact (h.differentiableOn.inverse fun a ha => E.DQ_resolvent ha).mul
    (differentiableOn_const E.B)

theorem DQ_continuous : ContinuousOn E.DQ disc :=
  E.DQ_differentiable.continuousOn

end

/-- An operator identity that avoids any basis assumption or series expansion. -/
theorem DQ_back {a : ℂ} (ha : a ∈ disc) (x : X) :
    E.B (x + a • E.DQ a x) = E.DQ a x := by
  have h : E.DQ a x - a • E.B (E.DQ a x) = E.B x :=
    DFunLike.congr_fun (E.DQ_mul ha) x
  rw [map_add, map_smul, ← h, sub_add_cancel]

theorem DQ_eq {a : ℂ} (ha : a ∈ disc) (x : X) {z : ℂ} (hz : z ∈ disc) :
    (z - a) * E.ev z (E.DQ a x) = E.ev z x - E.ev a x := by
  have h (w : ℂ) (hw : w ∈ disc) := E.back (x + a • E.DQ a x) w hw
  simp only [E.DQ_back ha, map_add, map_smul, smul_eq_mul] at h
  linear_combination h z hz - h a ha

theorem DQ_apply {a : ℂ} (ha : a ∈ disc) (x : X) {z : ℂ} (hz : z ∈ disc) (hne : z ≠ a) :
    E.ev z (E.DQ a x) = (E.ev z x - E.ev a x) / (z - a) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
  exact E.DQ_eq ha x hz

/-- The removable value follows by continuity of the quotient in its spatial variable. -/
theorem DQ_deriv {a : ℂ} (ha : a ∈ disc) (x : X) :
    E.ev a (E.DQ a x) = deriv (fun z => E.ev z x) a := by
  have h : HasDerivAt (fun z => E.ev z x) (E.ev a (E.DQ a x)) a := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine ((E.analytic (E.DQ a x) a ha).continuousAt.continuousWithinAt
      (s := {a}ᶜ)).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_disc.mem_nhds ha),
      self_mem_nhdsWithin] with z hz hne
    rw [slope_def_field]
    exact E.DQ_apply ha x hz hne
  exact h.deriv.symm

theorem DQ_quotient {a : ℂ} (ha : a ∈ disc) {x : X} (hx : E.ev a x = 0) :
    QuotientAt E a x (E.DQ a x) := by
  refine ⟨fun z hz hne => ?_, E.DQ_deriv ha x⟩
  rw [E.DQ_apply ha x hz hne, hx, sub_zero]

/-- A puncture does not affect separation of analytic functions. -/
private theorem eq_of_eval_off {a : ℂ} (ha : a ∈ disc) {x y : X}
    (h : ∀ z ∈ disc, z ≠ a → E.ev z x = E.ev z y) : x = y := by
  apply sub_eq_zero.mp
  apply E.separates
  intro z hz
  rw [map_sub, sub_eq_zero]
  by_cases hze : z = a
  · subst z
    have hu : (fun w => E.ev w x) =ᶠ[𝓝[≠] a] fun w => E.ev w y := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_disc.mem_nhds ha),
        self_mem_nhdsWithin] with w hw hne
      exact h w hw hne
    exact tendsto_nhds_unique
      (((E.analytic x a ha).continuousAt.continuousWithinAt (s := {a}ᶜ)).congr' hu)
      ((E.analytic y a ha).continuousAt.continuousWithinAt (s := {a}ᶜ))
  · exact h z hz hze

theorem DQ_left {a : ℂ} (ha : a ∈ disc) (x : X) :
    E.DQ a (E.S x - a • x) = x := by
  apply E.eq_of_eval_off ha
  intro z hz hne
  rw [E.DQ_apply ha _ hz hne, div_eq_iff (sub_ne_zero.mpr hne)]
  simp only [map_sub, map_smul, smul_eq_mul, E.shift x z hz, E.shift x a ha]
  ring

theorem DQ_shift {a : ℂ} (ha : a ∈ disc) (x : X) :
    E.DQ a (E.S x) = x + a • E.DQ a x := by
  have h := E.DQ_left ha x
  rwa [map_sub, map_smul, sub_eq_iff_eq_add] at h

/-- The algebraic relation also forces vanishing at `a`. -/
theorem quotient_iff_shift {a : ℂ} (ha : a ∈ disc) {x y : X} :
    QuotientAt E a x y ↔ E.S y - a • y = x := by
  constructor
  · intro h
    apply E.eq_of_eval_off ha
    intro z hz hne
    rw [map_sub, map_smul, smul_eq_mul, E.shift y z hz, ← sub_mul, mul_comm]
    exact (eq_div_iff (sub_ne_zero.mpr hne)).mp (h.1 z hz hne)
  · rintro rfl
    have h : E.ev a (E.S y - a • y) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, E.shift y a ha, sub_self]
    simpa only [E.DQ_left ha] using E.DQ_quotient ha h

theorem quotient_iff_eq {a : ℂ} (ha : a ∈ disc) {x y : X} (hx : E.ev a x = 0) :
    QuotientAt E a x y ↔ y = E.DQ a x := by
  constructor
  · intro h
    rw [← (E.quotient_iff_shift ha).mp h, E.DQ_left ha]
  · rintro rfl
    exact E.DQ_quotient ha hx

end Model
end Esterle
