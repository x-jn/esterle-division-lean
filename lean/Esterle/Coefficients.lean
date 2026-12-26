/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Basic

/-! Evaluation, constants and Taylor coefficients in the analytic model. -/

@[expose] public section
noncomputable section
open Filter Topology

namespace Esterle
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace Model
variable (E : Model X)

/-- Equality on the punctured disc detects equality in the Banach space. -/
theorem eq_of_ev_eq_off_zero {x y : X}
    (h : ∀ z ∈ disc, z ≠ 0 → E.ev z x = E.ev z y) : x = y := by
  have h' : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), E.ev z x = E.ev z y := by
    apply Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (isOpen_disc.mem_nhds zero_mem_disc),
      self_mem_nhdsWithin] with z hz hne
    exact h z hz hne
  have he := (E.analytic x).eqOn_of_preconnected_of_frequently_eq (E.analytic y)
    convex_disc.isPreconnected zero_mem_disc h'
  apply sub_eq_zero.mp
  refine E.separates _ fun z hz => ?_
  rw [map_sub, sub_eq_zero]
  exact he hz

theorem B_S (x : X) : E.B (E.S x) = x := by
  apply E.eq_of_ev_eq_off_zero
  intro z hz hne
  apply mul_left_cancel₀ hne
  rw [E.back _ _ hz, E.shift _ _ hz, E.shift _ _ zero_mem_disc, zero_mul, sub_zero]

theorem ev_mono (x : X) (n : ℕ) {z : ℂ} (hz : z ∈ disc) :
    E.ev z (E.mono x n) = z ^ n * E.ev z x := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    have hm : E.mono x (n+1) = E.S (E.mono x n) := by
      unfold mono
      rw [pow_succ']
      rfl
    rw [hm, E.shift _ _ hz, ih, pow_succ', mul_assoc]

/-- Evaluation at zero after applying the resolvent recovers evaluation in the disc. -/
theorem ev_zero_resolvent (x : X) {z : ℂ} (hz : z ∈ disc) :
    E.ev 0 (Ring.inverse (1 - z • E.B) x) = E.ev z x := by
  have hu : IsUnit (1 - z • E.B) := by
    apply isUnit_one_sub_smul_of_lt_inv_spectralRadius
    rw [E.radiusB, inv_one, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact mem_disc.mp hz
  let y := Ring.inverse (1 - z • E.B) x
  have h : y - z • E.B y = x := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) x
  have hev := congrArg (E.ev z) h
  rw [map_sub, map_smul, smul_eq_mul, E.back _ _ hz, sub_sub_cancel] at hev
  exact hev

/-- The constant function is obtained from the defect of the two shifts. -/
theorem exists_one [Nontrivial X] : ∃ e, E.IsOne e := by
  obtain ⟨x, hx⟩ : ∃ x, E.ev 0 x ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    refine hx (E.separates _ fun z hz => ?_)
    rw [← E.ev_zero_resolvent _ hz, h]
  refine ⟨(E.ev 0 x)⁻¹ • (x - E.S (E.B x)), fun z hz => ?_⟩
  rw [map_smul, smul_eq_mul, map_sub, E.shift _ _ hz, E.back _ _ hz, sub_sub_cancel,
    inv_mul_cancel₀ hx]

theorem B_one {e : X} (he : E.IsOne e) : E.B e = 0 := by
  apply E.eq_of_ev_eq_off_zero
  intro z hz hne
  apply mul_left_cancel₀ hne
  rw [E.back _ _ hz, he z hz, he 0 zero_mem_disc, sub_self, map_zero, mul_zero]

@[simp] theorem coeff_zero (x : X) : E.coeff 0 x = E.ev 0 x := by
  unfold coeff
  rw [pow_zero]
  rfl

theorem coeff_succ (x : X) (n : ℕ) : E.coeff (n+1) x = E.coeff n (E.B x) := by
  unfold coeff
  rw [pow_succ]
  rfl

@[simp] theorem coeff_succ_S (x : X) (n : ℕ) : E.coeff (n+1) (E.S x) = E.coeff n x := by
  rw [E.coeff_succ, E.B_S]

theorem coeff_mono {e : X} (he : E.IsOne e) (m n : ℕ) :
    E.coeff m (E.mono e n) = if n = m then 1 else 0 := by
  induction m generalizing n with
  | zero =>
    rw [E.coeff_zero, E.ev_mono _ _ zero_mem_disc, he _ zero_mem_disc]
    cases n <;> simp
  | succ m ih =>
    cases n with
    | zero =>
      have hm : E.mono e 0 = e := by unfold mono; rw [pow_zero]; rfl
      simp [hm, E.coeff_succ, E.B_one he]
    | succ n =>
      have hm : E.mono e (n+1) = E.S (E.mono e n) := by unfold mono; rw [pow_succ']; rfl
      rw [hm, E.coeff_succ_S, ih]
      simp


/-- Each polynomial multiple belongs to the span of the shift orbit. -/
theorem exists_poly_mul (g : X) (p : Polynomial ℂ) :
    ∃ x ∈ E.orbit g, ∀ z ∈ disc, E.ev z x = p.eval z * E.ev z g := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, hx, hx'⟩ := hp
    obtain ⟨y, hy, hy'⟩ := hq
    refine ⟨x + y, (E.orbit g).add_mem hx hy, fun z hz => ?_⟩
    rw [map_add, hx' z hz, hy' z hz, Polynomial.eval_add, add_mul]
  | monomial n a =>
    have hm : E.mono g n ∈ E.orbit g := Submodule.subset_span ⟨n, rfl⟩
    refine ⟨a • E.mono g n, (E.orbit g).smul_mem a hm, fun z hz => ?_⟩
    rw [map_smul, smul_eq_mul, E.ev_mono g n hz, Polynomial.eval_monomial, mul_assoc]

/-- The algebraic orbit, including its zeroth iterate, consists exactly of
the polynomial multiples of the generator on the open disc. -/
theorem mem_orbit_iff_poly_mul (g x : X) :
    x ∈ E.orbit g ↔ ∃ p : Polynomial ℂ, ∀ z ∈ disc, E.ev z x = p.eval z * E.ev z g := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      refine ⟨Polynomial.X ^ n, fun z hz => ?_⟩
      rw [E.ev_mono _ _ hz, Polynomial.eval_pow, Polynomial.eval_X]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      refine ⟨p + q, fun z hz => ?_⟩
      rw [map_add, hp z hz, hq z hz, Polynomial.eval_add, add_mul]
    | smul c x _ hx =>
      obtain ⟨p, hp⟩ := hx
      refine ⟨Polynomial.C c * p, fun z hz => ?_⟩
      rw [map_smul, smul_eq_mul, hp z hz, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
  · rintro ⟨p, hp⟩
    obtain ⟨y, hy, hy'⟩ := E.exists_poly_mul g p
    have he : x = y := by
      apply E.eq_of_ev_eq_off_zero
      exact fun z hz _ => (hp z hz).trans (hy' z hz).symm
    exact he.symm ▸ hy

theorem exists_polynomial {e : X} (he : E.IsOne e) (p : Polynomial ℂ) :
    ∃ x ∈ E.orbit e, ∀ z ∈ disc, E.ev z x = p.eval z := by
  obtain ⟨x, hx, h⟩ := E.exists_poly_mul e p
  refine ⟨x, hx, fun z hz => ?_⟩
  rw [h z hz, he z hz, mul_one]

variable [CompleteSpace X]

theorem summable_norm_smul_B_pow {z : ℂ} (hz : z ∈ disc) :
    Summable (fun n : ℕ => ‖(z • E.B) ^ n‖) := by
  have hB := E.radiusB
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_eq_one] at hB
  have h : gelfandRadius (z • E.B) < 1 := by
    rw [gelfandRadius_smul, hB, mul_one]
    exact mem_disc.mp hz
  obtain ⟨r, hr, hr'⟩ := exists_between h
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt _ hr
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hC
    ((summable_geometric_of_lt_one ((gelfandRadius_nonneg _).trans hr.le) hr').mul_left C)

theorem summable_smul_B_pow {z : ℂ} (hz : z ∈ disc) :
    Summable (fun n : ℕ => (z • E.B) ^ n) :=
  (E.summable_norm_smul_B_pow hz).of_norm

theorem hasSum_smul_B_pow {z : ℂ} (hz : z ∈ disc) :
    HasSum (fun n : ℕ => (z • E.B) ^ n) (Ring.inverse (1 - z • E.B)) := by
  have hs := E.summable_smul_B_pow hz
  let u : (X →L[ℂ] X)ˣ :=
    ⟨1 - z • E.B, ∑' n : ℕ, (z • E.B) ^ n, hs.one_sub_mul_tsum_pow, hs.tsum_pow_mul_one_sub⟩
  change HasSum _ (Ring.inverse (u : X →L[ℂ] X))
  rw [Ring.inverse_unit]
  exact hs.hasSum

/-- Scalar convergence of the Taylor expansion at each point. No assertion about
norm convergence of the monomial expansion in the ambient space is needed. -/
theorem coeff_hasSum (x : X) {z : ℂ} (hz : z ∈ disc) :
    HasSum (fun n : ℕ => z ^ n * E.coeff n x) (E.ev z x) := by
  have h := (E.ev 0).hasSum ((ContinuousLinearMap.apply ℂ X x).hasSum (E.hasSum_smul_B_pow hz))
  rw [← E.ev_zero_resolvent x hz]
  refine h.congr_fun fun n => ?_
  rw [smul_pow]
  change _ = E.ev 0 (z ^ n • (E.B ^ n) x)
  rw [map_smul, smul_eq_mul]
  rfl

theorem coeff_ext {x y : X} (h : ∀ n, E.coeff n x = E.coeff n y) : x = y := by
  apply sub_eq_zero.mp
  refine E.separates _ fun z hz => ?_
  rw [map_sub, sub_eq_zero]
  exact (E.coeff_hasSum x hz).unique ((E.coeff_hasSum y hz).congr_fun fun n => by rw [h n])

end Model
end Esterle
