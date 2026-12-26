/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Forward

/-!
# Approximation of an isolated zero

On a small closed disc isolate the zero of the limiting function. For every
approximant take a point where its modulus attains the minimum on that disc.
These points converge to the isolated zero and are therefore eventually interior.
The minimum modulus principle then makes them zeros, since the approximants
eventually take two different values.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric

namespace Esterle
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace Forward
variable (E : Forward X)

/-- The zero of a nonzero vector is isolated inside a closed disc. -/
private theorem isolating_ball {x : X} (hx : x ≠ 0) {a : ℂ} (ha : a ∈ disc) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ disc ∧
      ∀ z ∈ closedBall a r, z ≠ a → E.ev z x ≠ 0 := by
  have hi : ∀ᶠ z in 𝓝[≠] a, E.ev z x ≠ 0 := by
    refine ((E.analytic x a ha).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
    intro h
    have hz := (E.analytic x).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      convex_disc.isPreconnected ha h
    exact hx (E.separates x (fun _ hw => hz hw))
  have hs : ∀ᶠ z in 𝓝 a, z ∈ disc := isOpen_disc.mem_nhds ha
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hs.and (eventually_nhdsWithin_iff.mp hi))
  exact ⟨r, hr, fun _ hz => (h hz).1, fun _ hz => (h hz).2⟩

/-- A minimizer on the isolating disc must approach its unique zero. -/
private theorem tendsto_minimizer {x : X} {a : ℂ} (hxa : E.ev a x = 0)
    {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ disc) (ha : a ∈ K)
    (hi : ∀ z ∈ K, z ≠ a → E.ev z x ≠ 0)
    {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x))
    {b : ℕ → ℂ} (hb : ∀ n, b n ∈ K)
    (hm : ∀ n, IsMinOn (fun z => ‖E.ev z (u n)‖) K (b n)) :
    Tendsto b atTop (𝓝 a) := by
  obtain ⟨C, hC⟩ := E.compact_bound K hK hs
  have h₁ : Tendsto (fun n => ‖E.ev a (u n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, hxa, norm_zero] using
      (((E.ev a).continuous.tendsto x).comp hu).norm
  have h₂ : Tendsto (fun n => C * ‖u n - x‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul C
  have hlim : Tendsto (fun n => ‖E.ev (b n) x‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g := fun n => ‖E.ev a (u n)‖ + C * ‖u n - x‖) ?_ ?_
    · intro n
      have hle : ‖E.ev (b n) (u n)‖ ≤ ‖E.ev a (u n)‖ := hm n ha
      have hd := hC (b n) (hb n) (u n - x)
      rw [map_sub] at hd
      exact (norm_le_norm_add_norm_sub (E.ev (b n) (u n)) (E.ev (b n) x)).trans (add_le_add hle hd)
    · simpa only [zero_add] using h₁.add h₂
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hb) ?_
  intro z hz hcl
  obtain ⟨φ, hφ, hsub⟩ := hcl.tendsto_subseq
  have hcont := (E.analytic x z (hs hz)).continuousAt.norm.tendsto.comp hsub
  have heq : ‖E.ev z x‖ = 0 := tendsto_nhds_unique hcont (hlim.comp hφ.tendsto_atTop)
  exact by_contra fun hne => hi z hz hne (norm_eq_zero.mp heq)

/-- Every zero of the nonzero limit of a norm-convergent sequence is a limit
of zeros of its terms. The finitely many early terms need not have any zeros. -/
theorem approx_zeros {x : X} (hx : x ≠ 0) {a : ℂ} (ha : a ∈ disc)
    (hxa : E.ev a x = 0) {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ b : ℕ → ℂ, Tendsto b atTop (𝓝 a) ∧
      ∀ᶠ n in atTop, b n ∈ disc ∧ E.ev (b n) (u n) = 0 := by
  obtain ⟨r, hr, hs, hi⟩ := E.isolating_ball hx ha
  have hK := isCompact_closedBall a r
  have haK := mem_closedBall_self (x := a) hr.le
  choose b hb hm using fun n => hK.exists_isMinOn ⟨a, haK⟩
    (((E.analytic (u n)).continuousOn.mono hs).norm)
  have hba := E.tendsto_minimizer hxa hK hs haK hi hu hb hm
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ disc, E.ev w x ≠ 0 := by
    by_contra! h
    exact hx (E.separates x h)
  have hne : ∀ᶠ n in atTop, E.ev w (u n) - E.ev a (u n) ≠ 0 := by
    have h := (((E.ev w).continuous.tendsto x).comp hu).sub
      (((E.ev a).continuous.tendsto x).comp hu)
    exact h.eventually_ne (by simpa only [hxa, sub_zero] using hwx)
  refine ⟨b, hba, ?_⟩
  filter_upwards [hba.eventually (ball_mem_nhds a hr), hne] with n hn hdiff
  have hnD := hs (hb n)
  refine ⟨hnD, ?_⟩
  have hmin := (hm n).isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hn)
    ball_subset_closedBall)
  have hd : ∀ᶠ z in 𝓝 (b n), DifferentiableAt ℂ (fun y => E.ev y (u n)) z := by
    filter_upwards [isOpen_disc.mem_nhds hnD] with z hz
    exact (E.analytic (u n) z hz).differentiableAt
  refine (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm hd hmin).resolve_left ?_
  intro h
  have hc := (E.analytic (u n)).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := E.ev (b n) (u n))) convex_disc.isPreconnected hnD h
  exact hdiff (sub_eq_zero.mpr ((hc hw).trans (hc ha).symm))

end Forward
theorem Model.approx_zeros (E : Model X) {x : X} (hx : x ≠ 0) {a : ℂ} (ha : a ∈ disc)
    (hxa : E.ev a x = 0) {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ b : ℕ → ℂ, Tendsto b atTop (𝓝 a) ∧
      ∀ᶠ n in atTop, b n ∈ disc ∧ E.ev (b n) (u n) = 0 :=
  E.forward.approx_zeros hx ha hxa hu

end Esterle
