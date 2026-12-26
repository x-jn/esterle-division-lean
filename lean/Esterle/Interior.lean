/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Commutant

/-! At a relative interior point of the normalized zero-free set, division
by this point is uniformly bounded on its closed commutant orbit. This
allows one to separate entire orbits by boundary zeros of the ratios. -/

@[expose] public section
noncomputable section

open Filter Topology
namespace Esterle.Model

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (E : Model X)

/-- Removing the affine normalization by continuity gives a ball consisting
of zero-free vectors, relative to the linear space of the closed orbit. -/
theorem interior_unnormalized {u : X} (hu : u ∈ E.forward.normalized 0)
    {ρ : ℝ} (hp : 0 < ρ) (hi : ∀ y ∈ E.commOrbit u, E.ev 0 y = 1 →
      dist y u < ρ → y ∈ E.forward.normalized 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ E.commOrbit u, dist y u < δ → ∀ z ∈ disc, E.ev z y ≠ 0 := by
  have hu0 : E.ev 0 u = 1 := hu.1
  have hne : E.ev 0 u ≠ 0 := hu0 ▸ one_ne_zero
  have hc : ContinuousAt (fun x : X => (E.ev 0 x)⁻¹ • x) u :=
    ((E.ev 0).continuous.continuousAt.inv₀ hne).smul continuousAt_id
  have hn : ∀ᶠ x in 𝓝 u, dist ((E.ev 0 x)⁻¹ • x) u < ρ := by
    apply (hc.dist continuousAt_const).eventually (gt_mem_nhds _)
    simpa [hu0] using hp
  have hn' := hn.and ((E.ev 0).continuous.continuousAt.eventually_ne hne)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hn'
  refine ⟨δ, hδ, ?_⟩
  intro y hy hdy z hz hzy
  obtain ⟨h₁, h₂⟩ := hd hdy
  have h := hi _ ((E.commOrbit u).smul_mem (E.ev 0 y)⁻¹ hy)
    (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h₂]) h₁
  apply h.2 z hz
  change E.ev z ((E.ev 0 y)⁻¹ • y) = 0
  rw [map_smul, hzy, smul_zero]

/-- A uniform estimate in the open disc for every member of the closed
orbit. The same positive constant works for all vectors and points. -/
theorem interior_ratio {u : X} (hu : u ∈ E.forward.normalized 0)
    {ρ : ℝ} (hp : 0 < ρ) (hi : ∀ y ∈ E.commOrbit u, E.ev 0 y = 1 →
      dist y u < ρ → y ∈ E.forward.normalized 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E.commOrbit u, ∀ z ∈ disc,
      δ * ‖E.ev z x‖ ≤ ‖x‖ * ‖E.ev z u‖ := by
  obtain ⟨δ, hδ, hd⟩ := E.interior_unnormalized hu hp hi
  refine ⟨δ, hδ, ?_⟩
  intro x hx z hz
  by_cases h : E.ev z x = 0
  · rw [h, norm_zero, mul_zero]
    positivity
  by_contra! hn
  let c := E.ev z u / E.ev z x
  have hnear : dist (u - c • x) u < δ := by
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      show c = E.ev z u / E.ev z x from rfl, norm_div, div_mul_eq_mul_div,
      div_lt_iff₀ (norm_pos_iff.mpr h), mul_comm ‖E.ev z u‖]
    exact hn
  apply hd _ ((E.commOrbit u).sub_mem (E.self_mem_commOrbit u)
    ((E.commOrbit u).smul_mem c hx)) hnear z hz
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

/-- A zero of a continuous ratio at a boundary point is inherited by
continuous ratios in its closed commutant orbit. Only the ratios are
evaluated on the circle, never the original vectors. -/
theorem interior_boundary_zero {u : X} (hu : u ∈ E.forward.normalized 0)
    {ρ : ℝ} (hp : 0 < ρ) (hi : ∀ y ∈ E.commOrbit u, E.ev 0 y = 1 →
      dist y u < ρ → y ∈ E.forward.normalized 0)
    {v w : X} (hv : v ∈ E.commOrbit u) (hw : w ∈ E.commOrbit v)
    {p q : ℂ → ℂ} (hpc : Continuous p) (hqc : Continuous q)
    (hpw : ∀ z ∈ disc, E.ev z w = p z * E.ev z u)
    (hqv : ∀ z ∈ disc, E.ev z v = q z * E.ev z u)
    {b : ℂ} (hb : ‖b‖ = 1) (hq : q b = 0) : p b = 0 := by
  obtain ⟨δ, hδ, hd⟩ := E.interior_ratio hu hp hi
  by_contra hpb
  have hε := mul_pos hδ (norm_pos_iff.mpr hpb)
  change w ∈ closure (E.commSpan v : Set X) at hw
  obtain ⟨_, ⟨T, hT, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hw _ hε
  rw [dist_eq_norm] at hdist
  have hw' : w ∈ E.commOrbit u := E.commOrbit_le (E.commOrbit_good hu.2) hv hw
  have hd' := hd _ ((E.commOrbit u).sub_mem hw' (E.commOrbit_hyper u T hT v hv))
  let A := {z : ℂ | δ * ‖p z‖ ≤ ‖w - T v‖ + δ * ‖T‖ * ‖q z‖}
  have hc : IsClosed A := isClosed_le (continuous_const.mul hpc.norm)
    (continuous_const.add (continuous_const.mul hqc.norm))
  have hs : disc ⊆ A := by
    intro z hz
    have hz1 := hd' z hz
    have hz2 := E.dom_of_comm hT v hz
    rw [hqv z hz, norm_mul] at hz2
    have htri : ‖p z‖ * ‖E.ev z u‖ ≤ ‖E.ev z (w - T v)‖ + ‖E.ev z (T v)‖ := by
      rw [← norm_mul, ← hpw z hz, map_sub]
      exact norm_le_norm_sub_add _ _
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (show E.ev z u ≠ 0 from hu.2 z hz))).mp
    change δ * ‖p z‖ * ‖E.ev z u‖ ≤ (‖w - T v‖ + δ * ‖T‖ * ‖q z‖) * ‖E.ev z u‖
    linarith only [mul_le_mul_of_nonneg_left htri hδ.le, hz1,
      mul_le_mul_of_nonneg_left hz2 hδ.le]
  have hb' : b ∈ closure disc := by
    rw [disc, closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right, hb]
  have hfin : δ * ‖p b‖ ≤ ‖w - T v‖ + δ * ‖T‖ * ‖q b‖ := closure_minimal hs hc hb'
  rw [hq, norm_zero, mul_zero, add_zero] at hfin
  exact hdist.not_ge hfin

/-- There is a continuously embedded Cantor set on the unit circle. -/
theorem cantor_unit_circle :
    ∃ b : (ℕ → Bool) → ℂ, Continuous b ∧ Function.Injective b ∧ ∀ α, ‖b α‖ = 1 := by
  have hn : (Metric.sphere (0 : ℂ) 1).Nontrivial :=
    ⟨1, by simp, -1, by simp, by norm_num⟩
  have hc : Perfect (Metric.sphere (0 : ℂ) 1) :=
    ⟨Metric.isClosed_sphere, (isPreconnected_sphere (by simp) _ _).preperfect_of_nontrivial hn⟩
  obtain ⟨b, hb, hbc, hbi⟩ := hc.exists_nat_bool_injection hn.nonempty
  exact ⟨b, hbc, hbi, fun α => by simpa using hb (Set.mem_range_self α)⟩

/-- The relative interior alternative gives a continuous Cantor family of
normalized zero-free vectors, none in another's closed commutant orbit. -/
theorem interior_antichain {u : X} (hu : u ∈ E.forward.normalized 0)
    {ρ : ℝ} (hp : 0 < ρ) (hi : ∀ y ∈ E.commOrbit u, E.ev 0 y = 1 →
      dist y u < ρ → y ∈ E.forward.normalized 0) :
    ∃ v : (ℕ → Bool) → X, Continuous v ∧
      (∀ α, v α ∈ E.commOrbit u ∧ v α ∈ E.forward.normalized 0) ∧
      ∀ α β, α ≠ β → v α ∉ E.commOrbit (v β) := by
  obtain ⟨b, hc, hinj, hb⟩ := cantor_unit_circle
  let v := fun α => u - b α • E.S u
  have hv (α) : v α ∈ E.commOrbit u :=
    (E.commOrbit u).sub_mem (E.self_mem_commOrbit u)
      ((E.commOrbit u).smul_mem _ (E.commOrbit_hyper u E.S rfl u (E.self_mem_commOrbit u)))
  have hev (α) (z : ℂ) (hz : z ∈ disc) :
      E.ev z (v α) = (1 - b α * z) * E.ev z u := by
    unfold v
    rw [map_sub, map_smul, smul_eq_mul, E.shift u z hz]
    ring
  refine ⟨v, continuous_const.sub (hc.smul continuous_const), ?_, ?_⟩
  · intro α
    refine ⟨hv α, ?_, ?_⟩
    · change E.ev 0 (v α) = 1
      rw [hev α 0 zero_mem_disc, mul_zero, sub_zero, one_mul]
      exact hu.1
    · intro z hz
      change E.ev z (v α) ≠ 0
      rw [hev α z hz]
      refine mul_ne_zero (sub_ne_zero.mpr ?_) (hu.2 z hz)
      have hlt : ‖b α * z‖ < 1 := by rw [norm_mul, hb, one_mul]; exact mem_disc.mp hz
      exact fun he => hlt.ne (by rw [← he, norm_one])
  · intro α β hne hw
    have hb0 : b β ≠ 0 := norm_pos_iff.mp (by rw [hb]; exact zero_lt_one)
    have hbad := E.interior_boundary_zero hu hp hi (hv β) hw
      (p := fun z => 1 - b α * z) (q := fun z => 1 - b β * z)
      (by fun_prop) (by fun_prop) (hev α) (hev β)
      (b := (b β)⁻¹) (by rw [norm_inv, hb, inv_one]) (by simp [hb0])
    change 1 - b α * (b β)⁻¹ = 0 at hbad
    apply hne
    apply hinj
    exact (div_eq_one_iff_eq hb0).mp (by rw [div_eq_mul_inv]; exact (sub_eq_zero.mp hbad).symm)

end Esterle.Model
