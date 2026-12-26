/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Cyclic
public import Esterle.Hurwitz
public import Esterle.Tangent
public import Esterle.Variational

/-! A variational argument for normalized zero-free functions. -/
@[expose] public section
noncomputable section
open Filter Topology

namespace Esterle

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bound on the slope of a convex distance along one small step holds
at the endpoint of the segment. The step may depend on the direction. -/
private theorem slope_extension {v g h : X} {t : ℝ} (ht : 0 < t) (hle : t ≤ 1)
    (hs : ‖v - g‖ ≤ ‖v + (t:ℂ) • h - g‖ + (1/2:ℝ) * ‖v + (t:ℂ) • h - v‖) :
    ‖v - g‖ ≤ ‖v + h - g‖ + (1/2:ℝ) * ‖h‖ := by
  have eq : v + (t:ℂ) • h - g =
      ((1-t:ℝ):ℂ) • (v-g) + (t:ℂ) • (v+h-g) := by
    push_cast
    module
  have hu : ‖v + (t:ℂ) • h - g‖ ≤ (1-t)*‖v-g‖ + t*‖v+h-g‖ := by
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hle), Real.norm_of_nonneg ht.le]
  rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hs
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith

namespace Forward
variable (E : Forward X) (a : ℂ)

/-- The normalization prevents the identically zero function from being a limit. -/
def normalized (a : ℂ) : Set X :=
  {x | E.ev a x = 1 ∧ ∀ a ∈ disc, E.ev a x ≠ 0}

theorem normalized_closed : IsClosed (E.normalized a) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨u,hu,hux⟩ := mem_closure_iff_seq_limit.mp hx
  have h0 : E.ev a x = 1 := tendsto_nhds_unique
    (((E.ev a).continuous.tendsto x).comp hux)
    (tendsto_const_nhds.congr (fun n => (hu n).1.symm))
  have hx0 : x ≠ 0 := by
    intro hh
    simp [hh] at h0
  refine ⟨h0, ?_⟩
  intro a ha he
  obtain ⟨b,_,hb⟩ := E.approx_zeros hx0 ha he hux
  obtain ⟨n,hn,hz⟩ := hb.exists
  exact (hu n).2 _ hn hz

/-- Bound the norm distance on the full affine slice of the closed orbit,
by subtracting the value at the base point before passing to the closure. -/
theorem closed_orbit_slope {g v : X} (hv : v ∈ E.normalized a)
    (hmin : ∀ w ∈ E.normalized a, ‖v - g‖ ≤ ‖w - g‖ + (1/2:ℝ) * ‖w - v‖)
    {u : X} (hu : u ∈ (E.orbit v).topologicalClosure) (hu0 : E.ev a u = 1) :
    ‖v - g‖ ≤ ‖u - g‖ + (1/2:ℝ) * ‖u - v‖ := by
  let H : X → X := fun y => y - E.ev a y • v
  have hH : Continuous H := by unfold H; fun_prop
  let A := {y : X | ‖v-g‖ ≤ ‖v + H y - g‖ + (1/2:ℝ) * ‖H y‖}
  have hA : IsClosed A := isClosed_le continuous_const (by fun_prop)
  have hs : (E.orbit v : Set X) ⊆ A := by
    intro y hy
    have hm : H y ∈ E.orbit v :=
      (E.orbit v).sub_mem hy ((E.orbit v).smul_mem _ (E.self_mem_orbit v))
    have h0 : E.ev a (H y) = 0 := by
      simp [H, hv.1]
    obtain ⟨t,ht,ht',ht0,htz⟩ := E.orbit_tangent hv.1 hv.2 hm h0
    exact slope_extension ht ht' (hmin _ ⟨ht0,htz⟩)
  have h : u ∈ A := closure_minimal hs hA hu
  change ‖v-g‖ ≤ ‖v + H u - g‖ + (1/2:ℝ) * ‖H u‖ at h
  dsimp [H] at h
  rwa [hu0, one_smul, add_sub_cancel] at h

variable [CompleteSpace X]

/-- Quantitative separation on the affine slice of the orbit. -/
theorem separate (hn : (E.normalized a).Nonempty) (g : X) :
    ∃ v ∈ E.normalized a, ∀ u ∈ (E.orbit v).topologicalClosure, E.ev a u = 1 →
      ‖v - g‖ ≤ 3 * ‖u - g‖ := by
  obtain ⟨v,hv,hmin⟩ := variational_point (E.normalized_closed a) hn g
  refine ⟨v, hv, fun u hu hu0 => ?_⟩
  have h := E.closed_orbit_slope a hv hmin hu hu0
  have ht : ‖u - v‖ ≤ ‖u - g‖ + ‖g - v‖ := by
    simpa only [dist_eq_norm] using dist_triangle u g v
  rw [norm_sub_rev g v] at ht
  linarith

theorem excludes_normalized_zero (hn : (E.normalized a).Nonempty)
    {g : X} (hg : E.ev a g = 1) (hz : ∃ b ∈ disc, E.ev b g = 0) :
    ∃ v ∈ E.normalized a, g ∉ (E.orbit v).topologicalClosure := by
  obtain ⟨v,hv,hsep⟩ := E.separate a hn g
  refine ⟨v, hv, fun hmem => ?_⟩
  obtain ⟨b,hb,hb0⟩ := hz
  have hne : v ≠ g := fun e => hv.2 b hb (e.symm ▸ hb0)
  have h := hsep g hmem hg
  rw [sub_self, norm_zero, mul_zero] at h
  exact (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).not_ge h

/-- The intersection of the closed polynomial orbits of zero-free functions
is zero whenever there is at least one such function. -/
theorem avoids (hw : ∃ w : X, ∀ z ∈ disc, E.ev z w ≠ 0) {f : X} (hf : f ≠ 0) :
    ∃ v : X, (∀ z ∈ disc, E.ev z v ≠ 0) ∧ f ∉ (E.orbit v).topologicalClosure := by
  obtain ⟨a,ha,hfa⟩ : ∃ a ∈ disc, E.ev a f ≠ 0 := by
    by_contra! h
    exact hf (E.separates f h)
  obtain ⟨b,hb,hab⟩ : ∃ b ∈ disc, a ≠ b := by
    by_cases h : a = 0
    · exact ⟨1/2, by norm_num [mem_disc, norm_div], by norm_num [h]⟩
    · exact ⟨0, zero_mem_disc, h⟩
  obtain ⟨w,hw⟩ := hw
  have hn : (E.normalized a).Nonempty := by
    refine ⟨(E.ev a w)⁻¹ • w, ?_, ?_⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hw a ha)]
    intro z hz
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (hw a ha)) (hw z hz)
  let c := ((a-b) * E.ev a f)⁻¹
  let g := c • (E.S f - b • f)
  have eg (z : ℂ) (hz : z ∈ disc) : E.ev z g = c * ((z-b) * E.ev z f) := by
    simp only [g, map_smul, smul_eq_mul, map_sub, E.shift _ _ hz, sub_mul]
  have hg : E.ev a g = 1 := by
    rw [eg _ ha]
    exact inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hab) hfa)
  have hg' : E.ev b g = 0 := by rw [eg _ hb, sub_self, zero_mul, mul_zero]
  obtain ⟨v,hv,hng⟩ := E.excludes_normalized_zero a hn hg ⟨b,hb,hg'⟩
  refine ⟨v,hv.2,fun hm => hng ?_⟩
  let M := (E.orbit v).topologicalClosure
  have hs : Set.MapsTo E.S (E.orbit v : Set X) (E.orbit v : Set X) := by
    have h : E.orbit v ≤ (E.orbit v).comap E.S.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n,rfl⟩
      change E.S (E.mono v n) ∈ E.orbit v
      apply Submodule.subset_span
      refine ⟨n+1, ?_⟩
      unfold mono
      rw [pow_succ']
      rfl
    exact fun _ hx => h hx
  exact M.smul_mem c (M.sub_mem (hs.closure E.S.continuous hm) (M.smul_mem b hm))

end Forward

namespace Model
variable (E : Model X) [CompleteSpace X] [Nontrivial X]

theorem excludes_normalized_zero {g : X} (hg : E.ev 0 g = 1)
    (hz : ∃ a ∈ disc, E.ev a g = 0) :
    ∃ v ∈ E.forward.normalized 0, g ∉ (E.orbit v).topologicalClosure := by
  obtain ⟨e,he⟩ := E.exists_one
  exact E.forward.excludes_normalized_zero 0
    ⟨e, he _ zero_mem_disc, fun _ ha => (he _ ha).trans_ne one_ne_zero⟩ hg hz

theorem solution_avoiding {f : X} (hf : f ≠ 0) :
    ∃ v : X, (∀ z ∈ disc, E.ev z v ≠ 0) ∧ f ∉ (E.orbit v).topologicalClosure ∧
      Solution E (E.orbit v).topologicalClosure := by
  obtain ⟨e,he⟩ := E.exists_one
  obtain ⟨v,hv,ha⟩ := E.forward.avoids ⟨e,fun _ hz => (he _ hz).trans_ne one_ne_zero⟩ hf
  refine ⟨v,hv,ha,E.solution_of_noncyclic hv (fun h => ha ?_)⟩
  change f ∈ (E.orbit v).topologicalClosure
  rw [h]
  exact Submodule.mem_top

/-- A normalized zero-free vector with a proper norm-closed polynomial orbit. -/
theorem exists_zeroFree_noncyclic :
    ∃ v : X, E.ev 0 v = 1 ∧ (∀ z ∈ disc, E.ev z v ≠ 0) ∧
      (E.orbit v).topologicalClosure ≠ ⊤ := by
  obtain ⟨e,he⟩ := E.exists_one
  let g : X := e - (2:ℂ) • E.S e
  have h0 : E.ev 0 g = 1 := by
    simp [g, E.shift _ _ zero_mem_disc, he _ zero_mem_disc]
  have ha : (1/2:ℂ) ∈ disc := by norm_num [mem_disc, norm_div]
  have hz : E.ev (1/2:ℂ) g = 0 := by
    rw [show g = e - (2:ℂ) • E.S e from rfl, map_sub, map_smul,
      E.shift _ _ ha, he _ ha, smul_eq_mul]
    norm_num
  obtain ⟨v,hv,hnot⟩ := E.excludes_normalized_zero h0 ⟨_,ha,hz⟩
  exact ⟨v,hv.1,hv.2,fun h => hnot (by rw [h]; exact Submodule.mem_top)⟩

/-- Esterle's existence question for every admissible Banach space. -/
theorem hasSolution : HasSolution E := by
  obtain ⟨v,_,hz,hne⟩ := E.exists_zeroFree_noncyclic
  exact ⟨_, E.solution_of_noncyclic hz hne⟩

end Model

universe u

/-- The original universally quantified problem, with no additional premises. -/
theorem solved : Problem.{u} := by
  intro X _ _ _ _ E
  exact E.hasSolution

end Esterle
