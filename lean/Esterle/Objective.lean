/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Commutant

/-! Convex descent on the normalized slice of a commutant orbit. -/

@[expose] public section
noncomputable section

namespace Esterle
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Convexity along the positive steps needed below. -/
def Segment (J : X → ℝ) : Prop :=
  ∀ x h : X, ∀ t : ℝ, 0 < t → t ≤ 1 →
    J (x + (t:ℂ) • h) ≤ (1-t) * J x + t * J (x+h)

theorem segment_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (P : X →L[ℂ] Y) (g : X) : Segment (fun x => ‖P (x-g)‖) := by
  intro x h t ht ht'
  have he : x + (t:ℂ) • h - g =
      ((1-t:ℝ):ℂ) • (x-g) + (t:ℂ) • (x+h-g) := by
    push_cast
    module
  simp only [he, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ht'), Real.norm_of_nonneg ht.le]

theorem segment_dist (g : X) : Segment (fun x => ‖x-g‖) :=
  segment_map (ContinuousLinearMap.id ℂ X) g

theorem Segment.add_mul {J L : X → ℝ} (hJ : Segment J) (hL : Segment L) {K : ℝ}
    (hK : 0 ≤ K) : Segment (fun x => J x + K * L x) := by
  intro x h t ht ht'
  dsimp only
  linarith [hJ x h t ht ht', mul_le_mul_of_nonneg_left (hL x h t ht ht') hK]

namespace Model
variable (E : Model X)

/-- A bound for each commuting multiplier suffices. The step is allowed
to depend on the direction and need not survive passage to the closure. -/
theorem comm_tangent {a : ℂ} {v h : X} (hv : v ∈ E.forward.normalized a)
    (hh : h ∈ E.commSpan v) (h0 : E.ev a h = 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v + (t:ℂ) • h ∈ E.forward.normalized a := by
  obtain ⟨T,hT,rfl⟩ := hh
  let t := (‖T‖ + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,inv_le_one_of_one_le₀ (le_add_of_nonneg_left (norm_nonneg _)),?_,?_⟩
  · change E.ev a _ = 1
    rw [map_add, map_smul, h0, smul_zero, add_zero]
    exact hv.1
  intro z hz
  have hb : t * ‖T‖ < 1 := by
    unfold t
    rw [inv_mul_eq_div, div_lt_one (by positivity)]
    exact lt_add_one _
  have hs : ‖E.ev z ((t:ℂ) • T v)‖ < ‖E.ev z v‖ := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (E.dom_of_comm hT v hz) ht.le).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (hv.2 z hz)) hb
  change E.ev z _ ≠ 0
  intro he
  rw [map_add] at he
  rw [eq_neg_of_add_eq_zero_right he, norm_neg] at hs
  exact lt_irrefl _ hs

variable [CompleteSpace X]

/-- Select in any closed hyperinvariant space containing a zero-free function.
The final estimate applies on the entire normalized affine orbit slice. -/
theorem select_orbit {A : Submodule ℂ X} (hA : E.Good A) {a : ℂ} {u : X}
    (hu : u ∈ A) (hu0 : u ∈ E.forward.normalized a)
    (J : X → ℝ) (hJ : Continuous J) (hn : ∀ y, 0 ≤ J y)
    (hc : Segment J) {c : ℝ} (hp : 0 < c) :
    ∃ v ∈ A, v ∈ E.forward.normalized a ∧ J v + c * ‖v-u‖ ≤ J u ∧
      ∀ y ∈ E.commOrbit v, E.ev a y = 1 → J v ≤ J y + c * ‖y-v‖ := by
  obtain ⟨v,⟨hv,hv0⟩,hd,hm⟩ := descend (hA.1.inter (E.forward.normalized_closed a))
    J hJ hn (u := u) ⟨hu,hu0⟩ hp
  refine ⟨v,hv,hv0,hd, fun y hy hy0 => ?_⟩
  let H : X → X := fun x => x - E.ev a x • v
  have hH : Continuous H := by unfold H; fun_prop
  let G := {x : X | J v ≤ J (v + H x) + c * ‖H x‖}
  have hG : IsClosed G := isClosed_le continuous_const (by fun_prop)
  have hs : (E.commSpan v : Set X) ⊆ G := by
    intro x hx
    have hmem : H x ∈ E.commSpan v :=
      (E.commSpan v).sub_mem hx ((E.commSpan v).smul_mem _ ⟨ContinuousLinearMap.id ℂ X,rfl,rfl⟩)
    have h0 : E.ev a (H x) = 0 := by
      have e : E.ev a v = 1 := hv0.1
      simp [H, e]
    obtain ⟨t,ht,ht',htv⟩ := E.comm_tangent hv0 hmem h0
    have ha : H x ∈ A := E.commOrbit_le hA hv ((E.commSpan v).le_topologicalClosure hmem)
    have h := hm _ ⟨A.add_mem hv (A.smul_mem (t:ℂ) ha), htv⟩
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le] at h
    change J v ≤ J (v + H x) + c * ‖H x‖
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith [hc v (H x) t ht ht']
  have h : y ∈ G := closure_minimal hs hG hy
  change J v ≤ J (v + H y) + c * ‖H y‖ at h
  dsimp [H] at h
  rwa [hy0, one_smul, add_sub_cancel] at h

end Model
end Esterle
