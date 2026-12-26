/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.CommDefs

/-! Pointwise action of the commutant and division in its closed orbits. -/

@[expose] public section
noncomputable section

namespace Esterle.Model

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (E : Model X)

/-- Each operator commuting with the shift preserves the kernel of every
point evaluation, since this kernel is the range of the shifted operator. -/
theorem ev_zero_of_comm {T : X →L[ℂ] X} (hT : T ∘L E.S = E.S ∘L T)
    {a : ℂ} (ha : a ∈ disc) {x : X} (hx : E.ev a x = 0) : E.ev a (T x) = 0 := by
  have ht : T (E.S (E.DQ a x)) = E.S (T (E.DQ a x)) := DFunLike.congr_fun hT _
  have h := congrArg T ((E.quotient_iff_shift ha).mp (E.DQ_quotient ha hx))
  rw [map_sub, map_smul, ht] at h
  rw [← h, map_sub, map_smul, smul_eq_mul, E.shift _ _ ha, sub_self]

/-- At any point where a test vector is nonzero, its image determines the
scalar by which the operator acts on the values of all vectors. -/
theorem ev_of_comm {T : X →L[ℂ] X} (hT : T ∘L E.S = E.S ∘L T)
    {a : ℂ} (ha : a ∈ disc) {v : X} (hv : E.ev a v ≠ 0) (x : X) :
    E.ev a (T x) = (E.ev a (T v) / E.ev a v) * E.ev a x := by
  have hz : E.ev a (x - (E.ev a x / E.ev a v) • v) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  have h := E.ev_zero_of_comm hT ha hz
  rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  rw [h]
  ring

/-- The multiplier bound follows by taking norms of the equality of
functionals at each point. -/
theorem dom_of_comm {T : X →L[ℂ] X} (hT : T ∘L E.S = E.S ∘L T)
    (x : X) {z : ℂ} (hz : z ∈ disc) : ‖E.ev z (T x)‖ ≤ ‖T‖ * ‖E.ev z x‖ := by
  by_cases hx : E.ev z x = 0
  · rw [E.ev_zero_of_comm hT hz hx, hx, norm_zero, mul_zero]
  let c := E.ev z (T x) / E.ev z x
  have he : (E.ev z).comp T = c • E.ev z := by
    apply ContinuousLinearMap.ext
    exact E.ev_of_comm hT hz hx
  have hne : E.ev z ≠ 0 := fun heq => hx (by rw [heq]; rfl)
  have h := (E.ev z).opNorm_comp_le T
  rw [he, norm_smul, mul_comm ‖E.ev z‖] at h
  have hc : ‖c‖ ≤ ‖T‖ := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hne)).mp h
  have hcx : E.ev z (T x) = c * E.ev z x := E.ev_of_comm hT hz hx x
  rw [hcx, norm_mul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem self_mem_commOrbit (v : X) : v ∈ E.commOrbit v :=
  (E.commSpan v).le_topologicalClosure ⟨ContinuousLinearMap.id ℂ X, rfl, rfl⟩

theorem commOrbit_le {A : Submodule ℂ X} (hA : E.Good A) {v : X} (hv : v ∈ A) :
    E.commOrbit v ≤ A := by
  refine (E.commSpan v).topologicalClosure_minimal ?_ hA.1
  rintro _ ⟨T,hT,rfl⟩
  exact hA.2.1 T hT v hv

/-- The orbit is invariant under every commuting operator, also after closure. -/
theorem commOrbit_hyper (v : X) : E.Hyper (E.commOrbit v) := by
  intro T hT x hx
  have hm : Set.MapsTo T (E.commSpan v : Set X) (E.commSpan v : Set X) := by
    rintro _ ⟨R,hR,rfl⟩
    refine ⟨T ∘L R, ?_, rfl⟩
    apply ContinuousLinearMap.ext
    intro y
    change T (R (E.S y)) = E.S (T (R y))
    have hy : R (E.S y) = E.S (R y) := DFunLike.congr_fun hR y
    rw [hy]
    exact DFunLike.congr_fun hT (R y)
  exact hm.closure T.continuous hx

theorem commOrbit_good {v : X} (hv : ∀ z ∈ disc, E.ev z v ≠ 0) :
    E.Good (E.commOrbit v) :=
  ⟨(E.commSpan v).isClosed_topologicalClosure, E.commOrbit_hyper v,
    v, E.self_mem_commOrbit v, hv⟩

theorem orbitClosure_le_commOrbit (v : X) : (E.orbit v).topologicalClosure ≤ E.commOrbit v := by
  refine (E.orbit v).topologicalClosure_minimal ?_ (E.commSpan v).isClosed_topologicalClosure
  apply Submodule.span_le.mpr
  rintro x ⟨n,rfl⟩
  induction n with
  | zero =>
    have h : E.mono v 0 = v := by unfold mono; rw [pow_zero]; rfl
    rw [h]
    exact E.self_mem_commOrbit v
  | succ n ih =>
    have h : E.mono v (n+1) = E.S (E.mono v n) := by unfold mono; rw [pow_succ']; rfl
    rw [h]
    exact E.commOrbit_hyper v E.S rfl _ ih

/-- Dividing a multiplier minus its value at a point gives another
commuting operator. -/
theorem comm_divided {T : X →L[ℂ] X} (hT : T ∘L E.S = E.S ∘L T)
    {a : ℂ} (ha : a ∈ disc) {v : X} (hv : E.ev a v ≠ 0) :
    let c := E.ev a (T v) / E.ev a v
    let R := E.DQ a ∘L (T - c • ContinuousLinearMap.id ℂ X)
    R ∘L E.S = E.S ∘L R := by
  let c := E.ev a (T v) / E.ev a v
  apply ContinuousLinearMap.ext
  intro x
  change E.DQ a (T (E.S x) - c • E.S x) = E.S (E.DQ a (T x - c • x))
  have ht : T (E.S x) = E.S (T x) := DFunLike.congr_fun hT x
  have hz : E.ev a (T x - c • x) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
    exact E.ev_of_comm hT ha hv x
  have h := (E.quotient_iff_shift ha).mp (E.DQ_quotient ha hz)
  rw [ht, ← map_smul, ← map_sub, E.DQ_shift ha]
  exact (sub_eq_iff_eq_add.mp h).symm

/-- Corrected difference quotients preserve the algebraic orbit, so
continuity gives division in the closed orbit at every interior zero. -/
theorem commOrbit_division {v : X} (hv : ∀ z ∈ disc, E.ev z v ≠ 0) :
    Division E (E.commOrbit v) := by
  intro a ha x hx hx0
  have hm : Set.MapsTo (E.correctedDQ v a) (E.commSpan v : Set X) (E.commSpan v : Set X) := by
    rintro _ ⟨T,hT,rfl⟩
    let c := E.ev a (T v) / E.ev a v
    refine ⟨E.DQ a ∘L (T - c • ContinuousLinearMap.id ℂ X), E.comm_divided hT ha (hv a ha), ?_⟩
    change E.DQ a (T v - c • v) = E.correctedDQ v a (T v)
    rw [E.correctedDQ_apply, map_sub, map_smul]
  refine ⟨E.DQ a x, ?_, E.DQ_quotient ha hx0⟩
  have hy : E.correctedDQ v a x ∈ E.commOrbit v :=
    hm.closure (E.correctedDQ v a).continuous hx
  simpa only [E.correctedDQ_apply, hx0, zero_div, zero_smul, sub_zero] using hy

theorem comm_solution {v : X} (hv : ∀ z ∈ disc, E.ev z v ≠ 0)
    (hn : E.commOrbit v ≠ ⊤) : Solution E (E.commOrbit v) := by
  refine ⟨(E.commSpan v).isClosed_topologicalClosure, ?_, hn, E.commOrbit_hyper v E.S rfl,
    E.commOrbit_division hv⟩
  intro h
  have hm := E.self_mem_commOrbit v
  rw [h, Submodule.mem_bot] at hm
  exact hv 0 zero_mem_disc (by rw [hm, map_zero])

end Esterle.Model
