/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Extremal

public section

/-! Closed polynomial orbits in analytic Banach spaces on the open unit disc.
The maps ev encode evaluation. No condition is imposed outside the disc. -/

namespace EsterleRegistry

/-- Esterle’s existence problem. Division includes the value at the removed zero. -/
theorem esterle_division (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (ev : ℂ → X →L[ℂ] ℂ)
    (hsep : ∀ x : X, (∀ z ∈ Metric.ball (0:ℂ) 1, ev z x = 0) → x = 0)
    (han : ∀ x : X, AnalyticOnNhd ℂ (fun z => ev z x) (Metric.ball (0:ℂ) 1))
    (hbd : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0:ℂ) 1 →
      ∃ C : ℝ, ∀ z ∈ K, ∀ x : X, ‖ev z x‖ ≤ C * ‖x‖)
    (S : X →L[ℂ] X)
    (hS : ∀ x : X, ∀ z ∈ Metric.ball (0:ℂ) 1, ev z (S x) = z * ev z x)
    (B : X →L[ℂ] X)
    (hB : ∀ x : X, ∀ z ∈ Metric.ball (0:ℂ) 1, z * ev z (B x) = ev z x - ev 0 x)
    (rS : spectralRadius ℂ S = 1) (rB : spectralRadius ℂ B = 1) :
    ∃ M : Submodule ℂ X, IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      (∀ x ∈ M, S x ∈ M) ∧ ∀ a ∈ Metric.ball (0:ℂ) 1, ∀ x ∈ M, ev a x = 0 →
      ∃ y ∈ M, (∀ z ∈ Metric.ball (0:ℂ) 1, z ≠ a → ev z y = ev z x / (z-a)) ∧
        ev a y = deriv (fun z => ev z x) a := by
  let E : Esterle.Model X := ⟨ev, hsep, han, hbd, S, B, hS, hB, rS, rB⟩
  exact Esterle.solved X E

/-- One zero-free generator suffices, with any prescribed nonzero vector excluded. -/
theorem division_avoiding (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (ev : ℂ → X →L[ℂ] ℂ)
    (hsep : ∀ x : X, (∀ z ∈ Metric.ball (0:ℂ) 1, ev z x = 0) → x = 0)
    (han : ∀ x : X, AnalyticOnNhd ℂ (fun z => ev z x) (Metric.ball (0:ℂ) 1))
    (hbd : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0:ℂ) 1 →
      ∃ C : ℝ, ∀ z ∈ K, ∀ x : X, ‖ev z x‖ ≤ C * ‖x‖)
    (S : X →L[ℂ] X)
    (hS : ∀ x : X, ∀ z ∈ Metric.ball (0:ℂ) 1, ev z (S x) = z * ev z x)
    (B : X →L[ℂ] X)
    (hB : ∀ x : X, ∀ z ∈ Metric.ball (0:ℂ) 1, z * ev z (B x) = ev z x - ev 0 x)
    (rS : spectralRadius ℂ S = 1) (rB : spectralRadius ℂ B = 1)
    (f : X) (hf : f ≠ 0) :
    ∃ v : X, (∀ z ∈ Metric.ball (0:ℂ) 1, ev z v ≠ 0) ∧
      let M := (Submodule.span ℂ (Set.range (fun n : ℕ => (S ^ n) v))).topologicalClosure
      f ∉ M ∧ IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      (∀ x ∈ M, S x ∈ M) ∧ ∀ a ∈ Metric.ball (0:ℂ) 1, ∀ x ∈ M, ev a x = 0 →
      ∃ y ∈ M, (∀ z ∈ Metric.ball (0:ℂ) 1, z ≠ a → ev z y = ev z x / (z-a)) ∧
        ev a y = deriv (fun z => ev z x) a := by
  let E : Esterle.Model X := ⟨ev, hsep, han, hbd, S, B, hS, hB, rS, rB⟩
  exact E.solution_avoiding hf

/-- Separation using only the forward shift and one zero-free function. -/
theorem forward_avoidance (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (ev : ℂ → X →L[ℂ] ℂ)
    (hsep : ∀ x : X, (∀ z ∈ Metric.ball (0:ℂ) 1, ev z x = 0) → x = 0)
    (han : ∀ x : X, AnalyticOnNhd ℂ (fun z => ev z x) (Metric.ball (0:ℂ) 1))
    (hbd : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0:ℂ) 1 →
      ∃ C : ℝ, ∀ z ∈ K, ∀ x : X, ‖ev z x‖ ≤ C * ‖x‖)
    (S : X →L[ℂ] X)
    (hS : ∀ x : X, ∀ z ∈ Metric.ball (0:ℂ) 1, ev z (S x) = z * ev z x)
    (hw : ∃ w : X, ∀ z ∈ Metric.ball (0:ℂ) 1, ev z w ≠ 0)
    (f : X) (hf : f ≠ 0) :
    ∃ v : X, (∀ z ∈ Metric.ball (0:ℂ) 1, ev z v ≠ 0) ∧
      f ∉ (Submodule.span ℂ (Set.range (fun n : ℕ => (S ^ n) v))).topologicalClosure := by
  let E : Esterle.Forward X := ⟨ev, hsep, han, hbd, S, hS⟩
  exact E.avoids hw hf

/-- The variational estimate on a normalized affine slice of a closed orbit. -/
theorem quantitative_separation (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (ev : ℂ → X →L[ℂ] ℂ)
    (hsep : ∀ x : X, (∀ z ∈ Metric.ball (0:ℂ) 1, ev z x = 0) → x = 0)
    (han : ∀ x : X, AnalyticOnNhd ℂ (fun z => ev z x) (Metric.ball (0:ℂ) 1))
    (hbd : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0:ℂ) 1 →
      ∃ C : ℝ, ∀ z ∈ K, ∀ x : X, ‖ev z x‖ ≤ C * ‖x‖)
    (S : X →L[ℂ] X)
    (hS : ∀ x : X, ∀ z ∈ Metric.ball (0:ℂ) 1, ev z (S x) = z * ev z x)
    (a : ℂ) (_ha : a ∈ Metric.ball (0:ℂ) 1)
    (hw : ∃ w : X, ev a w = 1 ∧ ∀ z ∈ Metric.ball (0:ℂ) 1, ev z w ≠ 0)
    (g : X) :
    ∃ v : X, (ev a v = 1 ∧ ∀ z ∈ Metric.ball (0:ℂ) 1, ev z v ≠ 0) ∧
      ∀ u ∈ (Submodule.span ℂ (Set.range (fun n : ℕ => (S ^ n) v))).topologicalClosure,
        ev a u = 1 → ‖v - g‖ ≤ 3 * ‖u - g‖ := by
  let E : Esterle.Forward X := ⟨ev, hsep, han, hbd, S, hS⟩
  exact E.separate a hw g

end EsterleRegistry
