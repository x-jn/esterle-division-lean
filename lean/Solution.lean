/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Family
public import Esterle.Descent

public section

/-! Closed polynomial and commutant orbits in analytic Banach spaces on the open unit disc.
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

/-- A Cantor antichain of division orbits with simultaneous compact estimates. -/
theorem cantor_division (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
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
    (A : Submodule ℂ X) (hA : IsClosed (A : Set X))
    (hT : ∀ T : X →L[ℂ] X, T ∘L S = S ∘L T → ∀ x ∈ A, T x ∈ A)
    (hu : ∃ u ∈ A, ∀ z ∈ Metric.ball (0:ℂ) 1, ev z u ≠ 0)
    (K : Set ℂ) (hc : IsCompact K) (hK : K ⊆ Metric.ball (0:ℂ) 1)
    (L : Set X) (hl : IsCompact L) (hn : (0 : X) ∉ L) (ε : ℝ) (he : 0 < ε) :
    ∃ (v : (ℕ → Bool) → X) (N : (ℕ → Bool) → Submodule ℂ X), Continuous v ∧
      (∀ α, (N α : Set X) = closure {x | ∃ T : X →L[ℂ] X, T ∘L S = S ∘L T ∧ T (v α) = x}) ∧
      (∀ α, (ev 0 (v α) = 1 ∧ ∀ z ∈ Metric.ball (0:ℂ) 1, ev z (v α) ≠ 0) ∧
        N α < A ∧
        let M := (Submodule.span ℂ (Set.range (fun n : ℕ => (S ^ n) (v α)))).topologicalClosure
        M ≤ N α ∧
        (IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        (∀ x ∈ M, S x ∈ M) ∧ ∀ a ∈ Metric.ball (0:ℂ) 1, ∀ x ∈ M, ev a x = 0 →
        ∃ y ∈ M, (∀ z ∈ Metric.ball (0:ℂ) 1, z ≠ a → ev z y = ev z x / (z-a)) ∧
        ev a y = deriv (fun z => ev z x) a) ∧
        (IsClosed (N α : Set X) ∧ N α ≠ ⊥ ∧ N α ≠ ⊤ ∧
        (∀ x ∈ N α, S x ∈ N α) ∧ ∀ a ∈ Metric.ball (0:ℂ) 1, ∀ x ∈ N α, ev a x = 0 →
        ∃ y ∈ N α, (∀ z ∈ Metric.ball (0:ℂ) 1, z ≠ a → ev z y = ev z x / (z-a)) ∧
        ev a y = deriv (fun z => ev z x) a) ∧
        (∀ T : X →L[ℂ] X, T ∘L S = S ∘L T → ∀ x ∈ N α, T x ∈ N α) ∧
        (∀ b ∈ K, ∀ x ∈ N α, ‖ev b x‖ ≤ ε * ‖x‖) ∧ Disjoint (N α : Set X) L) ∧
      ∀ α β, α ≠ β → v α ∉ N β := by
  let E : Esterle.Model X := ⟨ev, hsep, han, hbd, S, B, hS, hB, rS, rB⟩
  obtain ⟨v,hv,h1,h2⟩ := E.abundant (A := A) ⟨hA,hT,hu⟩ hc hK hl hn he
  exact ⟨v,fun α => E.commOrbit (v α),hv,fun _ => rfl,h1,h2⟩

/-- A strictly descending hyperinvariant chain with locally vanishing evaluation norms. -/
theorem vanishing_chain (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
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
    (A : Submodule ℂ X) (hA : IsClosed (A : Set X))
    (hT : ∀ T : X →L[ℂ] X, T ∘L S = S ∘L T → ∀ x ∈ A, T x ∈ A)
    (hu : ∃ u ∈ A, ∀ z ∈ Metric.ball (0:ℂ) 1, ev z u ≠ 0) :
    ∃ (v : ℕ → X) (N : ℕ → Submodule ℂ X),
      (∀ n, (N n : Set X) = closure {x | ∃ T : X →L[ℂ] X, T ∘L S = S ∘L T ∧ T (v n) = x}) ∧
      (∀ n, v n ∈ A ∧ (∀ z ∈ Metric.ball (0:ℂ) 1, ev z (v n) ≠ 0) ∧
        (∀ T : X →L[ℂ] X, T ∘L S = S ∘L T → ∀ x ∈ N n, T x ∈ N n) ∧
        IsClosed (N n : Set X) ∧ N n ≠ ⊥ ∧ N n ≠ ⊤ ∧
        (∀ x ∈ N n, S x ∈ N n) ∧ ∀ a ∈ Metric.ball (0:ℂ) 1, ∀ x ∈ N n, ev a x = 0 →
        ∃ y ∈ N n, (∀ z ∈ Metric.ball (0:ℂ) 1, z ≠ a → ev z y = ev z x / (z-a)) ∧
        ev a y = deriv (fun z => ev z x) a) ∧
      N 0 < A ∧ StrictAnti N ∧ (⨅ n, N n) = ⊥ ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0:ℂ) 1 → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in Filter.atTop, ∀ z ∈ K, ∀ x ∈ N n, ‖ev z x‖ ≤ ε * ‖x‖ := by
  let E : Esterle.Model X := ⟨ev, hsep, han, hbd, S, B, hS, hB, rS, rB⟩
  obtain ⟨v,hv,h1,h2,h3,h4⟩ := E.descending (A := A) ⟨hA,hT,hu⟩
  refine ⟨v,fun n => E.commOrbit (v n),fun _ => rfl,?_,h1,h2,h3,h4⟩
  exact fun n => ⟨(hv n).1,(hv n).2.1,E.commOrbit_hyper _,(hv n).2.2⟩

end EsterleRegistry
