/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Uniform
public import Esterle.Chain

/-! Strict descent with zero intersection, without separability. -/

public section
open Filter

namespace Esterle.Model

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (E : Model X)

theorem descending {A : Submodule ℂ X} (hA : E.Good A) :
    ∃ v : ℕ → X,
      (∀ n, v n ∈ A ∧ (∀ z ∈ disc, E.ev z (v n) ≠ 0) ∧ Solution E (E.commOrbit (v n))) ∧
      E.commOrbit (v 0) < A ∧ StrictAnti (fun n => E.commOrbit (v n)) ∧
      (⨅ n, E.commOrbit (v n)) = ⊥ ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ z ∈ K, E.SmallAt (E.commOrbit (v n)) z ε := by
  apply E.chain_of_step hA
  intro B hB K hc hK ε he
  obtain ⟨v,hv,hz,hl,hs,-⟩ := E.uniform_orbit hB hc hK isCompact_empty (by simp) he
  exact ⟨v,hv,hz,hl,hs⟩

end Esterle.Model
