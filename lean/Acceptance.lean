/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
import Solution
import Esterle.Example

open Esterle

example : Esterle.Problem := Esterle.solved

example (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [Nontrivial X] (E : Model X) :
    ∃ M : Submodule ℂ X, IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      (∀ x ∈ M, E.S x ∈ M) ∧ ∀ a ∈ disc, ∀ h ∈ M, E.ev a h = 0 →
        ∃ y ∈ M, (∀ z ∈ disc, z ≠ a → E.ev z y = E.ev z h / (z-a)) ∧
          E.ev a y = deriv (fun z => E.ev z h) a :=
  EsterleRegistry.esterle_division X E.ev E.separates E.analytic E.compact_bound
    E.S E.shift E.B E.back E.radiusS E.radiusB

example : HasSolution Wiener.model := by
  let := Wiener.nontrivial_space
  exact Esterle.solved _ Wiener.model

example (f : Wiener.X) (hf : f ≠ 0) :
    ∃ v : Wiener.X, (∀ z ∈ disc, Wiener.ev z v ≠ 0) ∧
      f ∉ (Wiener.model.orbit v).topologicalClosure ∧
        Solution Wiener.model (Wiener.model.orbit v).topologicalClosure := by
  let := Wiener.nontrivial_space
  exact EsterleRegistry.division_avoiding Wiener.X Wiener.ev Wiener.separates Wiener.analytic
    Wiener.model.compact_bound Wiener.S Wiener.shift Wiener.B Wiener.back
    Wiener.radiusS Wiener.radiusB f hf

#print axioms Esterle.variational_point
#print axioms Esterle.Forward.normalized_closed
#print axioms Esterle.Forward.separate
#print axioms Esterle.Forward.avoids
#print axioms Esterle.Model.solution_avoiding
#print axioms Esterle.Model.hasSolution
#print axioms Esterle.Model.exists_zeroFree_noncyclic
#print axioms Esterle.solved
#print axioms Esterle.Wiener.hasSolution
#print axioms EsterleRegistry.esterle_division
#print axioms EsterleRegistry.division_avoiding
#print axioms EsterleRegistry.forward_avoidance
#print axioms EsterleRegistry.quantitative_separation
