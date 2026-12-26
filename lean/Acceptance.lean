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

/- Unconditional applications at A = the whole space, with genuinely nonempty test sets. -/
example : ∃ v : (ℕ → Bool) → Wiener.X, Continuous v ∧ Function.Injective v ∧
    ∀ α, Wiener.ev 0 (v α) = 1 ∧ 1000 ≤ ‖v α‖ := by
  let := Wiener.nontrivial_space
  have h := Wiener.model.good_top
  obtain ⟨u,_,hu⟩ := h.2.2
  have h0 : (0 : Wiener.X) ∉ ({u} : Set Wiener.X) := by
    intro he
    have eq : (0 : Wiener.X) = u := Set.mem_singleton_iff.mp he
    exact hu 0 zero_mem_disc (by rw [← eq, map_zero])
  obtain ⟨v,hv,h1,h2⟩ := Wiener.model.abundant h (K := {(0 : ℂ)}) isCompact_singleton
    (Set.singleton_subset_iff.mpr zero_mem_disc) isCompact_singleton h0
    (ε := 1/1000) (by norm_num)
  refine ⟨v,hv,?_,fun α => ⟨(h1 α).1.1,?_⟩⟩
  · intro α β he
    by_contra hn
    exact
      h2 α β hn (by rw [he]; exact Wiener.model.self_mem_commOrbit _)
  · have hb := (h1 α).2.2.2.2.2.2.1 0 (Set.mem_singleton 0) _ (Wiener.model.self_mem_commOrbit (v α))
    have he : Wiener.model.ev 0 (v α) = 1 := (h1 α).1.1
    rw [he, norm_one] at hb
    linarith

example (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Nontrivial Y] (E : Model Y) :
    ∃ N : ℕ → Submodule ℂ Y, StrictAnti N ∧ (⨅ n, N n) = ⊥ ∧
      ∀ n, E.Hyper (N n) ∧ Solution E (N n) := by
  obtain ⟨v,hv,-,h1,h2,-⟩ := E.descending E.good_top
  exact ⟨fun n => E.commOrbit (v n),h1,h2,fun n => ⟨E.commOrbit_hyper _,(hv n).2.2⟩⟩

#print axioms Esterle.variational_metric
#print axioms Esterle.descend
#print axioms Esterle.Model.comm_solution
#print axioms Esterle.Model.select_orbit
#print axioms Esterle.Model.small_single
#print axioms Esterle.Model.uniform_orbit
#print axioms Esterle.Model.boundary_split
#print axioms Esterle.Model.interior_antichain
#print axioms Esterle.cantor_orbits
#print axioms Esterle.Model.antichain
#print axioms Esterle.Model.abundant
#print axioms Esterle.Model.descending
#print axioms EsterleRegistry.cantor_division
#print axioms EsterleRegistry.vanishing_chain
