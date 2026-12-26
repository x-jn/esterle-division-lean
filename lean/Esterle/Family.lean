/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Uniform
public import Esterle.Cantor
public import Esterle.Interior
public import Esterle.Splitting

/-! A continuous Cantor family of pairwise incomparable division subspaces. -/

@[expose] public section
noncomputable section
namespace Esterle.Model

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (E : Model X)

/-- Either a relative interior ball gives a family of boundary factors,
or every normalized vector admits a split inside its own commutant orbit. -/
theorem antichain {A : Submodule ℂ X} (hA : E.Good A) :
    ∃ v : (ℕ → Bool) → X, Continuous v ∧
      (∀ α, v α ∈ A ∧ v α ∈ E.forward.normalized 0) ∧
      ∀ α β, α ≠ β → v α ∉ E.commOrbit (v β) := by
  by_cases hb : ∀ u ∈ A, u ∈ E.forward.normalized 0 → ∀ r : ℝ, 0 < r →
      ∃ g ∈ E.commOrbit u, E.ev 0 g = 1 ∧ dist g u < r ∧ g ∉ E.forward.normalized 0
  · obtain ⟨u,hu,hu0⟩ := E.normalized_in hA
    exact cantor_orbits ((A : Set X) ∩ E.forward.normalized 0)
      (fun x => (E.commOrbit x : Set X)) (hA.1.inter (E.forward.normalized_closed 0))
      ⟨u,hu,hu0⟩ (fun x => (E.commSpan x).isClosed_topologicalClosure) E.self_mem_commOrbit
      (fun _ _ hw => E.commOrbit_mono hw)
      (fun y hy => E.boundary_split hA hb y hy.1 hy.2)
  push Not at hb
  obtain ⟨u,hu,hu0,r,hr,hi⟩ := hb
  obtain ⟨v,hv,h1,h2⟩ := E.interior_antichain hu0 hr hi
  exact ⟨v,hv,fun α => ⟨E.commOrbit_le hA hu (h1 α).1, (h1 α).2⟩,h2⟩

/-- The polynomial and full commutant orbits are both solutions.
Every subspace in one interval is incomparable with every subspace in another. -/
theorem abundant {A : Submodule ℂ X} (hA : E.Good A)
    {K : Set ℂ} (hc : IsCompact K) (hK : K ⊆ disc)
    {L : Set X} (hl : IsCompact L) (hn : (0 : X) ∉ L) {ε : ℝ} (he : 0 < ε) :
    ∃ v : (ℕ → Bool) → X, Continuous v ∧
      (∀ α, v α ∈ E.forward.normalized 0 ∧ E.commOrbit (v α) < A ∧
        (E.orbit (v α)).topologicalClosure ≤ E.commOrbit (v α) ∧
        Solution E (E.orbit (v α)).topologicalClosure ∧ Solution E (E.commOrbit (v α)) ∧
        E.Hyper (E.commOrbit (v α)) ∧ (∀ b ∈ K, E.SmallAt (E.commOrbit (v α)) b ε) ∧
        Disjoint (E.commOrbit (v α) : Set X) L) ∧
      ∀ α β, α ≠ β → v α ∉ E.commOrbit (v β) := by
  obtain ⟨w,_,hz,hw,hs,hd⟩ := E.uniform_orbit hA hc hK hl hn he
  obtain ⟨v,hv,h1,h2⟩ := E.antichain (E.commOrbit_good hz)
  refine ⟨v,hv,fun α => ?_,h2⟩
  obtain ⟨ha,ha0⟩ := h1 α
  have hle := E.commOrbit_mono ha
  have hlt := lt_of_le_of_lt hle hw
  have htop := lt_of_lt_of_le hlt le_top
  have hop := E.orbitClosure_le_commOrbit (v α)
  exact ⟨ha0,hlt,hop,E.solution_of_noncyclic ha0.2 (lt_of_le_of_lt hop htop).ne,
    E.comm_solution ha0.2 htop.ne,E.commOrbit_hyper _,
    fun b hb x hx => hs b hb x (hle hx),hd.mono_left hle⟩

end Esterle.Model
