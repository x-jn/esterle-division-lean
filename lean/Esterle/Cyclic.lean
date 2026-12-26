/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module

public import Esterle.Coefficients
public import Esterle.Difference

/-! Closed orbits of zero-free generators and the polynomial closure. -/

@[expose] public section
noncomputable section

namespace Esterle
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace Model
variable (E : Model X)

theorem mono_mem_orbit (g : X) (n : ℕ) : E.mono g n ∈ E.orbit g :=
  Submodule.subset_span ⟨n, rfl⟩

theorem self_mem_orbit (g : X) : g ∈ E.orbit g := by
  have h : E.mono g 0 = g := by unfold mono; rw [pow_zero]; rfl
  exact h ▸ E.mono_mem_orbit g 0

private theorem mono_step (g : X) (n : ℕ) : E.mono g (n+1) = E.S (E.mono g n) := by
  unfold mono
  rw [pow_succ']
  rfl

/-- To preserve the closed span, it suffices to preserve the algebraic span on
the given generators. No summation of the Taylor expansion in `X` is required. -/
theorem mapsTo_orbitClosure_of_mono (g : X) (T : X →L[ℂ] X)
    (hT : ∀ n, T (E.mono g n) ∈ E.orbit g) :
    Set.MapsTo T ((E.orbit g).topologicalClosure : Set X)
      ((E.orbit g).topologicalClosure : Set X) := by
  have h : E.orbit g ≤ (E.orbit g).comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact hT n
  have hm : Set.MapsTo T (E.orbit g : Set X) (E.orbit g : Set X) := fun _ hx => h hx
  exact hm.closure T.continuous

theorem shift_mem_orbitClosure {g x : X} (hx : x ∈ (E.orbit g).topologicalClosure) :
    E.S x ∈ (E.orbit g).topologicalClosure := by
  refine E.mapsTo_orbitClosure_of_mono g E.S (fun n => ?_) hx
  rw [← E.mono_step g n]
  exact E.mono_mem_orbit g (n + 1)

/-- The bounded map sending `x` to the difference quotient of
`x - (x(a)/g(a)) g` when `g(a) ≠ 0`. -/
def correctedDQ (g : X) (a : ℂ) : X →L[ℂ] X :=
  E.DQ a - (E.ev a).smulRight ((E.ev a g)⁻¹ • E.DQ a g)

theorem correctedDQ_apply (g : X) (a : ℂ) (x : X) :
    E.correctedDQ g a x = E.DQ a x - (E.ev a x / E.ev a g) • E.DQ a g := by
  rw [div_eq_mul_inv, mul_smul]
  rfl

theorem correctedDQ_shift (g : X) {a : ℂ} (ha : a ∈ disc) (x : X) :
    E.correctedDQ g a (E.S x) = x + a • E.correctedDQ g a x := by
  rw [E.correctedDQ_apply, E.correctedDQ_apply, E.DQ_shift ha, E.shift _ _ ha,
    mul_div_assoc, mul_smul, smul_sub, add_sub_assoc]

theorem correctedDQ_mem_orbitClosure {g x : X} {a : ℂ}
    (ha : a ∈ disc) (hg : E.ev a g ≠ 0) (hx : x ∈ (E.orbit g).topologicalClosure) :
    E.correctedDQ g a x ∈ (E.orbit g).topologicalClosure := by
  refine E.mapsTo_orbitClosure_of_mono g (E.correctedDQ g a) (fun n => ?_) hx
  induction n with
  | zero =>
    have h : E.mono g 0 = g := by unfold mono; rw [pow_zero]; rfl
    rw [h, E.correctedDQ_apply, div_self hg, one_smul, sub_self]
    exact (E.orbit g).zero_mem
  | succ n ih =>
    rw [E.mono_step g n, E.correctedDQ_shift g ha]
    exact (E.orbit g).add_mem (E.mono_mem_orbit g n) ((E.orbit g).smul_mem a ih)

/-- For a zero-free generator, the correction vanishes exactly where division is needed. -/
theorem division_orbitClosure {g : X} (hg : ∀ z ∈ disc, E.ev z g ≠ 0) :
    Division E (E.orbit g).topologicalClosure := by
  intro a ha x hx hxa
  refine ⟨E.DQ a x, ?_, E.DQ_quotient ha hxa⟩
  simpa only [E.correctedDQ_apply, hxa, zero_div, zero_smul, sub_zero] using
    E.correctedDQ_mem_orbitClosure ha (hg a ha) hx

theorem solution_of_noncyclic {g : X} (hg : ∀ z ∈ disc, E.ev z g ≠ 0)
    (hne : (E.orbit g).topologicalClosure ≠ ⊤) :
    Solution E (E.orbit g).topologicalClosure := by
  refine ⟨(E.orbit g).isClosed_topologicalClosure, ?_, hne,
    fun _ hx => E.shift_mem_orbitClosure hx, E.division_orbitClosure hg⟩
  intro h
  have hm : g ∈ (E.orbit g).topologicalClosure :=
    (E.orbit g).le_topologicalClosure (E.self_mem_orbit g)
  rw [h, Submodule.mem_bot] at hm
  exact hg 0 zero_mem_disc (by rw [hm, map_zero])

/-- All difference quotients preserve the polynomial closure, with no vanishing
condition on the input. -/
theorem DQ_mem_polyClosure {e x : X} (he : E.IsOne e) {a : ℂ} (ha : a ∈ disc)
    (hx : x ∈ (E.orbit e).topologicalClosure) :
    E.DQ a x ∈ (E.orbit e).topologicalClosure := by
  have h : E.DQ a e = 0 := by
    change Ring.inverse (1 - a • E.B) (E.B e) = 0
    rw [E.B_one he, map_zero]
  simpa only [E.correctedDQ_apply, h, smul_zero, sub_zero] using
    E.correctedDQ_mem_orbitClosure ha (show E.ev a e ≠ 0 by rw [he _ ha]; exact one_ne_zero) hx

theorem B_mem_polyClosure {e x : X} (he : E.IsOne e)
    (hx : x ∈ (E.orbit e).topologicalClosure) :
    E.B x ∈ (E.orbit e).topologicalClosure := by
  simpa only [DQ, zero_smul, sub_zero, Ring.inverse_one, one_mul] using
    E.DQ_mem_polyClosure he zero_mem_disc hx

theorem solution_of_poly_not_dense {e : X} (he : E.IsOne e)
    (hne : (E.orbit e).topologicalClosure ≠ ⊤) :
    Solution E (E.orbit e).topologicalClosure :=
  E.solution_of_noncyclic (fun z hz => by rw [he _ hz]; exact one_ne_zero) hne

end Model
end Esterle
