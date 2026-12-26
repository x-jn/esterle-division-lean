/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Extremal

/-! Algebraic and closed orbits under the commutant of the forward shift. -/
@[expose] public section
noncomputable section

namespace Esterle.Model

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (E : Model X)

def Hyper (A : Submodule ℂ X) : Prop :=
  ∀ T : X →L[ℂ] X, T ∘L E.S = E.S ∘L T → ∀ x ∈ A, T x ∈ A

def commSpan (v : X) : Submodule ℂ X where
  carrier := {x | ∃ T : X →L[ℂ] X, T ∘L E.S = E.S ∘L T ∧ T v = x}
  zero_mem' := ⟨0, by ext; simp, rfl⟩
  add_mem' := by
    rintro x y ⟨T,hT,rfl⟩ ⟨R,hR,rfl⟩
    exact ⟨T+R, by rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hT, hR], rfl⟩
  smul_mem' := by
    rintro c x ⟨T,hT,rfl⟩
    refine ⟨c • T, ?_, rfl⟩
    ext y
    have h : T (E.S y) = E.S (T y) := DFunLike.congr_fun hT y
    change c • T (E.S y) = E.S (c • T y)
    rw [map_smul, h]

def commOrbit (v : X) : Submodule ℂ X := (E.commSpan v).topologicalClosure

def HasZeroFree (A : Submodule ℂ X) : Prop := ∃ v ∈ A, ∀ z ∈ disc, E.ev z v ≠ 0

def Good (A : Submodule ℂ X) : Prop :=
  IsClosed (A : Set X) ∧ E.Hyper A ∧ E.HasZeroFree A

def SmallAt (A : Submodule ℂ X) (z : ℂ) (ε : ℝ) : Prop :=
  ∀ x ∈ A, ‖E.ev z x‖ ≤ ε * ‖x‖

end Esterle.Model
