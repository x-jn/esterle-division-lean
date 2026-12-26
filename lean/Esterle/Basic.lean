/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Problem

@[expose] public section
noncomputable section
open Filter Topology

namespace Esterle

@[simp] theorem mem_disc {z : ℂ} : z ∈ disc ↔ ‖z‖ < 1 := by
  simp [disc]

@[simp] theorem zero_mem_disc : (0 : ℂ) ∈ disc := by simp

theorem isOpen_disc : IsOpen disc := Metric.isOpen_ball

theorem convex_disc : Convex ℝ disc := convex_ball _ _

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace Model
variable (E : Model X)

def coeff (n : ℕ) : X →L[ℂ] ℂ := (E.ev 0).comp (E.B ^ n)

def mono (e : X) (n : ℕ) : X := (E.S ^ n) e

def IsOne (e : X) : Prop := ∀ z ∈ disc, E.ev z e = 1

def PolyGrowth : Prop :=
  ∃ (e : X) (C κ : ℝ), E.IsOne e ∧ 0 ≤ C ∧ 0 ≤ κ ∧
    ∀ n : ℕ, ‖E.mono e n‖ * ‖E.coeff n‖ ≤ C * (1 + (n : ℝ)) ^ κ

def DQ (a : ℂ) : X →L[ℂ] X := Ring.inverse (1 - a • E.B) * E.B

def orbit (g : X) : Submodule ℂ X := Submodule.span ℂ (Set.range (E.mono g))

def jets (r : ℂ) (d : ℕ) : Submodule ℂ X :=
  ⨅ i : Fin d, LinearMap.ker ((E.ev r).comp (E.DQ r ^ (i : ℕ))).toLinearMap

end Model
end Esterle
