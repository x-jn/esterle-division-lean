/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Mathlib

@[expose] public section
noncomputable section

/-! The original existence problem in a faithful Banach-space realization.
Values away from the open disc are unrestricted and are never used. -/
namespace Esterle

universe u
variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]

def disc : Set ℂ := Metric.ball (0 : ℂ) 1

/-- A continuous injection into the holomorphic functions with the compact-open
topology, and the two bounded shifts from the question. -/
structure Model where
  ev : ℂ → X →L[ℂ] ℂ
  separates : ∀ x : X, (∀ z ∈ disc, ev z x = 0) → x = 0
  analytic : ∀ x : X, AnalyticOnNhd ℂ (fun z => ev z x) disc
  compact_bound : ∀ K : Set ℂ, IsCompact K → K ⊆ disc →
    ∃ C : ℝ, ∀ z ∈ K, ∀ x : X, ‖ev z x‖ ≤ C * ‖x‖
  S : X →L[ℂ] X
  B : X →L[ℂ] X
  shift : ∀ x : X, ∀ z ∈ disc, ev z (S x) = z * ev z x
  back : ∀ x : X, ∀ z ∈ disc, z * ev z (B x) = ev z x - ev 0 x
  radiusS : spectralRadius ℂ S = 1
  radiusB : spectralRadius ℂ B = 1

variable {X}

/-- The quotient including its removable value, always restricted to the disc. -/
def QuotientAt (E : Model X) (a : ℂ) (f g : X) : Prop :=
  (∀ z ∈ disc, z ≠ a → E.ev z g = E.ev z f / (z - a)) ∧
  E.ev a g = deriv (fun z => E.ev z f) a

def Division (E : Model X) (M : Submodule ℂ X) : Prop :=
  ∀ a ∈ disc, ∀ f ∈ M, E.ev a f = 0 → ∃ g ∈ M, QuotientAt E a f g

def Solution (E : Model X) (M : Submodule ℂ X) : Prop :=
  IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ (∀ f ∈ M, E.S f ∈ M) ∧ Division E M

def HasSolution (E : Model X) : Prop := ∃ M : Submodule ℂ X, Solution E M

/-- The target proposition. This definition makes no assertion that it holds. -/
def Problem : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] [Nontrivial Y] (E : Model Y), HasSolution E

end Esterle
