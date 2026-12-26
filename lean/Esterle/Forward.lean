/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Basic

/-! Data for the separation theorem. No division or spectral assumptions. -/
@[expose] public section
noncomputable section

namespace Esterle
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

structure Forward where
  ev : ℂ → X →L[ℂ] ℂ
  separates : ∀ x : X, (∀ z ∈ disc, ev z x = 0) → x = 0
  analytic : ∀ x : X, AnalyticOnNhd ℂ (fun z => ev z x) disc
  compact_bound : ∀ K : Set ℂ, IsCompact K → K ⊆ disc →
    ∃ C : ℝ, ∀ z ∈ K, ∀ x : X, ‖ev z x‖ ≤ C * ‖x‖
  S : X →L[ℂ] X
  shift : ∀ x : X, ∀ z ∈ disc, ev z (S x) = z * ev z x

variable {X}

def Model.forward (E : Model X) : Forward X :=
  ⟨E.ev, E.separates, E.analytic, E.compact_bound, E.S, E.shift⟩

namespace Forward
variable (E : Forward X)

def mono (v : X) (n : ℕ) : X := (E.S ^ n) v

def orbit (v : X) : Submodule ℂ X := Submodule.span ℂ (Set.range (E.mono v))

theorem self_mem_orbit (g : X) : g ∈ E.orbit g := by
  have h : E.mono g 0 = g := by unfold mono; rw [pow_zero]; rfl
  exact Submodule.subset_span ⟨0, h⟩

theorem ev_mono (x : X) (n : ℕ) {z : ℂ} (hz : z ∈ disc) :
    E.ev z (E.mono x n) = z ^ n * E.ev z x := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    have hm : E.mono x (n+1) = E.S (E.mono x n) := by
      unfold mono
      rw [pow_succ']
      rfl
    rw [hm, E.shift _ _ hz, ih, pow_succ', mul_assoc]

theorem poly_mul_of_mem {g x : X} (hx : x ∈ E.orbit g) :
    ∃ p : Polynomial ℂ, ∀ z ∈ disc, E.ev z x = p.eval z * E.ev z g := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨Polynomial.X ^ n, fun z hz => ?_⟩
    rw [E.ev_mono _ _ hz, Polynomial.eval_pow, Polynomial.eval_X]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    refine ⟨p + q, fun z hz => ?_⟩
    rw [map_add, hp z hz, hq z hz, Polynomial.eval_add, add_mul]
  | smul c x _ hx =>
    obtain ⟨p, hp⟩ := hx
    refine ⟨Polynomial.C c * p, fun z hz => ?_⟩
    rw [map_smul, smul_eq_mul, hp z hz, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]

end Forward
end Esterle
