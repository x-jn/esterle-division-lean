/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Commutant

/-! Iterating a compact-set estimate for the commutant orbit. -/

@[expose] public section
noncomputable section

open Filter Topology

namespace Esterle.Model

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (E : Model X)

/-- A single step inside any good subspace suffices to obtain a strictly
decreasing chain. The evaluation norms on its terms tend to zero locally
uniformly, and the intersection of the terms is trivial. -/
theorem chain_of_step [CompleteSpace X] {A : Submodule ℂ X} (hA : E.Good A)
    (step : ∀ B : Submodule ℂ X, E.Good B → ∀ K : Set ℂ, IsCompact K → K ⊆ disc →
      ∀ ε : ℝ, 0 < ε → ∃ v ∈ B, (∀ z ∈ disc, E.ev z v ≠ 0) ∧ E.commOrbit v < B ∧
        ∀ b ∈ K, E.SmallAt (E.commOrbit v) b ε) :
    ∃ v : ℕ → X,
      (∀ n, v n ∈ A ∧ (∀ z ∈ disc, E.ev z (v n) ≠ 0) ∧ Solution E (E.commOrbit (v n))) ∧
      E.commOrbit (v 0) < A ∧ StrictAnti (fun n => E.commOrbit (v n)) ∧
      (⨅ n, E.commOrbit (v n)) = ⊥ ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ z ∈ K, E.SmallAt (E.commOrbit (v n)) z ε := by
  classical
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let D (n : ℕ) := Metric.closedBall (0 : ℂ) (1 - δ n)
  have hd (n : ℕ) : D n ⊆ disc := fun _ hz =>
    lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (sub_lt_self _ (hδ n))
  have exhaust (K : Set ℂ) (hc : IsCompact K) (hK : K ⊆ disc) :
      ∀ᶠ n in atTop, K ⊆ D n := by
    by_cases hk : K.Nonempty
    · obtain ⟨a, ha, hmax⟩ := hc.exists_isMaxOn hk continuous_norm.continuousOn
      filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr (mem_disc.mp (hK ha))))] with n hn
      intro z hz
      refine Metric.mem_closedBall.mpr ?_
      rw [dist_zero_right]
      have hza : ‖z‖ ≤ ‖a‖ := hmax hz
      change δ n < 1 - ‖a‖ at hn
      linarith
    · exact Eventually.of_forall fun _ z hz => (hk ⟨z, hz⟩).elim
  -- Retain goodness in the recursion so that every chosen orbit admits the next step.
  let Y := {B : Submodule ℂ X // E.Good B}
  have pick (n : ℕ) (B : Y) :
      ∃ v ∈ B.val, (∀ z ∈ disc, E.ev z v ≠ 0) ∧ E.commOrbit v < B.val ∧
        ∀ z ∈ D n, E.SmallAt (E.commOrbit v) z (δ n) :=
    step B.val B.property (D n) (isCompact_closedBall _ _) (hd n) _ (hδ n)
  choose w hw using pick
  let B : ℕ → Y := Nat.rec (motive := fun _ => Y) ⟨A, hA⟩
    (fun n b => ⟨E.commOrbit (w n b), E.commOrbit_good (hw n b).2.1⟩)
  let v (n : ℕ) := w n (B n)
  have hstrict : StrictAnti (fun n => (B n).val) :=
    strictAnti_nat_of_succ_lt fun n => (hw n (B n)).2.2.1
  have hsmall (n : ℕ) : ∀ z ∈ D n, E.SmallAt (E.commOrbit (v n)) z (δ n) :=
    (hw n (B n)).2.2.2
  refine ⟨v, ?_, (hw 0 (B 0)).2.2.1, ?_, ?_, ?_⟩
  · intro n
    have h := hw n (B n)
    exact ⟨hstrict.antitone (Nat.zero_le n) h.1, h.2.1,
      E.comm_solution h.2.1 (lt_of_lt_of_le h.2.2.1 le_top).ne⟩
  · exact strictAnti_nat_of_succ_lt fun n => (hw (n+1) (B (n+1))).2.2.1
  · apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    rw [Submodule.mem_iInf] at hx
    refine E.separates x fun z hz => ?_
    have hbound : ∀ᶠ n in atTop, ‖E.ev z x‖ ≤ δ n * ‖x‖ := by
      filter_upwards [exhaust {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)] with n hn
      exact hsmall n z (hn (Set.mem_singleton z)) x (hx n)
    have ht : Tendsto (fun n => δ n * ‖x‖) atTop (𝓝 0) := by
      simpa using hlim.mul_const ‖x‖
    have he : ‖E.ev z x‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht hbound
    exact norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
  · intro K hc hK ε he
    filter_upwards [exhaust K hc hK, hlim.eventually (gt_mem_nhds he)] with n hn hne
    intro z hz x hx
    exact (hsmall n z (hn hz) x hx).trans (mul_le_mul_of_nonneg_right hne.le (norm_nonneg _))

end Esterle.Model
