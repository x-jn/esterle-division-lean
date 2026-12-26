/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Mathlib

/-! A variational estimate on a closed subset of a complete normed space. -/
@[expose] public section
noncomputable section
open Filter Topology

namespace Esterle

/-- A form of Ekeland's variational principle for continuous nonnegative
functions. At each step take at least half the available decrease among
moves whose length is covered by the decrease. -/
theorem variational_metric {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (F : Y → ℝ) (hf : Continuous F) (hp : ∀ y, 0 ≤ F y) (x₀ : Y) :
    ∃ v : Y, F v + dist v x₀ ≤ F x₀ ∧ ∀ w : Y, F v ≤ F w + dist w v := by
  have step (x : Y) : ∃ y : Y, F y + dist y x ≤ F x ∧
      ∀ w : Y, F w + dist w x ≤ F x → F y + F y ≤ F x + F w := by
    let A := {r : ℝ | ∃ y, F y + dist y x ≤ F x ∧ F y = r}
    have hne : A.Nonempty := ⟨F x, x, by simp, rfl⟩
    have hb : BddBelow A := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, _, rfl⟩
      exact hp y
    have hl (w : Y) (hw : F w + dist w x ≤ F x) : sInf A ≤ F w :=
      csInf_le hb ⟨w, hw, rfl⟩
    by_cases h : sInf A < F x
    · obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ :=
        exists_lt_of_csInf_lt hne (show sInf A < (F x + sInf A) / 2 by linarith)
      refine ⟨y, hy, fun w hw => ?_⟩
      linarith [hl w hw]
    · exact ⟨x, by simp, fun w hw => add_le_add le_rfl ((le_of_not_gt h).trans (hl w hw))⟩
  choose T hT hmin using step
  let u : ℕ → Y := fun n => T^[n] x₀
  have hu (n : ℕ) : u (n+1) = T (u n) := Function.iterate_succ_apply' _ _ _
  have hd (n : ℕ) : F (u (n+1)) + dist (u (n+1)) (u n) ≤ F (u n) := by
    rw [hu]
    exact hT _
  have hdist (n m : ℕ) (hnm : n ≤ m) : F (u m) + dist (u m) (u n) ≤ F (u n) := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m _ ih => linarith [hd m, dist_triangle (u (m+1)) (u m) (u n)]
  have ha : Antitone (fun n => F (u n)) := fun n m hnm =>
    (le_add_of_nonneg_right dist_nonneg).trans (hdist n m hnm)
  have hb : BddBelow (Set.range fun n => F (u n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hp _
  have hlim := tendsto_atTop_ciInf ha hb
  have hcu : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0' (fun n => F (u n) - ⨅ i, F (u i)) ?_ ?_
    · intro n m hnm
      rw [dist_comm]
      linarith [hdist n m hnm, show (⨅ i, F (u i)) ≤ F (u m) from ciInf_le hb m]
    · simpa only [sub_self] using hlim.sub_const (⨅ i, F (u i))
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcu
  have hv' : Tendsto (fun n => F (u n)) atTop (𝓝 (F v)) := (hf.tendsto v).comp hv
  refine ⟨v, ?_, fun w => ?_⟩
  · exact le_of_tendsto (hv'.add (hv.dist (tendsto_const_nhds (x := x₀))))
      (Eventually.of_forall fun n => hdist 0 n (Nat.zero_le n))
  by_contra! h
  have hw : Tendsto (fun n => F w + dist w (u n)) atTop (𝓝 (F w + dist w v)) :=
    (tendsto_const_nhds.dist hv).const_add _
  have ht : Tendsto (fun n => F (u (n+1))) atTop (𝓝 (F v)) :=
    hv'.comp (tendsto_add_atTop_nat 1)
  have hle : F v + F v ≤ F v + F w := by
    refine le_of_tendsto_of_tendsto (ht.add ht) (hv'.add_const (F w)) ?_
    filter_upwards [hw.eventually_lt hv' h] with n hn
    rw [hu]
    exact hmin _ _ hn.le
  linarith [dist_nonneg (x := w) (y := v)]

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

/-- On any nonempty closed set the distance to a fixed vector admits
a point with the indicated one-sided error estimate. -/
theorem variational_point {C : Set X} (hc : IsClosed C) (hn : C.Nonempty) (g : X) :
    ∃ v ∈ C, ∀ w ∈ C, ‖v - g‖ ≤ ‖w - g‖ + (1 / 2 : ℝ) * ‖w - v‖ := by
  let : CompleteSpace C := hc.completeSpace_coe
  obtain ⟨x, hx⟩ := hn
  obtain ⟨v, _, hv⟩ := variational_metric (fun y : C => 2 * ‖(y : X) - g‖)
    (by fun_prop) (fun _ => by positivity) ⟨x, hx⟩
  refine ⟨v, v.property, fun w hw => ?_⟩
  have h : 2 * ‖(v : X) - g‖ ≤ 2 * ‖w - g‖ + dist w (v : X) := hv ⟨w, hw⟩
  rw [dist_eq_norm] at h
  linarith

/-- Descent from a specified initial point, with arbitrary slope. -/
theorem descend {C : Set X} (hc : IsClosed C) (J : X → ℝ) (hJ : Continuous J)
    (hn : ∀ y, 0 ≤ J y) {u : X} (hu : u ∈ C) {c : ℝ} (hp : 0 < c) :
    ∃ v ∈ C, J v + c * ‖v-u‖ ≤ J u ∧ ∀ w ∈ C, J v ≤ J w + c * ‖w-v‖ := by
  let : CompleteSpace C := hc.completeSpace_coe
  obtain ⟨v,hv,hm⟩ := variational_metric (fun y : C => J y / c)
    ((hJ.comp continuous_subtypeVal).div_const c)
    (fun y => div_nonneg (hn y) hp.le) ⟨u, hu⟩
  refine ⟨v, v.property, ?_, fun w hw => ?_⟩
  · change J v / c + dist (v : X) u ≤ J u / c at hv
    rw [dist_eq_norm] at hv
    field_simp at hv
    linarith
  · have h : J v / c ≤ J w / c + dist w (v : X) := hm ⟨w,hw⟩
    rw [dist_eq_norm] at h
    field_simp at h
    linarith

end Esterle
