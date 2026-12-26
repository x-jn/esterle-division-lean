/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Objective

/-! Splitting at relative boundary points by a projected norm penalty. -/

@[expose] public section
noncomputable section

namespace Esterle.Model

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Separate an exterior vector from a closed subspace by applying
Hahn--Banach to the quotient. The resulting projection kills the vector
and fixes the subspace. -/
private theorem splitting_projection {W : Submodule ℂ X} (hc : IsClosed (W : Set X))
    {x : X} (hx : x ∉ W) :
    ∃ P : X →L[ℂ] X, P x = 0 ∧ ∀ y ∈ W, P y = y := by
  let _ : IsClosed (W : Set X) := hc
  have hn : W.mkQL x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℂ) hn
  let L : X →L[ℂ] ℂ := ℓ ∘L W.mkQL
  refine ⟨ContinuousLinearMap.id ℂ X - L.smulRight x, ?_, ?_⟩
  · change x - ℓ (W.mkQL x) • x = 0
    rw [hℓ, one_smul, sub_self]
  · intro y hy
    have hy0 : W.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hy
    change y - ℓ (W.mkQL y) • x = y
    rw [hy0, map_zero, zero_smul, sub_zero]

omit [NormedSpace ℂ X] in
/-- Outside a closed set, a single finite penalty weight suffices for
all competitors in that set. -/
private theorem splitting_penalty {F : Set X} (hc : IsClosed F) {h : X} (hh : h ∉ F)
    (u : X) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ F, ‖u - h‖ < ‖y - h‖ + K * ‖y - h‖ := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl h hh
  refine ⟨‖u - h‖ / δ, by positivity, ?_⟩
  intro y hy
  have hyδ : δ ≤ ‖y - h‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt fun hlt => hball (Metric.mem_ball.mpr hlt) hy
  calc
    ‖u - h‖ = ‖u - h‖ / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ ‖u - h‖ / δ * ‖y - h‖ := mul_le_mul_of_nonneg_left hyδ (by positivity)
    _ < _ := lt_add_of_pos_left _ (lt_of_lt_of_le hδ hyδ)

variable (E : Model X)

/-- A competitor with cost zero and an interior zero cannot belong to
the selected orbit when the cost dominates distance to this competitor. -/
private theorem splitting_avoid {v g : X} (hv : v ∈ E.forward.normalized 0)
    (hg : g ∉ E.forward.normalized 0) (hg0 : E.ev 0 g = 1)
    {J : X → ℝ} (hJ : ‖v - g‖ ≤ J v) (hJg : J g = 0)
    (hs : ∀ y ∈ E.commOrbit v, E.ev 0 y = 1 → J v ≤ J y + 1 / 2 * ‖y - v‖) :
    g ∉ E.commOrbit v := by
  intro h
  have hpos : 0 < ‖v - g‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hg (he ▸ hv)))
  have hh := hs g h hg0
  rw [hJg, norm_sub_rev] at hh
  linarith

variable [CompleteSpace X]

/-- A single selection step for either objective. The selected vector
stays near the seed and its entire orbit misses the competitor. -/
private theorem splitting_select {u : X} (hu : u ∈ E.forward.normalized 0)
    {g : X} (hg : g ∉ E.forward.normalized 0) (hg0 : E.ev 0 g = 1)
    (J : X → ℝ) (hJ : Continuous J) (hc : Segment J) (hdom : ∀ x, ‖x - g‖ ≤ J x)
    (hzero : J g = 0) (hseed : J u = ‖u - g‖) :
    ∃ v ∈ E.commOrbit u, v ∈ E.forward.normalized 0 ∧ g ∉ E.commOrbit v ∧
      dist v u ≤ 2 * dist g u ∧ J v ≤ ‖u - g‖ := by
  obtain ⟨v,hv,hvn,hd,hs⟩ := E.select_orbit (E.commOrbit_good hu.2)
    (E.self_mem_commOrbit u) hu J hJ (fun x => (norm_nonneg _).trans (hdom x))
    hc (c := 1 / 2) (by norm_num)
  have hvJ : J v ≤ ‖u - g‖ := by
    rw [← hseed]
    exact le_trans (le_add_of_nonneg_right (by positivity)) hd
  refine ⟨v, hv, hvn, E.splitting_avoid hvn hg hg0 (hdom v) hzero hs, ?_, hvJ⟩
  have hvd : dist v g ≤ dist g u := by
    rw [dist_comm g u, dist_eq_norm, dist_eq_norm]
    exact (hdom v).trans hvJ
  linarith [dist_triangle v g u]

/-- The projected penalty forces the second selected vector outside
the first orbit, while leaving the cost of the seed unchanged. -/
private theorem splitting_sibling {u w h : X} (hu : u ∈ E.forward.normalized 0)
    (hw : w ∈ E.forward.normalized 0) (huW : u ∉ E.commOrbit w)
    (hhW : h ∈ E.commOrbit w) (hh : h ∉ E.forward.normalized 0) (hh0 : E.ev 0 h = 1) :
    ∃ v ∈ E.commOrbit u, v ∈ E.forward.normalized 0 ∧ dist v u ≤ 2 * dist h u ∧
      w ∉ E.commOrbit v ∧ v ∉ E.commOrbit w := by
  have hdiff : u - h ∉ E.commOrbit w := by
    intro hm
    exact huW (by simpa using (E.commOrbit w).add_mem hm hhW)
  obtain ⟨P, hP, hfix⟩ := splitting_projection (E.commOrbit_good hw.2).1 hdiff
  obtain ⟨K, hK, hlarge⟩ := splitting_penalty (E.forward.normalized_closed 0) hh u
  let J := fun x : X => ‖x - h‖ + K * ‖P (x - h)‖
  obtain ⟨v,hv,hvn,havoid,hd,hbound⟩ := E.splitting_select hu hh hh0 J
    (by unfold J; fun_prop) ((segment_dist h).add_mul (segment_map P h) hK)
    (fun _ => le_add_of_nonneg_right (by positivity)) (by simp [J])
    (by simp only [J, hP, norm_zero, mul_zero, add_zero])
  refine ⟨v, hv, hvn, hd, ?_, ?_⟩
  · intro hwv
    exact havoid (E.commOrbit_le (E.commOrbit_good hvn.2) hwv hhW)
  · intro hvw
    have he := hfix _ ((E.commOrbit w).sub_mem hvw hhW)
    unfold J at hbound
    rw [he] at hbound
    exact (hlarge v hvn).not_ge hbound

/-- If every normalized zero-free vector is a relative boundary point
inside its closed orbit, each such orbit contains arbitrarily close
normalized generators with mutually incomparable closed orbits. -/
theorem boundary_split {A : Submodule ℂ X} (hA : E.Good A)
    (hbd : ∀ u ∈ A, u ∈ E.forward.normalized 0 → ∀ r : ℝ, 0 < r →
      ∃ g ∈ E.commOrbit u, E.ev 0 g = 1 ∧ dist g u < r ∧ g ∉ E.forward.normalized 0)
    (u : X) (hu : u ∈ A) (hn : u ∈ E.forward.normalized 0) (r : ℝ) (hr : 0 < r) :
    ∃ y ∈ (A : Set X) ∩ E.forward.normalized 0,
    ∃ z ∈ (A : Set X) ∩ E.forward.normalized 0,
      y ∈ E.commOrbit u ∧ z ∈ E.commOrbit u ∧ dist y u < r ∧ dist z u < r ∧
      y ∉ E.commOrbit z ∧ z ∉ E.commOrbit y := by
  obtain ⟨g,hg,hg0,hgd,hgn⟩ := hbd u hu hn (r / 12) (by positivity)
  obtain ⟨w, hw, hwn, hgw, hwd, -⟩ := E.splitting_select hn hgn hg0
    (fun x => ‖x - g‖) (by fun_prop) (segment_dist g) (fun _ => le_rfl)
    (by simp) rfl
  have hwA := E.commOrbit_le hA hu hw
  have huW : u ∉ E.commOrbit w := fun hum =>
    hgw (E.commOrbit_le (E.commOrbit_good hwn.2) hum hg)
  obtain ⟨h, hh, hh0, hhd, hhn⟩ := hbd w hwA hwn (r / 6) (by positivity)
  obtain ⟨v, hv, hvn, hvd, hwv, hvw⟩ := E.splitting_sibling hn hwn huW hh hhn hh0
  refine ⟨w, ⟨hwA,hwn⟩, v, ⟨E.commOrbit_le hA hu hv,hvn⟩, hw, hv, ?_, ?_, hwv, hvw⟩
  · linarith
  · linarith [dist_triangle h w u]

end Esterle.Model
