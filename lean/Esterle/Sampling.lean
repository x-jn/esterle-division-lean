/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.CommDefs

/-! Finite sets of evaluations control compact subsets of the disc and
separate norm-compact families of functions from zero. -/
@[expose] public section
noncomputable section

namespace Esterle.Model

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (E : Model X)

/-- A finite set of point evaluations suffices for a bound uniform on the
given compact set. The points are independent of the subspace. -/
theorem compact_net {K : Set ℂ} (hc : IsCompact K) (hK : K ⊆ disc)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset ℂ, (∀ z ∈ s, z ∈ disc) ∧ ∀ A : Submodule ℂ X,
      (∀ z ∈ s, E.SmallAt A z (ε/2)) → ∀ z ∈ K, E.SmallAt A z ε := by
  classical
  obtain ⟨C,hC⟩ := E.compact_bound K hc hK
  let U (a : K) := {z : ℂ | ‖z - a.val‖ * (|C| * ‖E.DQ a.val‖) < ε/2}
  have ho (a : K) : IsOpen (U a) :=
    isOpen_lt (by fun_prop) continuous_const
  have cover : K ⊆ ⋃ a : K, U a := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z,hz⟩, ?_⟩
    simpa [U] using half_pos he
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U ho cover
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    exact hK a.property
  intro A hA z hz x hx
  obtain ⟨a,ha,hza⟩ := Set.mem_iUnion₂.mp (ht hz)
  have ht' : ‖z - a.val‖ * (|C| * ‖E.DQ a.val‖) < ε/2 := hza
  have hd : ‖E.ev z x - E.ev a.val x‖ ≤ ε/2 * ‖x‖ := by
    rw [← E.DQ_eq (hK a.property) x (hK hz), norm_mul]
    calc
      _ ≤ ‖z - a.val‖ * (|C| * (‖E.DQ a.val‖ * ‖x‖)) := by
        refine mul_le_mul_of_nonneg_left ((hC z hz _).trans ?_) (norm_nonneg _)
        exact mul_le_mul (le_abs_self C) ((E.DQ a.val).le_opNorm x)
          (norm_nonneg _) (abs_nonneg _)
      _ = ‖z - a.val‖ * (|C| * ‖E.DQ a.val‖) * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
  have ha' := hA a.val (Finset.mem_image_of_mem Subtype.val ha) x hx
  calc
    _ ≤ ‖E.ev z x - E.ev a.val x‖ + ‖E.ev a.val x‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ ε/2 * ‖x‖ + ε/2 * ‖x‖ := add_le_add hd ha'
    _ = _ := by ring

/-- A single finite test works for all vectors in a norm-compact set
missing zero, including the empty set. -/
theorem compact_avoidance_net {L : Set X} (hc : IsCompact L) (hn : (0 : X) ∉ L) :
    ∃ (s : Finset ℂ) (ε : ℝ), 0 < ε ∧ (∀ z ∈ s, z ∈ disc) ∧
      ∀ A : Submodule ℂ X, (∀ z ∈ s, E.SmallAt A z ε) → Disjoint (A : Set X) L := by
  classical
  let I := ↥disc × ↥(Set.Ioi (0:ℝ))
  let U (p : I) := {x : X | p.2.val * ‖x‖ < ‖E.ev p.1.val x‖}
  have ho (p : I) : IsOpen (U p) := isOpen_lt (by fun_prop) (by fun_prop)
  have cover : L ⊆ ⋃ p : I, U p := by
    intro x hx
    obtain ⟨a,ha,hne⟩ : ∃ a ∈ disc, E.ev a x ≠ 0 := by
      by_contra! h
      exact hn (E.separates x h ▸ hx)
    have hp := norm_pos_iff.mpr hne
    refine Set.mem_iUnion.mpr
      ⟨(⟨a,ha⟩, ⟨‖E.ev a x‖ / (‖x‖ + 1), div_pos hp (by positivity)⟩), ?_⟩
    change ‖E.ev a x‖ / (‖x‖ + 1) * ‖x‖ < ‖E.ev a x‖
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hp
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U ho cover
  let q : I := (⟨0,zero_mem_disc⟩, ⟨1,one_pos⟩)
  let δ : I → ℝ := fun p => p.2.val
  let ε := (insert q t).inf' (Finset.insert_nonempty q t) δ
  refine ⟨t.image (fun p => p.1.val), ε, ?_, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff _).mpr (fun p _ => p.2.property)
  · intro z hz
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    exact p.1.property
  intro A hA
  refine Set.disjoint_left.mpr ?_
  intro x hx hxL
  obtain ⟨p,hp,hpx⟩ := Set.mem_iUnion₂.mp (ht hxL)
  have hmin : ε ≤ p.2.val := Finset.inf'_le δ (Finset.mem_insert_of_mem hp)
  have hs := hA p.1.val (Finset.mem_image_of_mem (fun r : I => r.1.val) hp) x hx
  exact (not_lt_of_ge (hs.trans (mul_le_mul_of_nonneg_right hmin (norm_nonneg _)))) hpx

end Esterle.Model
