/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Small
public import Esterle.Sampling

/-! Uniformly small restrictions on compacta with simultaneous norm-compact avoidance. -/

@[expose] public section
noncomputable section

namespace Esterle.Model
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (E : Model X)

theorem good_top [Nontrivial X] : E.Good ⊤ := by
  obtain ⟨e,he⟩ := E.exists_one
  exact ⟨by simp,fun _ _ _ _ => Submodule.mem_top, e, Submodule.mem_top,
    fun z hz => by rw [he z hz]; exact one_ne_zero⟩

/-- Closed commutant orbits are nested, even for generators with zeros. -/
theorem commOrbit_mono {v w : X} (hw : w ∈ E.commOrbit v) :
    E.commOrbit w ≤ E.commOrbit v := by
  refine (E.commSpan w).topologicalClosure_minimal ?_ (E.commSpan v).isClosed_topologicalClosure
  rintro _ ⟨T,hT,rfl⟩
  exact E.commOrbit_hyper v T hT w hw

theorem normalized_in {A : Submodule ℂ X} (hA : E.Good A) :
    ∃ v ∈ A, v ∈ E.forward.normalized 0 := by
  obtain ⟨u,hu,hz⟩ := hA.2.2
  refine ⟨(E.ev 0 u)⁻¹ • u,A.smul_mem _ hu,?_,?_⟩
  · change E.ev 0 _ = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hz 0 zero_mem_disc)]
  intro z h
  change E.ev z _ ≠ 0
  rw [map_smul, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (hz 0 zero_mem_disc)) (hz z h)

variable [CompleteSpace X]

/-- The strict inequality is required even when both compact sets are empty. -/
theorem uniform_orbit {A : Submodule ℂ X} (hA : E.Good A)
    {K : Set ℂ} (hc : IsCompact K) (hK : K ⊆ disc)
    {L : Set X} (hl : IsCompact L) (hn : (0 : X) ∉ L) {ε : ℝ} (he : 0 < ε) :
    ∃ v ∈ A, (∀ z ∈ disc, E.ev z v ≠ 0) ∧ E.commOrbit v < A ∧
      (∀ b ∈ K, E.SmallAt (E.commOrbit v) b ε) ∧ Disjoint (E.commOrbit v : Set X) L := by
  classical
  obtain ⟨u,hu,hz⟩ := hA.2.2
  have hu0 : (0 : X) ≠ u := fun h => hz 0 zero_mem_disc (by rw [← h,map_zero])
  have h0 : (0 : X) ∉ insert u L := by simp [hu0, hn]
  obtain ⟨s,hs,h1⟩ := E.compact_net hc hK he
  obtain ⟨t,δ,hδ,ht,h2⟩ := E.compact_avoidance_net (hl.insert u) h0
  have hst : ∀ z ∈ s ∪ t, z ∈ disc := by
    intro z h
    exact (Finset.mem_union.mp h).elim (hs z) (ht z)
  obtain ⟨v,hv,hv0,hvst⟩ := E.small_finite hA hst (lt_min (half_pos he) hδ)
  have hd : Disjoint (E.commOrbit v : Set X) (insert u L) := by
    apply h2
    intro z hz x hx
    exact (hvst z (Finset.mem_union_right _ hz) x hx).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  refine ⟨v,hv,hv0,lt_of_le_not_ge (E.commOrbit_le hA hv) ?_,h1 _ ?_,
    hd.mono_right (Set.subset_insert _ _)⟩
  · intro h
    exact Set.disjoint_left.mp hd (h hu) (Set.mem_insert _ _)
  intro z hz x hx
  exact (hvst z (Finset.mem_union_left _ hz) x hx).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))

end Esterle.Model
