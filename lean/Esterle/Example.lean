/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Esterle.Extremal
public import Esterle.Taylor

/-! The analytic Wiener algebra as a concrete Banach model. -/

@[expose] public section
noncomputable section
open Filter Topology

namespace Esterle.Wiener

/-- Absolutely summable Taylor coefficients. -/
abbrev X := lp (fun _ : ℕ => ℂ) 1

def e : X := lp.single 1 0 1

theorem norm_e : ‖e‖ = 1 := by
  rw [e, lp.norm_single zero_lt_one, norm_one]

theorem nontrivial_space : Nontrivial X :=
  ⟨e, 0, norm_ne_zero_iff.mp (by rw [norm_e]; exact one_ne_zero)⟩

private theorem norm_sum (x : X) : HasSum (fun n => ‖x n‖) ‖x‖ := by
  simpa using lp.hasSum_norm (show 0 < (1 : ENNReal).toReal by norm_num) x

def prepend (x : X) : ℕ → ℂ
  | 0 => 0
  | n+1 => x n

private theorem prepend_sum (x : X) : HasSum (fun n => ‖prepend x n‖) ‖x‖ := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  simpa only [prepend, norm_zero, sub_zero] using norm_sum x

def right (x : X) : X :=
  ⟨prepend x, memℓp_gen (by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using (prepend_sum x).summable)⟩

private theorem norm_right (x : X) : ‖right x‖ = ‖x‖ :=
  (norm_sum _).unique (prepend_sum x)

def S : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := right
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        cases n with
        | zero => exact (zero_add (0 : ℂ)).symm
        | succ n => rfl
      map_smul' := by
        intro c x
        apply lp.ext
        funext n
        cases n with
        | zero => exact (smul_zero c : c • (0 : ℂ) = 0).symm
        | succ n => rfl }
    1 (fun x => by rw [one_mul]; exact (norm_right x).le)

private theorem tail_sum (x : X) : HasSum (fun n : ℕ => ‖x (n+1)‖) (‖x‖ - ‖x 0‖) := by
  simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (norm_sum x)

def left (x : X) : X :=
  ⟨fun n => x (n+1), memℓp_gen (by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using (tail_sum x).summable)⟩

private theorem norm_left (x : X) : ‖left x‖ ≤ ‖x‖ :=
  ((norm_sum _).unique (tail_sum x)).le.trans (sub_le_self _ (norm_nonneg _))

def B : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := left
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact norm_left x)

theorem S_zero (x : X) : S x 0 = 0 := rfl
theorem S_succ (x : X) (n : ℕ) : S x (n+1) = x n := rfl
theorem B_apply (x : X) (n : ℕ) : B x n = x (n+1) := rfl

theorem norm_S (x : X) : ‖S x‖ = ‖x‖ := norm_right x

theorem norm_B (x : X) : ‖B x‖ ≤ ‖x‖ := norm_left x

private theorem norm_S_pow (n : ℕ) (x : X) : ‖(S ^ n) x‖ = ‖x‖ := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    exact (norm_S _).trans ih

private theorem norm_B_pow (n : ℕ) (x : X) : ‖(B ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => rw [pow_zero]; exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    exact (norm_B _).trans ih

private theorem B_pow_S_pow (n : ℕ) (x : X) : (B ^ n) ((S ^ n) x) = x := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ B, pow_succ' S]
    exact ih

private theorem radius (T : X →L[ℂ] X) (hle : ∀ n : ℕ, ∀ x : X, ‖(T ^ n) x‖ ≤ ‖x‖)
    (heq : ∀ n : ℕ, ∃ x : X, ‖x‖ = 1 ∧ ‖(T ^ n) x‖ = 1) :
    spectralRadius ℂ T = 1 := by
  have hnorm (n : ℕ) : ‖T ^ n‖ = 1 := by
    refine le_antisymm ((T ^ n).opNorm_le_bound zero_le_one (fun x => ?_)) ?_
    · rw [one_mul]; exact hle n x
    · obtain ⟨x, hx, hx'⟩ := heq n
      simpa only [hx, hx', mul_one] using (T ^ n).le_opNorm x
  apply tendsto_nhds_unique (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)
  simp only [hnorm, Real.one_rpow, ENNReal.ofReal_one]
  exact tendsto_const_nhds

theorem radiusS : spectralRadius ℂ S = 1 :=
  radius S (fun n x => (norm_S_pow n x).le)
    (fun n => ⟨e, norm_e, (norm_S_pow n e).trans norm_e⟩)

theorem radiusB : spectralRadius ℂ B = 1 :=
  radius B norm_B_pow
    (fun n => ⟨(S ^ n) e, (norm_S_pow n e).trans norm_e, by rw [B_pow_S_pow, norm_e]⟩)

private theorem term_bound (x : X) {z : ℂ} (hz : z ∈ disc) (n : ℕ) :
    ‖z ^ n * x n‖ ≤ ‖x n‖ := by
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_one₀ (norm_nonneg z) (mem_disc.mp hz).le) (norm_nonneg _)).trans_eq (one_mul _)

private theorem summable_series (x : X) {z : ℂ} (hz : z ∈ disc) :
    Summable (fun n : ℕ => z ^ n * x n) :=
  Summable.of_norm_bounded (norm_sum x).summable (term_bound x hz)

/-- Evaluation of an absolutely summable Taylor expansion. -/
def ev (z : ℂ) : X →L[ℂ] ℂ := by
  classical
  exact if hz : z ∈ disc then
    LinearMap.mkContinuous
      { toFun := fun x => ∑' n : ℕ, z ^ n * x n
        map_add' := by
          intro x y
          refine (summable_series _ hz).hasSum.unique ?_
          exact ((summable_series x hz).hasSum.add (summable_series y hz).hasSum).congr_fun
            fun n => mul_add (z ^ n) (x n) (y n)
        map_smul' := by
          intro c x
          refine (summable_series _ hz).hasSum.unique ?_
          exact ((summable_series x hz).hasSum.mul_left c).congr_fun
            fun n => mul_left_comm (z ^ n) c (x n) }
      1 (fun x => by
        rw [one_mul]
        exact (summable_series _ hz).hasSum.norm_le_of_bounded (norm_sum x) (term_bound x hz))
  else 0

theorem eval_sum (x : X) {z : ℂ} (hz : z ∈ disc) :
    HasSum (fun n : ℕ => z ^ n * x n) (ev z x) := by
  rw [ev, dite_eq_left hz]
  exact (summable_series x hz).hasSum

theorem eval_norm_le (x : X) {z : ℂ} (hz : z ∈ disc) : ‖ev z x‖ ≤ ‖x‖ :=
  (eval_sum _ hz).norm_le_of_bounded (norm_sum x) (term_bound x hz)

theorem eval_zero (x : X) : ev 0 x = x 0 := by
  rw [← (eval_sum x zero_mem_disc).tsum_eq, (summable_series x zero_mem_disc).tsum_eq_zero_add]
  simp

theorem analytic (x : X) : AnalyticOnNhd ℂ (fun z => ev z x) disc := by
  have hd : DifferentiableOn ℂ (fun z => ∑' n : ℕ, z ^ n * x n) disc :=
    Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => z ^ n * x n)
      (norm_sum x).summable (fun n => (differentiableOn_id.pow _).mul_const _) isOpen_disc
      (fun n _ hz => term_bound x hz n)
  intro z hz
  refine (hd.analyticOnNhd isOpen_disc z hz).congr ?_
  filter_upwards [isOpen_disc.mem_nhds hz] with w hw
  exact (eval_sum x hw).tsum_eq

theorem separates (x : X) (hx : ∀ z ∈ disc, ev z x = 0) : x = 0 := by
  apply lp.ext
  funext n
  have ha := iteratedDeriv_zero_of_hasSum (analytic x) x (fun _ hz => eval_sum x hz) n
  have hb := iteratedDeriv_zero_of_hasSum (analytic x) (fun _ => 0)
    (fun z hz => by rw [hx z hz]; simp) n
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (ha.symm.trans hb)

theorem shift (x : X) (z : ℂ) (hz : z ∈ disc) : ev z (S x) = z * ev z x := by
  refine (eval_sum _ hz).unique ?_
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, S_zero, mul_zero, sub_zero]
  exact ((eval_sum x hz).mul_left z).congr_fun fun n => by rw [S_succ, pow_succ', mul_assoc]

theorem back (x : X) (z : ℂ) (hz : z ∈ disc) : z * ev z (B x) = ev z x - ev 0 x := by
  have hs := (hasSum_nat_add_iff' 1).mpr (eval_sum x hz)
  rw [Finset.sum_range_one, pow_zero, one_mul] at hs
  rw [eval_zero]
  refine ((eval_sum (B x) hz).mul_left z).unique (hs.congr_fun ?_)
  intro n
  rw [B_apply, pow_succ', mul_assoc]

def model : Model X where
  ev := ev
  separates := separates
  analytic := analytic
  compact_bound _ _ hK := ⟨1, fun _ hz x => by rw [one_mul]; exact eval_norm_le x (hK hz)⟩
  S := S
  B := B
  shift := shift
  back := back
  radiusS := radiusS
  radiusB := radiusB

theorem isometry (x : X) : ‖model.S x‖ = ‖x‖ := norm_S x

theorem one : model.IsOne e := by
  intro z hz
  change ev z e = 1
  rw [← (eval_sum e hz).tsum_eq, tsum_eq_single 0]
  · rw [e, lp.single_apply_self, pow_zero, one_mul]
  · intro n hn
    rw [e, lp.single_apply_ne _ _ _ hn, mul_zero]

theorem coeff_apply (n : ℕ) (x : X) : model.coeff n x = x n := by
  induction n generalizing x with
  | zero => rw [model.coeff_zero]; exact eval_zero x
  | succ n ih => rw [model.coeff_succ, ih]; exact B_apply x n

theorem norm_mono (n : ℕ) : ‖model.mono e n‖ = 1 := (norm_S_pow n e).trans norm_e

theorem norm_coeff (n : ℕ) : ‖model.coeff n‖ = 1 := by
  refine le_antisymm ((model.coeff n).opNorm_le_bound zero_le_one (fun x => ?_)) ?_
  · rw [one_mul, coeff_apply]
    exact lp.norm_apply_le_norm one_ne_zero x n
  · have h := (model.coeff n).le_opNorm (model.mono e n)
    rwa [model.coeff_mono one, ite_eq_left rfl, norm_one, norm_mono, mul_one] at h

theorem polyGrowth : model.PolyGrowth := by
  refine ⟨e, 1, 0, one, zero_le_one, le_rfl, fun n => ?_⟩
  rw [norm_mono, norm_coeff, Real.rpow_zero]

/-- An application of the division theorem to the analytic Wiener algebra. -/
theorem hasSolution : HasSolution model := by
  let := nontrivial_space
  exact model.hasSolution

end Esterle.Wiener
