/-
Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0.
-/
module
public import Mathlib

/-!
# A Cantor family of incomparable closed orbits

The closed orbits can vary discontinuously with their starting point. Each
child's ball avoids the entire orbit of its sibling, while transitivity keeps
all descendant centres in the orbit of the child.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric

namespace Esterle

variable {X : Type*} [MetricSpace X]

private structure BranchPoint (F : Set X) where
  x : X
  mem : x ∈ F
  r : ℝ
  pos : 0 < r

private theorem branch_children (F : Set X) (C : X → Set X)
    (hc : ∀ x, IsClosed (C x))
    (hsplit : ∀ x ∈ F, ∀ r : ℝ, 0 < r → ∃ y ∈ F, ∃ z ∈ F,
      y ∈ C x ∧ z ∈ C x ∧ dist y x < r ∧ dist z x < r ∧ y ∉ C z ∧ z ∉ C y)
    (p : BranchPoint F) :
    ∃ f : Bool → BranchPoint F, ∀ b, (f b).x ∈ C p.x ∧ (f b).r ≤ p.r / 2 ∧
      closedBall (f b).x (f b).r ⊆ closedBall p.x p.r ∧
      ∀ c, b ≠ c → closedBall (f b).x (f b).r ⊆ (C (f c).x)ᶜ := by
  obtain ⟨y, hy, z, hz, hyC, hzC, dy, dz, hyz, hzy⟩ :=
    hsplit p.x p.mem (p.r / 2) (half_pos p.pos)
  have child (a b : X) (ha : a ∈ F) (d : dist a p.x < p.r / 2) (h : a ∉ C b) :
      ∃ q : BranchPoint F, q.x = a ∧ q.r ≤ p.r / 2 ∧
        closedBall q.x q.r ⊆ closedBall p.x p.r ∧ closedBall q.x q.r ⊆ (C b)ᶜ := by
    obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp ((hc b).isOpen_compl.mem_nhds h)
    refine ⟨⟨a, ha, min (p.r / 2) r, lt_min (half_pos p.pos) hr⟩, rfl, min_le_left .., ?_,
      (closedBall_subset_closedBall (min_le_right ..)).trans hu⟩
    intro t ht
    have hta : dist t a ≤ p.r / 2 := (mem_closedBall.mp ht).trans (min_le_left ..)
    exact mem_closedBall.mpr (by linarith [dist_triangle t a p.x])
  obtain ⟨q, hq, rq, bq, eq⟩ := child y z hy dy hyz
  obtain ⟨u, hu, ru, bu, eu⟩ := child z y hz dz hzy
  refine ⟨fun b => if b then u else q, ?_⟩
  rintro (_ | _)
  · refine ⟨show q.x ∈ C p.x by rwa [hq], rq, bq, ?_⟩
    rintro (_ | _) h
    · exact (h rfl).elim
    · exact show closedBall q.x q.r ⊆ (C u.x)ᶜ by rwa [hu]
  · refine ⟨show u.x ∈ C p.x by rwa [hu], ru, bu, ?_⟩
    rintro (_ | _) h
    · exact show closedBall u.x u.r ⊆ (C q.x)ᶜ by rwa [hq]
    · exact (h rfl).elim

/-- A closed nonempty set with local splitting into incomparable descendants
contains a continuous Cantor family with pairwise incomparable orbits. -/
theorem cantor_orbits [CompleteSpace X] (F : Set X) (C : X → Set X)
    (hF : IsClosed F) (hne : F.Nonempty) (hc : ∀ x, IsClosed (C x))
    (hr : ∀ x, x ∈ C x) (ht : ∀ x y, y ∈ C x → C y ⊆ C x)
    (hsplit : ∀ x ∈ F, ∀ r : ℝ, 0 < r → ∃ y ∈ F, ∃ z ∈ F,
      y ∈ C x ∧ z ∈ C x ∧ dist y x < r ∧ dist z x < r ∧ y ∉ C z ∧ z ∉ C y) :
    ∃ v : (ℕ → Bool) → X, Continuous v ∧ (∀ α, v α ∈ F) ∧
      ∀ α β, α ≠ β → v α ∉ C (v β) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let p₀ : BranchPoint F := ⟨x₀, hx₀, 1, one_pos⟩
  choose f hf using branch_children F C hc hsplit
  let u (α : ℕ → Bool) : ℕ → BranchPoint F :=
    Nat.rec p₀ (fun k q => f q (α k))
  have step (α : ℕ → Bool) (n : ℕ) : u α (n + 1) = f (u α n) (α n) := rfl
  have rad (α : ℕ → Bool) (n : ℕ) : (u α n).r ≤ (1/2 : ℝ) ^ n := by
    induction n with
    | zero => rw [pow_zero]; exact le_rfl
    | succ n ih =>
      rw [step, pow_succ]
      exact (hf (u α n) (α n)).2.1.trans (by linarith)
  have hlim : Tendsto (fun n : ℕ => (1/2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have balls (α : ℕ → Bool) : Antitone (fun n => closedBall (u α n).x (u α n).r) :=
    antitone_nat_of_succ_le fun n => (hf (u α n) (α n)).2.2.1
  have orbits (α : ℕ → Bool) : Antitone (fun n => C (u α n).x) :=
    antitone_nat_of_succ_le fun n => ht _ _ (hf (u α n) (α n)).1
  have centers (α : ℕ → Bool) (n m : ℕ) (hnm : n ≤ m) :
      (u α m).x ∈ closedBall (u α n).x (u α n).r :=
    balls α hnm (mem_closedBall_self (u α m).pos.le)
  have cauchy (α : ℕ → Bool) : CauchySeq (fun n => (u α n).x) := by
    refine cauchySeq_of_le_tendsto_0' (fun n : ℕ => (1/2 : ℝ) ^ n) ?_ hlim
    intro n m hnm
    rw [dist_comm]
    exact (mem_closedBall.mp (centers α n m hnm)).trans (rad α n)
  choose v hv using fun α => cauchySeq_tendsto_of_complete (cauchy α)
  have inBall (α : ℕ → Bool) (n : ℕ) : v α ∈ closedBall (u α n).x (u α n).r :=
    isClosed_closedBall.mem_of_tendsto (hv α)
      (eventually_atTop.2 ⟨n, fun m h => centers α n m h⟩)
  have inC (α : ℕ → Bool) (n : ℕ) : v α ∈ C (u α n).x :=
    (hc _).mem_of_tendsto (hv α) (eventually_atTop.2 ⟨n, fun _ h => orbits α h (hr _)⟩)
  have ev (α : ℕ → Bool) (n : ℕ) : ∀ᶠ β in 𝓝 α, u β n = u α n := by
    induction n with
    | zero => exact Eventually.of_forall (fun _ => rfl)
    | succ n ih =>
      have hb : ∀ᶠ β in 𝓝 α, β n = α n :=
        (continuous_apply n).continuousAt.eventually
          (show ∀ᶠ b : Bool in 𝓝 (α n), b = α n by simp)
      filter_upwards [ih, hb] with β he hb
      rw [step, step, he, hb]
  refine ⟨v, continuous_iff_continuousAt.mpr (fun α => ?_),
    fun α => hF.mem_of_tendsto (hv α) (Eventually.of_forall (fun n => (u α n).mem)), ?_⟩
  · apply Metric.continuousAt_iff'.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
    filter_upwards [ev α n] with β he
    have hb := mem_closedBall.mp (inBall β n)
    rw [he] at hb
    have ha := mem_closedBall.mp (inBall α n)
    rw [dist_comm] at ha
    change (1/2 : ℝ) ^ n < ε / 2 at hn
    linarith [dist_triangle (v β) (u α n).x (v α), rad α n]
  · intro α β hne hmem
    have force (n : ℕ) (he : u α n = u β n) : α n = β n := by
      by_contra hd
      have hx := (hf (u α n) (α n)).2.2.2 (β n) hd (inBall α (n + 1))
      have hy := inC β (n + 1)
      rw [step, ← he] at hy
      exact hx (ht _ _ hy hmem)
    have us (n : ℕ) : u α n = u β n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [step, step, force n ih, ih]
    exact hne (funext fun n => force n (us n))

end Esterle
