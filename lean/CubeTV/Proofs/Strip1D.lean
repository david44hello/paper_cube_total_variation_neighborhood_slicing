-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.Foundations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Nat
namespace CubeTV.Proofs.Strip1D

/-!
# Lemma 12.1 (`strip3`, §12)

One-dimensional sharp strip inequality for antitone log-concave functions `0 ≤ f ≤ 1` on `[0, 1]`.
-/

/-- Admissibility predicate on `[0, 1]`. -/
private def Admissible (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) ∧
  AntitoneOn f (Icc (0 : ℝ) 1) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) * x + t * y))

/-- The functional `Φ(f) = ∫_{[0,1]} (f^3 + 3 x^2 f)`. -/
private def Phi (f : ℝ → ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, (f x ^ 3 + 3 * x ^ 2 * f x)

/-! ### Section 1: Measurability & integrability for antitone bounded functions -/

private lemma measurableSet_inter_preimage_Iic_of_antitoneOn {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Icc (0 : ℝ) 1)) (c : ℝ) :
    MeasurableSet (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic c) := by
  have hord : OrdConnected (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic c) := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨le_trans hx.1.1 hz.1, le_trans hz.2 hy.1.2⟩
    refine ⟨hzI, le_trans (hanti hx.1 hzI hz.1) hx.2⟩
  exact hord.measurableSet

private lemma aestronglyMeasurable_of_antitoneOn {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Icc (0 : ℝ) 1)) :
    AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmeas : Measurable ((Icc (0 : ℝ) 1).indicator f) := by
    refine measurable_of_Iic fun c => ?_
    have hpre : ((Icc (0 : ℝ) 1).indicator f) ⁻¹' Iic c =
        (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic c) ∪ (if (0 : ℝ) ≤ c then (Icc (0 : ℝ) 1)ᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · simp [hx]
      · by_cases hc : (0 : ℝ) ≤ c <;> simp [hx, hc]
    rw [hpre]
    refine (measurableSet_inter_preimage_Iic_of_antitoneOn hanti c).union ?_
    split_ifs
    · exact measurableSet_Icc.compl
    · exact MeasurableSet.empty
  have hae : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (Icc (0 : ℝ) 1).indicator f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp [hx]
  exact hmeas.aestronglyMeasurable.congr hae.symm

private lemma integrableOn_of_admissible {f : ℝ → ℝ} (hf : Admissible f) :
    IntegrableOn f (Icc (0 : ℝ) 1) volume ∧
    IntegrableOn (fun x => f x ^ 3) (Icc (0 : ℝ) 1) volume ∧
    IntegrableOn (fun x => 3 * x ^ 2 * f x) (Icc (0 : ℝ) 1) volume := by
  have hm := aestronglyMeasurable_of_antitoneOn hf.2.1
  have hfin : volume (Icc (0 : ℝ) 1) < ⊤ := by simp
  have h1 : IntegrableOn f (Icc (0 : ℝ) 1) volume := by
    refine Integrable.of_bound hm 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.1 x hx).1]
    exact (hf.1 x hx).2
  have h2 : IntegrableOn (fun x => f x ^ 3) (Icc (0 : ℝ) 1) volume := by
    refine Integrable.of_bound (hm.pow 3) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hf.1 x hx).1 3)]
    exact pow_le_one₀ (hf.1 x hx).1 (hf.1 x hx).2
  have h3 : IntegrableOn (fun x => 3 * x ^ 2 * f x) (Icc (0 : ℝ) 1) volume := by
    have hm3 : AEStronglyMeasurable (fun x : ℝ => 3 * x ^ 2 * f x) (volume.restrict (Icc (0 : ℝ) 1)) :=
      ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).aestronglyMeasurable).mul hm
    refine Integrable.of_bound hm3 3 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hnn : 0 ≤ 3 * x ^ 2 * f x := mul_nonneg (by positivity) (hf.1 x hx).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith [(hf.1 x hx).1, (hf.1 x hx).2]
  exact ⟨h1, h2, h3⟩

/-! ### Section 2: Power-series positivity for the exponential case -/

private lemma hasSum_exp_mul (k z : ℝ) :
    HasSum (fun n : ℕ => k ^ n * (z ^ n / (n ! : ℝ))) (Real.exp (k * z)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (k * z)
  rw [← Real.exp_eq_exp_ℝ] at h
  refine h.congr_fun fun n => ?_
  rw [mul_pow, mul_div_assoc]

private lemma hasSum_z_mul_exp (k z : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * k ^ (n - 1) * (z ^ n / (n ! : ℝ))) (z * Real.exp (k * z)) := by
  have h0 : HasSum (fun n : ℕ => z * (k ^ n * (z ^ n / (n ! : ℝ)))) (z * Real.exp (k * z)) :=
    (hasSum_exp_mul k z).mul_left z
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine h0.congr_fun fun n => ?_
  have hfac : (((n + 1 : ℕ)! : ℝ)) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.add_sub_cancel, hfac, pow_succ]
  field_simp [hne]

private lemma hasSum_z2_mul_exp (k z : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * k ^ (n - 2) * (z ^ n / (n ! : ℝ)))
      (z ^ 2 * Real.exp (k * z)) := by
  have h0 : HasSum (fun n : ℕ => z ^ 2 * (k ^ n * (z ^ n / (n ! : ℝ)))) (z ^ 2 * Real.exp (k * z)) :=
    (hasSum_exp_mul k z).mul_left (z ^ 2)
  rw [← hasSum_nat_add_iff' 2]
  have hs : ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * k ^ (i - 2) * (z ^ i / (i ! : ℝ)) = 0 := by
    simp [Finset.sum_range_succ]
  rw [hs, sub_zero]
  refine h0.congr_fun fun n => ?_
  have hfac : (((n + 2 : ℕ)! : ℝ)) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have h1 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.add_sub_cancel, hfac, pow_add]
  have hsub : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hsub]
  field_simp [h1, h2]

private lemma hasSum_single_nat (m : ℕ) (c : ℝ) :
    HasSum (fun n : ℕ => if n = m then c else 0) c :=
  hasSum_ite_eq m c

private lemma pos_of_hasSum_nonneg {a : ℕ → ℝ} {s : ℝ} (hs : HasSum a s)
    (hnn : ∀ n, 0 ≤ a n) (k : ℕ) (hk : 0 < a k) : 0 < s := by
  have hle : a k ≤ s := by
    refine hasSum_le (f := fun n => if n = k then a k else 0) (g := a) ?_ (hasSum_ite_eq k (a k)) hs
    intro n
    by_cases h : n = k
    · subst h; simp
    · simp [h, hnn n]
  exact lt_of_lt_of_le hk hle

private def P_fn (z : ℝ) : ℝ :=
  (1 / 3 : ℝ) * z ^ 2 * (2 * Real.exp (3 * z) - 3 * Real.exp (2 * z) + 1)

private def C1_fn (z : ℝ) : ℝ :=
  6 * z ^ 2 * Real.exp (2 * z) - 3 * z * (Real.exp (3 * z) - Real.exp z)

private def C2_fn (z : ℝ) : ℝ :=
  -3 * z ^ 2 * Real.exp (2 * z) +
    3 * z * (Real.exp (3 * z) + 2 * Real.exp (2 * z) - Real.exp z) -
    5 * Real.exp (3 * z) + 3 * Real.exp (2 * z) + 3 * Real.exp z - 1

private def B_fn (z : ℝ) : ℝ := P_fn z + C1_fn z / 2
private def R_fn (z : ℝ) : ℝ := P_fn z + C1_fn z + C2_fn z

private lemma P_fn_pos {z : ℝ} (hz : 0 < z) : 0 < P_fn z := by
  have hPeq : P_fn z = (2 / 3 : ℝ) * (z ^ 2 * Real.exp (3 * z)) -
      (z ^ 2 * Real.exp (2 * z)) + (1 / 3 : ℝ) * z ^ 2 := by unfold P_fn; ring
  have hsum : HasSum (fun n : ℕ =>
      (2 / 3 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * (3 : ℝ) ^ (n - 2) * (z ^ n / (n ! : ℝ))) -
      ((n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2) * (z ^ n / (n ! : ℝ))) +
      (if n = 2 then (1 / 3 : ℝ) * z ^ 2 else 0)) (P_fn z) := by
    rw [hPeq]
    exact (((hasSum_z2_mul_exp 3 z).mul_left (2 / 3)).sub (hasSum_z2_mul_exp 2 z)).add
      (hasSum_single_nat 2 ((1 / 3 : ℝ) * z ^ 2))
  refine pos_of_hasSum_nonneg hsum (fun n => ?_) 4 ?_
  · match n with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num; ring_nf; exact le_rfl
    | 3 => norm_num; ring_nf; exact le_rfl
    | m + 4 =>
      simp only [show m + 4 ≠ 2 by omega, ↓reduceIte, add_zero]
      have hfac : 0 < z ^ (m + 4) / ((m + 4)! : ℝ) := by positivity
      have hcoef : 0 ≤ (2 / 3 : ℝ) * ((m + 4 : ℝ) * ((m + 4 : ℝ) - 1) * (3 : ℝ) ^ (m + 2)) -
          ((m + 4 : ℝ) * ((m + 4 : ℝ) - 1) * (2 : ℝ) ^ (m + 2)) := by
        have hpow : (2 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ (m + 1) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hpow' : (2 : ℝ) ^ (m + 2) ≤ (2 / 3 : ℝ) * (3 : ℝ) ^ (m + 2) := by
          have h2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
          have h3 : (3 : ℝ) ^ (m + 2) = 3 * (3 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
          linarith
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hN : 0 ≤ (m + 4 : ℝ) * ((m + 4 : ℝ) - 1) := by nlinarith
        nlinarith
      have hrew : (2 / 3 : ℝ) * (((m + 4 : ℕ) : ℝ) * (((m + 4 : ℕ) : ℝ) - 1) * (3 : ℝ) ^ (m + 4 - 2) *
            (z ^ (m + 4) / ((m + 4)! : ℝ))) -
          (((m + 4 : ℕ) : ℝ) * (((m + 4 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (m + 4 - 2) *
            (z ^ (m + 4) / ((m + 4)! : ℝ))) =
          ((2 / 3 : ℝ) * ((m + 4 : ℝ) * ((m + 4 : ℝ) - 1) * (3 : ℝ) ^ (m + 2)) -
            ((m + 4 : ℝ) * ((m + 4 : ℝ) - 1) * (2 : ℝ) ^ (m + 2))) *
          (z ^ (m + 4) / ((m + 4)! : ℝ)) := by push_cast; ring
      rw [hrew]
      exact mul_nonneg hcoef hfac.le
  · calc (0 : ℝ) < z ^ 4 := by positivity
      _ = _ := by norm_num; ring

private lemma B_fn_pos {z : ℝ} (hz : 0 < z) : 0 < B_fn z := by
  have hBeq : B_fn z = (2 / 3 : ℝ) * (z ^ 2 * Real.exp (3 * z)) +
      2 * (z ^ 2 * Real.exp (2 * z)) -
      (3 / 2 : ℝ) * (z * Real.exp (3 * z)) +
      (3 / 2 : ℝ) * (z * Real.exp (1 * z)) +
      (1 / 3 : ℝ) * z ^ 2 := by unfold B_fn P_fn C1_fn; simp only [one_mul]; ring
  have hsum : HasSum (fun n : ℕ =>
      (2 / 3 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * (3 : ℝ) ^ (n - 2) * (z ^ n / (n ! : ℝ))) +
      2 * ((n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2) * (z ^ n / (n ! : ℝ))) -
      (3 / 2 : ℝ) * ((n : ℝ) * (3 : ℝ) ^ (n - 1) * (z ^ n / (n ! : ℝ))) +
      (3 / 2 : ℝ) * ((n : ℝ) * (1 : ℝ) ^ (n - 1) * (z ^ n / (n ! : ℝ))) +
      (if n = 2 then (1 / 3 : ℝ) * z ^ 2 else 0)) (B_fn z) := by
    rw [hBeq]
    exact (((((hasSum_z2_mul_exp 3 z).mul_left (2 / 3)).add
        ((hasSum_z2_mul_exp 2 z).mul_left 2)).sub
        ((hasSum_z_mul_exp 3 z).mul_left (3 / 2))).add
        ((hasSum_z_mul_exp 1 z).mul_left (3 / 2))).add
        (hasSum_single_nat 2 ((1 / 3 : ℝ) * z ^ 2))
  refine pos_of_hasSum_nonneg hsum (fun n => ?_) 4 ?_
  · match n with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num; ring_nf; exact le_rfl
    | 3 => norm_num; ring_nf; exact le_rfl
    | 4 => norm_num; ring_nf; positivity
    | 5 => norm_num; ring_nf; positivity
    | 6 => norm_num; ring_nf; positivity
    | 7 => norm_num; ring_nf; positivity
    | m + 8 =>
      simp only [show m + 8 ≠ 2 by omega, ↓reduceIte, add_zero, one_pow, mul_one]
      have hfac : 0 < z ^ (m + 8) / ((m + 8)! : ℝ) := by positivity
      have hN : (m + 8 : ℝ) * (4 * (m + 8 : ℝ) - 31) ≥ 0 := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hcoef : 0 ≤ (2 / 3 : ℝ) * ((m + 8 : ℝ) * ((m + 8 : ℝ) - 1) * (3 : ℝ) ^ (m + 6)) +
          2 * ((m + 8 : ℝ) * ((m + 8 : ℝ) - 1) * (2 : ℝ) ^ (m + 6)) -
          (3 / 2 : ℝ) * ((m + 8 : ℝ) * (3 : ℝ) ^ (m + 7)) +
          (3 / 2 : ℝ) * (m + 8 : ℝ) := by
        have h3 : (3 : ℝ) ^ (m + 7) = 3 * (3 : ℝ) ^ (m + 6) := by rw [pow_succ]; ring
        rw [h3]
        have h3pos : 0 < (3 : ℝ) ^ (m + 6) := by positivity
        have h2pos : 0 ≤ 2 * ((m + 8 : ℝ) * ((m + 8 : ℝ) - 1) * (2 : ℝ) ^ (m + 6)) := by
          have : (0 : ℝ) ≤ (m + 8 : ℝ) - 1 := by linarith
          positivity
        have h1pos : 0 ≤ (3 / 2 : ℝ) * (m + 8 : ℝ) := by positivity
        have h3term : (2 / 3 : ℝ) * ((m + 8 : ℝ) * ((m + 8 : ℝ) - 1) * (3 : ℝ) ^ (m + 6)) -
            (3 / 2 : ℝ) * ((m + 8 : ℝ) * (3 * (3 : ℝ) ^ (m + 6))) =
            ((m + 8 : ℝ) * (4 * (m + 8 : ℝ) - 31) / 6) * (3 : ℝ) ^ (m + 6) := by ring
        nlinarith
      have hrew : (2 / 3 : ℝ) * (((m + 8 : ℕ) : ℝ) * (((m + 8 : ℕ) : ℝ) - 1) * (3 : ℝ) ^ (m + 8 - 2) *
            (z ^ (m + 8) / ((m + 8)! : ℝ))) +
          2 * (((m + 8 : ℕ) : ℝ) * (((m + 8 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (m + 8 - 2) *
            (z ^ (m + 8) / ((m + 8)! : ℝ))) -
          (3 / 2 : ℝ) * (((m + 8 : ℕ) : ℝ) * (3 : ℝ) ^ (m + 8 - 1) * (z ^ (m + 8) / ((m + 8)! : ℝ))) +
          (3 / 2 : ℝ) * (((m + 8 : ℕ) : ℝ) * (z ^ (m + 8) / ((m + 8)! : ℝ))) =
          ((2 / 3 : ℝ) * ((m + 8 : ℝ) * ((m + 8 : ℝ) - 1) * (3 : ℝ) ^ (m + 6)) +
            2 * ((m + 8 : ℝ) * ((m + 8 : ℝ) - 1) * (2 : ℝ) ^ (m + 6)) -
            (3 / 2 : ℝ) * ((m + 8 : ℝ) * (3 : ℝ) ^ (m + 7)) +
            (3 / 2 : ℝ) * (m + 8 : ℝ)) * (z ^ (m + 8) / ((m + 8)! : ℝ)) := by push_cast; ring
      rw [hrew]
      exact mul_nonneg hcoef hfac.le
  · calc (0 : ℝ) < (1 / 2 : ℝ) * z ^ 4 := by positivity
      _ = _ := by norm_num; ring

private lemma R_fn_pos {z : ℝ} (hz : 0 < z) : 0 < R_fn z := by
  have hReq : R_fn z = (2 / 3 : ℝ) * (z ^ 2 * Real.exp (3 * z)) +
      2 * (z ^ 2 * Real.exp (2 * z)) +
      6 * (z * Real.exp (2 * z)) -
      5 * Real.exp (3 * z) +
      3 * Real.exp (2 * z) +
      3 * Real.exp (1 * z) +
      (1 / 3 : ℝ) * z ^ 2 - 1 := by unfold R_fn P_fn C1_fn C2_fn; simp only [one_mul]; ring
  have hsum : HasSum (fun n : ℕ =>
      (2 / 3 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * (3 : ℝ) ^ (n - 2) * (z ^ n / (n ! : ℝ))) +
      2 * ((n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2) * (z ^ n / (n ! : ℝ))) +
      6 * ((n : ℝ) * (2 : ℝ) ^ (n - 1) * (z ^ n / (n ! : ℝ))) -
      5 * ((3 : ℝ) ^ n * (z ^ n / (n ! : ℝ))) +
      3 * ((2 : ℝ) ^ n * (z ^ n / (n ! : ℝ))) +
      3 * ((1 : ℝ) ^ n * (z ^ n / (n ! : ℝ))) +
      (if n = 2 then (1 / 3 : ℝ) * z ^ 2 else 0) -
      (if n = 0 then (1 : ℝ) else 0)) (R_fn z) := by
    rw [hReq]
    exact (((((((hasSum_z2_mul_exp 3 z).mul_left (2 / 3)).add
        ((hasSum_z2_mul_exp 2 z).mul_left 2)).add
        ((hasSum_z_mul_exp 2 z).mul_left 6)).sub
        ((hasSum_exp_mul 3 z).mul_left 5)).add
        ((hasSum_exp_mul 2 z).mul_left 3)).add
        ((hasSum_exp_mul 1 z).mul_left 3)).add
        (hasSum_single_nat 2 ((1 / 3 : ℝ) * z ^ 2)) |>.sub (hasSum_single_nat 0 1)
  refine pos_of_hasSum_nonneg hsum (fun n => ?_) 4 ?_
  · match n with
    | 0 => norm_num
    | 1 => norm_num; linarith
    | 2 => norm_num; ring_nf; exact le_rfl
    | 3 => norm_num; ring_nf; exact le_rfl
    | 4 => norm_num; ring_nf; positivity
    | 5 => norm_num; ring_nf; positivity
    | 6 => norm_num; ring_nf; positivity
    | 7 => norm_num; ring_nf; positivity
    | 8 => norm_num; ring_nf; positivity
    | m + 9 =>
      simp only [show m + 9 ≠ 2 by omega, show m + 9 ≠ 0 by omega, ↓reduceIte, add_zero, sub_zero,
        one_pow, one_mul]
      have hfac : 0 < z ^ (m + 9) / ((m + 9)! : ℝ) := by positivity
      have hcoef : 0 ≤ (2 / 3 : ℝ) * ((m + 9 : ℝ) * ((m + 9 : ℝ) - 1) * (3 : ℝ) ^ (m + 7)) +
          2 * ((m + 9 : ℝ) * ((m + 9 : ℝ) - 1) * (2 : ℝ) ^ (m + 7)) +
          6 * ((m + 9 : ℝ) * (2 : ℝ) ^ (m + 8)) -
          5 * (3 : ℝ) ^ (m + 9) +
          3 * (2 : ℝ) ^ (m + 9) + 3 := by
        have h3 : (3 : ℝ) ^ (m + 9) = 9 * (3 : ℝ) ^ (m + 7) := by rw [pow_succ, pow_succ]; ring
        rw [h3]
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h3pos : 0 < (3 : ℝ) ^ (m + 7) := by positivity
        have hN : (2 / 3 : ℝ) * ((m + 9 : ℝ) * ((m + 9 : ℝ) - 1)) - 45 ≥ 0 := by nlinarith
        have h3term : (2 / 3 : ℝ) * ((m + 9 : ℝ) * ((m + 9 : ℝ) - 1) * (3 : ℝ) ^ (m + 7)) -
            5 * (9 * (3 : ℝ) ^ (m + 7)) =
            ((2 / 3 : ℝ) * ((m + 9 : ℝ) * ((m + 9 : ℝ) - 1)) - 45) * (3 : ℝ) ^ (m + 7) := by ring
        have hrest : 0 ≤ 2 * ((m + 9 : ℝ) * ((m + 9 : ℝ) - 1) * (2 : ℝ) ^ (m + 7)) +
            6 * ((m + 9 : ℝ) * (2 : ℝ) ^ (m + 8)) + 3 * (2 : ℝ) ^ (m + 9) + 3 := by
          have : (0 : ℝ) ≤ (m + 9 : ℝ) - 1 := by linarith
          positivity
        nlinarith
      have hrew : (2 / 3 : ℝ) * (((m + 9 : ℕ) : ℝ) * (((m + 9 : ℕ) : ℝ) - 1) * (3 : ℝ) ^ (m + 9 - 2) *
            (z ^ (m + 9) / ((m + 9)! : ℝ))) +
          2 * (((m + 9 : ℕ) : ℝ) * (((m + 9 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (m + 9 - 2) *
            (z ^ (m + 9) / ((m + 9)! : ℝ))) +
          6 * (((m + 9 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 9 - 1) * (z ^ (m + 9) / ((m + 9)! : ℝ))) -
          5 * ((3 : ℝ) ^ (m + 9) * (z ^ (m + 9) / ((m + 9)! : ℝ))) +
          3 * ((2 : ℝ) ^ (m + 9) * (z ^ (m + 9) / ((m + 9)! : ℝ))) +
          3 * (z ^ (m + 9) / ((m + 9)! : ℝ)) =
          ((2 / 3 : ℝ) * ((m + 9 : ℝ) * ((m + 9 : ℝ) - 1) * (3 : ℝ) ^ (m + 7)) +
            2 * ((m + 9 : ℝ) * ((m + 9 : ℝ) - 1) * (2 : ℝ) ^ (m + 7)) +
            6 * ((m + 9 : ℝ) * (2 : ℝ) ^ (m + 8)) -
            5 * (3 : ℝ) ^ (m + 9) +
            3 * (2 : ℝ) ^ (m + 9) + 3) * (z ^ (m + 9) / ((m + 9)! : ℝ)) := by push_cast; ring
      rw [hrew]
      exact mul_nonneg hcoef hfac.le
  · calc (0 : ℝ) < (1 / 4 : ℝ) * z ^ 4 := by positivity
      _ = _ := by norm_num; ring

/-! ### Section 3: Explicit slack for rectangles and hinge-exponentials -/

private lemma exp_integral_0 {z : ℝ} (hz : z ≠ 0) :
    (∫ t in (0 : ℝ)..1, Real.exp (-z * t)) = (1 - Real.exp (-z)) / z := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => -Real.exp (-z * s) / z) (Real.exp (-z * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => -z * s) (-z) t := by
      simpa using (hasDerivAt_id t).const_mul (-z)
    have h2 : HasDerivAt (fun s => Real.exp (-z * s)) (Real.exp (-z * t) * (-z)) t :=
      h1.exp
    convert (h2.neg).div_const z using 1
    field_simp [hz]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-z * t)).intervalIntegrable _ _)]
  simp; ring

private lemma exp_integral_1 {z : ℝ} (hz : z ≠ 0) :
    (∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (-z * t)) = 1 / z - (1 - Real.exp (-z)) / z ^ 2 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => (-(1 - s) / z + 1 / z ^ 2) * Real.exp (-z * s))
        ((1 - t) * Real.exp (-z * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => -(1 - s) / z + 1 / z ^ 2) (1 / z) t := by
      have ha : HasDerivAt (fun s => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert (ha.neg.div_const z).add_const (1 / z ^ 2) using 1
      ring
    have h2 : HasDerivAt (fun s => Real.exp (-z * s)) (Real.exp (-z * t) * (-z)) t :=
      (by simpa using (hasDerivAt_id t).const_mul (-z) : HasDerivAt (fun s => -z * s) (-z) t).exp
    convert h1.mul h2 using 1
    field_simp [hz]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => (1 - t) * Real.exp (-z * t)).intervalIntegrable _ _)]
  simp; field_simp [hz]; ring

private lemma exp_integral_2 {z : ℝ} (hz : z ≠ 0) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * Real.exp (-z * t)) =
      1 / z - 2 / z ^ 2 + 2 * (1 - Real.exp (-z)) / z ^ 3 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => (-(1 - s) ^ 2 / z + 2 * (1 - s) / z ^ 2 - 2 / z ^ 3) * Real.exp (-z * s))
        ((1 - t) ^ 2 * Real.exp (-z * t)) t := by
    intro t _
    have ha : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun s => -(1 - s) ^ 2 / z + 2 * (1 - s) / z ^ 2 - 2 / z ^ 3)
        (2 * (1 - t) / z - 2 / z ^ 2) t := by
      have hp := ha.pow 2
      have hb := ((hp.neg).div_const z).add ((ha.const_mul 2).div_const (z ^ 2))
      convert hb.sub_const (2 / z ^ 3) using 1
      ring
    have h2 : HasDerivAt (fun s => Real.exp (-z * s)) (Real.exp (-z * t) * (-z)) t :=
      (by simpa using (hasDerivAt_id t).const_mul (-z) : HasDerivAt (fun s => -z * s) (-z) t).exp
    convert h1.mul h2 using 1
    field_simp [hz]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => (1 - t) ^ 2 * Real.exp (-z * t)).intervalIntegrable _ _)]
  simp; field_simp [hz]; ring

private lemma hinge_exp_strict_unit {a lam : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hlam : 0 < lam) :
    let g : ℝ → ℝ := fun x => Real.exp (-lam * max (x - a) 0)
    let m : ℝ := ∫ x in Icc (0 : ℝ) 1, g x
    Phi g < m + m ^ 3 := by
  intro g m
  let H : ℝ := 1 - a
  have hH0 : 0 < H := by linarith
  have hH1 : H ≤ 1 := by linarith
  let z : ℝ := lam * H
  have hz0 : 0 < z := mul_pos hlam hH0
  have hA0 : ∀ (c : ℝ), 0 < c →
      (∫ x in (0 : ℝ)..1, Real.exp (-(c * lam) * max (x - a) 0)) =
        1 - H * (1 - (1 - Real.exp (-(c * z))) / (c * z)) := by
    intro c hc
    have hcz : c * z ≠ 0 := (mul_pos hc hz0).ne'
    have hcont : Continuous fun x : ℝ => Real.exp (-(c * lam) * max (x - a) 0) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a 1)]
    have hleft : (∫ x in (0 : ℝ)..a, Real.exp (-(c * lam) * max (x - a) 0)) = a := by
      have hcon : (∫ x in (0 : ℝ)..a, Real.exp (-(c * lam) * max (x - a) 0)) =
          ∫ _x in (0 : ℝ)..a, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le ha0] at hx
        rw [max_eq_right (by linarith [hx.2])]; simp
      rw [hcon, intervalIntegral.integral_const]; simp
    have hright : (∫ x in a..1, Real.exp (-(c * lam) * max (x - a) 0)) =
        H * ((1 - Real.exp (-(c * z))) / (c * z)) := by
      have hcon : (∫ x in a..1, Real.exp (-(c * lam) * max (x - a) 0)) =
          ∫ x in a..1, Real.exp (-(c * lam) * (x - a)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le ha1.le] at hx
        rw [max_eq_left (by linarith [hx.1])]
      rw [hcon]
      have haff : (∫ x in a..1, Real.exp (-(c * lam) * (x - a))) =
          H * ∫ t in (0 : ℝ)..1, Real.exp (-(c * z) * t) := by
        have hcomp := intervalIntegral.integral_comp_mul_add (fun x => Real.exp (-(c * lam) * (x - a)))
          (a := (0 : ℝ)) (b := 1) hH0.ne' (d := a)
        simp only [mul_zero, zero_add, mul_one, smul_eq_mul, show H + a = 1 by dsimp only [H]; ring] at hcomp
        have hfun : (fun t : ℝ => Real.exp (-(c * lam) * (H * t + a - a))) =
            fun t => Real.exp (-(c * z) * t) := by
          ext t; congr 1; dsimp only [z]; ring
        rw [hfun] at hcomp
        have hmul := congrArg (H * ·) hcomp
        simpa [← mul_assoc, mul_inv_cancel₀ hH0.ne'] using hmul.symm
      rw [haff, exp_integral_0 hcz]
    rw [hleft, hright]; dsimp only [H]; ring
  have hm_eq : m = 1 - H * (1 - (1 - Real.exp (-z)) / z) := by
    change (∫ x in Icc (0 : ℝ) 1, g x) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [g] using hA0 1 zero_lt_one
  have hcube_eq : (∫ x in Icc (0 : ℝ) 1, g x ^ 3) =
      1 - H * (1 - (1 - Real.exp (-(3 * z))) / (3 * z)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hfun : (fun x => g x ^ 3) = fun x => Real.exp (-(3 * lam) * max (x - a) 0) := by
      ext x; simp only [g, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hfun]
    exact hA0 3 (by norm_num)
  have hquad_eq : (∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * g x) =
      1 - 3 * H * (1 - (1 - Real.exp (-z)) / z) +
      6 * H ^ 2 * (1 / 2 - 1 / z + (1 - Real.exp (-z)) / z ^ 2) -
      3 * H ^ 3 * (1 / 3 - 1 / z + 2 / z ^ 2 - 2 * (1 - Real.exp (-z)) / z ^ 3) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcont : Continuous fun x : ℝ => 3 * x ^ 2 * g x := by unfold g; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a 1)]
    have hleft : (∫ x in (0 : ℝ)..a, 3 * x ^ 2 * g x) = a ^ 3 := by
      have hcon : (∫ x in (0 : ℝ)..a, 3 * x ^ 2 * g x) = ∫ x in (0 : ℝ)..a, 3 * x ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le ha0] at hx
        simp only [g]; rw [max_eq_right (by linarith [hx.2])]; simp
      rw [hcon, intervalIntegral.integral_const_mul, integral_pow]; ring
    have hright : (∫ x in a..1, 3 * x ^ 2 * g x) =
        H * ∫ t in (0 : ℝ)..1, 3 * (1 - H * (1 - t)) ^ 2 * Real.exp (-z * t) := by
      have hcon : (∫ x in a..1, 3 * x ^ 2 * g x) =
          ∫ x in a..1, 3 * x ^ 2 * Real.exp (-lam * (x - a)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le ha1.le] at hx
        simp only [g]; rw [max_eq_left (by linarith [hx.1])]
      rw [hcon]
      have hcomp := intervalIntegral.integral_comp_mul_add
        (fun x => 3 * x ^ 2 * Real.exp (-lam * (x - a))) (a := (0 : ℝ)) (b := 1) hH0.ne' (d := a)
      simp only [mul_zero, zero_add, mul_one, smul_eq_mul, show H + a = 1 by dsimp only [H]; ring] at hcomp
      have hfun : (fun t : ℝ => 3 * (H * t + a) ^ 2 * Real.exp (-lam * (H * t + a - a))) =
          fun t => 3 * (1 - H * (1 - t)) ^ 2 * Real.exp (-z * t) := by
        ext t
        have he : -lam * (H * t + a - a) = -z * t := by dsimp only [z]; ring
        have hx : H * t + a = 1 - H * (1 - t) := by dsimp only [H]; ring
        rw [he, hx]
      rw [hfun] at hcomp
      have hmul := congrArg (H * ·) hcomp
      simpa [← mul_assoc, mul_inv_cancel₀ hH0.ne'] using hmul.symm
    have hexp : (∫ t in (0 : ℝ)..1, 3 * (1 - H * (1 - t)) ^ 2 * Real.exp (-z * t)) =
        3 * ((1 - Real.exp (-z)) / z) -
        6 * H * (1 / z - (1 - Real.exp (-z)) / z ^ 2) +
        3 * H ^ 2 * (1 / z - 2 / z ^ 2 + 2 * (1 - Real.exp (-z)) / z ^ 3) := by
      have hfun : (fun t : ℝ => 3 * (1 - H * (1 - t)) ^ 2 * Real.exp (-z * t)) =
          fun t => (3 * Real.exp (-z * t) - 6 * H * ((1 - t) * Real.exp (-z * t))) +
            3 * H ^ 2 * ((1 - t) ^ 2 * Real.exp (-z * t)) := by ext t; ring
      rw [hfun,
        intervalIntegral.integral_add
          (((by fun_prop : Continuous fun t : ℝ => 3 * Real.exp (-z * t)).intervalIntegrable _ _).sub
            ((by fun_prop : Continuous fun t : ℝ => 6 * H * ((1 - t) * Real.exp (-z * t))).intervalIntegrable _ _))
          ((by fun_prop : Continuous fun t : ℝ => 3 * H ^ 2 * ((1 - t) ^ 2 * Real.exp (-z * t))).intervalIntegrable _ _),
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun t : ℝ => 3 * Real.exp (-z * t)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t : ℝ => 6 * H * ((1 - t) * Real.exp (-z * t))).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        exp_integral_0 hz0.ne', exp_integral_1 hz0.ne', exp_integral_2 hz0.ne']
    rw [hleft, hright, hexp]
    have ha_eq : a = 1 - H := by dsimp only [H]; ring
    rw [ha_eq]; ring
  have hPhi_eq : Phi g = (∫ x in Icc (0 : ℝ) 1, g x ^ 3) + ∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * g x := by
    unfold Phi
    exact integral_add
      ((by unfold g; fun_prop : Continuous fun x => g x ^ 3).continuousOn.integrableOn_compact isCompact_Icc)
      ((by unfold g; fun_prop : Continuous fun x => 3 * x ^ 2 * g x).continuousOn.integrableOn_compact isCompact_Icc)
  -- Express z^3 * exp(3z) * (m + m^3 - Phi g) / H as P(z)(1-H)^2 + 2 B(z) H(1-H) + R(z) H^2 > 0
  have hkey : z ^ 3 * Real.exp (3 * z) * (m + m ^ 3 - Phi g) =
      H * (P_fn z * (1 - H) ^ 2 + 2 * B_fn z * H * (1 - H) + R_fn z * H ^ 2) := by
    rw [hPhi_eq, hm_eq, hcube_eq, hquad_eq]
    unfold B_fn R_fn P_fn C1_fn C2_fn
    have he1 : Real.exp (3 * z) * Real.exp (-z) = Real.exp (2 * z) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (3 * z) * Real.exp (-z) ^ 2 = Real.exp z := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have he3 : Real.exp (3 * z) * Real.exp (-z) ^ 3 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; convert Real.exp_zero; push_cast; ring
    have he3b : Real.exp (3 * z) * Real.exp (-(3 * z)) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    have hzne : z ≠ 0 := hz0.ne'
    -- Clear denominators using field_simp and substitute the exp identities
    have h1 : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
    have h2 : Real.exp (-(3 * z)) = (Real.exp z ^ 3)⁻¹ := by
      rw [Real.exp_neg, show 3 * z = (3 : ℕ) * z by norm_num, Real.exp_nat_mul]
    have h3 : Real.exp (3 * z) = Real.exp z ^ 3 := by
      rw [show 3 * z = (3 : ℕ) * z by norm_num, Real.exp_nat_mul]
    have h4 : Real.exp (2 * z) = Real.exp z ^ 2 := by
      rw [show 2 * z = (2 : ℕ) * z by norm_num, Real.exp_nat_mul]
    have hepos : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    rw [h1, h2, h3, h4]
    field_simp [hzne, hepos]
    ring
  have hrhs_pos : 0 < H * (P_fn z * (1 - H) ^ 2 + 2 * B_fn z * H * (1 - H) + R_fn z * H ^ 2) := by
    have hP := P_fn_pos hz0
    have hB := B_fn_pos hz0
    have hR := R_fn_pos hz0
    have h1m : 0 ≤ 1 - H := by linarith
    have ht1 : 0 ≤ P_fn z * (1 - H) ^ 2 := by positivity
    have ht2 : 0 ≤ 2 * B_fn z * H * (1 - H) := by positivity
    have ht3 : 0 < R_fn z * H ^ 2 := by positivity
    exact mul_pos hH0 (by linarith)
  have hfac_pos : 0 < z ^ 3 * Real.exp (3 * z) := by positivity
  have hdiff_pos : 0 < m + m ^ 3 - Phi g := by nlinarith [hkey, hrhs_pos, hfac_pos]
  linarith

private lemma bathtub_quad_ge {g : ℝ → ℝ} (hg0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
    (hg1 : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ 1) (hgm : IntegrableOn g (Icc (0 : ℝ) 1) volume) :
    let m : ℝ := ∫ x in Icc (0 : ℝ) 1, g x
    m ^ 3 ≤ ∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * g x := by
  intro m
  have hm0 : 0 ≤ m := setIntegral_nonneg measurableSet_Icc fun x hx => hg0 x hx
  have hm1 : m ≤ 1 := by
    have hle := setIntegral_mono_on hgm (integrableOn_const (hs := by simp)) measurableSet_Icc hg1
    simpa [setIntegral_const] using hle
  let ind : ℝ → ℝ := (Icc (0 : ℝ) m).indicator (fun _ => (1 : ℝ))
  have hind_int : IntegrableOn ind (Icc (0 : ℝ) 1) volume :=
    (integrableOn_const (hs := by simp)).indicator measurableSet_Icc
  have hsub_m : Icc (0 : ℝ) m ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hm1
  have hind_val : (∫ x in Icc (0 : ℝ) 1, ind x) = m := by
    change (∫ x in Icc (0 : ℝ) 1, (Icc (0 : ℝ) m).indicator (fun _ => (1 : ℝ)) x) = m
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_m, setIntegral_const]
    simp [Real.volume_real_Icc_of_le hm0]
  have hind_q : (∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * ind x) = m ^ 3 := by
    have hfun : (fun x : ℝ => 3 * x ^ 2 * ind x) =
        (Icc (0 : ℝ) m).indicator (fun x : ℝ => 3 * x ^ 2) := by
      ext x; by_cases hx : x ∈ Icc (0 : ℝ) m <;> simp [ind, hx]
    rw [hfun, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_m,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm0,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hq_g : IntegrableOn (fun x => 3 * x ^ 2 * g x) (Icc (0 : ℝ) 1) volume := by
    refine Integrable.of_bound
      (((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).aestronglyMeasurable).mul hgm.aestronglyMeasurable)
      3 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hg0 x hx))]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith [hg0 x hx, hg1 x hx]
  have hq_ind : IntegrableOn (fun x => 3 * x ^ 2 * ind x) (Icc (0 : ℝ) 1) volume := by
    have hfun : (fun x : ℝ => 3 * x ^ 2 * ind x) =
        (Icc (0 : ℝ) m).indicator (fun x : ℝ => 3 * x ^ 2) := by
      ext x; by_cases hx : x ∈ Icc (0 : ℝ) m <;> simp [ind, hx]
    rw [hfun]
    exact ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).continuousOn.integrableOn_compact
      isCompact_Icc).indicator measurableSet_Icc
  have hnonneg : 0 ≤ ∫ x in Icc (0 : ℝ) 1, 3 * (x ^ 2 - m ^ 2) * (g x - ind x) := by
    refine setIntegral_nonneg measurableSet_Icc fun x hx => ?_
    by_cases hxm : x ≤ m
    · have hmem : x ∈ Icc (0 : ℝ) m := ⟨hx.1, hxm⟩
      have h1 : x ^ 2 - m ^ 2 ≤ 0 := by nlinarith [hx.1, hxm]
      have h2 : g x - ind x ≤ 0 := by simp [ind, hmem, hg1 x hx]
      nlinarith
    · push_neg at hxm
      have hnot : x ∉ Icc (0 : ℝ) m := fun h => by linarith [h.2]
      have h1 : 0 ≤ x ^ 2 - m ^ 2 := by nlinarith [hm0, hxm]
      have h2 : 0 ≤ g x - ind x := by simp [ind, hnot, hg0 x hx]
      nlinarith
  have hsplit : (∫ x in Icc (0 : ℝ) 1, 3 * (x ^ 2 - m ^ 2) * (g x - ind x)) =
      (∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * g x) - (∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * ind x) -
      3 * m ^ 2 * ((∫ x in Icc (0 : ℝ) 1, g x) - ∫ x in Icc (0 : ℝ) 1, ind x) := by
    have hfun : (fun x : ℝ => 3 * (x ^ 2 - m ^ 2) * (g x - ind x)) =
        fun x => (3 * x ^ 2 * g x - 3 * x ^ 2 * ind x) - 3 * m ^ 2 * (g x - ind x) := by
      ext x; ring
    have hsub1 : IntegrableOn (fun x => 3 * x ^ 2 * g x - 3 * x ^ 2 * ind x) (Icc (0 : ℝ) 1) volume :=
      hq_g.sub hq_ind
    have hsub2 : IntegrableOn (fun x => 3 * m ^ 2 * (g x - ind x)) (Icc (0 : ℝ) 1) volume :=
      (hgm.sub hind_int).const_mul (3 * m ^ 2)
    rw [hfun, integral_sub hsub1 hsub2, integral_sub hq_g hq_ind, integral_const_mul, integral_sub hgm hind_int]
  rw [hsplit, hind_q, hind_val] at hnonneg
  change 0 ≤ (∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * g x) - m ^ 3 - 3 * m ^ 2 * (m - m) at hnonneg
  linarith

private lemma hinge_exp_strict {a b lam : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hlam : 0 < lam) :
    let f : ℝ → ℝ := (Icc (0 : ℝ) b).indicator (fun x => Real.exp (-lam * max (x - a) 0))
    let μ : ℝ := ∫ x in Icc (0 : ℝ) 1, f x
    Phi f < μ + μ ^ 3 := by
  intro f μ
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  let a' : ℝ := a / b
  let lam' : ℝ := lam * b
  have ha'0 : 0 ≤ a' := div_nonneg ha0 hb0.le
  have ha'1 : a' < 1 := (div_lt_one hb0).mpr hab
  have hlam' : 0 < lam' := mul_pos hlam hb0
  let g : ℝ → ℝ := fun s => Real.exp (-lam' * max (s - a') 0)
  have hg_rel : ∀ s ∈ Icc (0 : ℝ) 1, g s = Real.exp (-lam * max (b * s - a) 0) := by
    intro s _
    simp only [g, lam', a']
    congr 1
    have hmax : b * max (s - a / b) 0 = max (b * s - a) 0 := by
      rw [mul_max_of_nonneg _ _ hb0.le, mul_zero, mul_sub, mul_div_cancel₀ _ hb0.ne']
    rw [← hmax]; ring
  have hscale : ∀ (F : ℝ → ℝ), Continuous F →
      (∫ x in Icc (0 : ℝ) 1, (Icc (0 : ℝ) b).indicator F x) =
      b * ∫ s in Icc (0 : ℝ) 1, F (b * s) := by
    intro F hF
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (Icc_subset_Icc_right hb1),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb0.le,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_mul_left F (a := (0 : ℝ)) (b := 1) hb0.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hmul := congrArg (b * ·) hcomp
    simpa [← mul_assoc, mul_inv_cancel₀ hb0.ne'] using hmul.symm
  let m : ℝ := ∫ s in Icc (0 : ℝ) 1, g s
  have hμ_eq : μ = b * m := by
    change (∫ x in Icc (0 : ℝ) 1, f x) = b * m
    rw [hscale _ (by fun_prop)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => (hg_rel s hs).symm
  have hcube_eq : (∫ x in Icc (0 : ℝ) 1, f x ^ 3) = b * ∫ s in Icc (0 : ℝ) 1, g s ^ 3 := by
    have hfun : (fun x => f x ^ 3) = (Icc (0 : ℝ) b).indicator (fun x => Real.exp (-lam * max (x - a) 0) ^ 3) := by
      ext x; by_cases hx : x ∈ Icc (0 : ℝ) b <;> simp [f, hx]
    rw [hfun, hscale _ (by fun_prop)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => by rw [hg_rel s hs]
  have hquad_eq : (∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * f x) =
      b ^ 3 * ∫ s in Icc (0 : ℝ) 1, 3 * s ^ 2 * g s := by
    have hfun : (fun x => 3 * x ^ 2 * f x) =
        (Icc (0 : ℝ) b).indicator (fun x => 3 * x ^ 2 * Real.exp (-lam * max (x - a) 0)) := by
      ext x; by_cases hx : x ∈ Icc (0 : ℝ) b <;> simp [f, hx]
    rw [hfun, hscale _ (by fun_prop)]
    have hrew : (∫ s in Icc (0 : ℝ) 1, 3 * (b * s) ^ 2 * Real.exp (-lam * max (b * s - a) 0)) =
        b ^ 2 * ∫ s in Icc (0 : ℝ) 1, 3 * s ^ 2 * g s := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      rw [hg_rel s hs]; ring
    rw [hrew]; ring
  have hPhi_f : Phi f = (∫ x in Icc (0 : ℝ) 1, f x ^ 3) + ∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * f x := by
    unfold Phi
    have h1 : IntegrableOn (fun x => f x ^ 3) (Icc (0 : ℝ) 1) volume := by
      have hfun : (fun x => f x ^ 3) =
          (Icc (0 : ℝ) b).indicator (fun x => Real.exp (-lam * max (x - a) 0) ^ 3) := by
        ext x; by_cases hx : x ∈ Icc (0 : ℝ) b <;> simp [f, hx]
      rw [hfun]
      exact ((by fun_prop : Continuous fun x => Real.exp (-lam * max (x - a) 0) ^ 3).continuousOn.integrableOn_compact
        isCompact_Icc).indicator measurableSet_Icc
    have h2 : IntegrableOn (fun x => 3 * x ^ 2 * f x) (Icc (0 : ℝ) 1) volume := by
      have hfun : (fun x => 3 * x ^ 2 * f x) =
          (Icc (0 : ℝ) b).indicator (fun x => 3 * x ^ 2 * Real.exp (-lam * max (x - a) 0)) := by
        ext x; by_cases hx : x ∈ Icc (0 : ℝ) b <;> simp [f, hx]
      rw [hfun]
      exact ((by fun_prop : Continuous fun x => 3 * x ^ 2 * Real.exp (-lam * max (x - a) 0)).continuousOn.integrableOn_compact
        isCompact_Icc).indicator measurableSet_Icc
    exact integral_add h1 h2
  have hPhi_g : Phi g = (∫ s in Icc (0 : ℝ) 1, g s ^ 3) + ∫ s in Icc (0 : ℝ) 1, 3 * s ^ 2 * g s := by
    unfold Phi
    exact integral_add
      ((by unfold g; fun_prop : Continuous fun s => g s ^ 3).continuousOn.integrableOn_compact isCompact_Icc)
      ((by unfold g; fun_prop : Continuous fun s => 3 * s ^ 2 * g s).continuousOn.integrableOn_compact isCompact_Icc)
  have hunit : Phi g < m + m ^ 3 := hinge_exp_strict_unit ha'0 ha'1 hlam'
  have hbath : m ^ 3 ≤ ∫ s in Icc (0 : ℝ) 1, 3 * s ^ 2 * g s := by
    refine bathtub_quad_ge (fun s _ => (Real.exp_pos _).le) (fun s _ => ?_)
      ((by unfold g; fun_prop : Continuous g).continuousOn.integrableOn_compact isCompact_Icc)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ _))
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hslack : μ + μ ^ 3 - Phi f =
      b * ((m - ∫ s in Icc (0 : ℝ) 1, g s ^ 3) -
        b ^ 2 * ((∫ s in Icc (0 : ℝ) 1, 3 * s ^ 2 * g s) - m ^ 3)) := by
    rw [hPhi_f, hμ_eq, hcube_eq, hquad_eq]; ring
  have hbracket : 0 < (m - ∫ s in Icc (0 : ℝ) 1, g s ^ 3) -
      b ^ 2 * ((∫ s in Icc (0 : ℝ) 1, 3 * s ^ 2 * g s) - m ^ 3) := by
    have hdiff : 0 ≤ (∫ s in Icc (0 : ℝ) 1, 3 * s ^ 2 * g s) - m ^ 3 := by linarith
    have hle : b ^ 2 * ((∫ s in Icc (0 : ℝ) 1, 3 * s ^ 2 * g s) - m ^ 3) ≤
        (∫ s in Icc (0 : ℝ) 1, 3 * s ^ 2 * g s) - m ^ 3 := by nlinarith
    linarith [hunit, hPhi_g]
  have hpos : 0 < μ + μ ^ 3 - Phi f := by rw [hslack]; exact mul_pos hb0 hbracket
  linarith

private lemma rect_slack {b c : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    let f : ℝ → ℝ := (Icc (0 : ℝ) b).indicator (fun _ => c)
    let μ : ℝ := ∫ x in Icc (0 : ℝ) 1, f x
    μ = b * c ∧ μ + μ ^ 3 - Phi f = b * c * (1 - b ^ 2) * (1 - c ^ 2) := by
  intro f μ
  have hsub : Icc (0 : ℝ) b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hb1
  have hμ : μ = b * c := by
    change (∫ x in Icc (0 : ℝ) 1, (Icc (0 : ℝ) b).indicator (fun _ => c) x) = b * c
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub, setIntegral_const]
    simp [Real.volume_real_Icc_of_le hb0.le]
  have hcube : (∫ x in Icc (0 : ℝ) 1, f x ^ 3) = b * c ^ 3 := by
    have hfun : (fun x => f x ^ 3) = (Icc (0 : ℝ) b).indicator (fun _ => c ^ 3) := by
      ext x; by_cases hx : x ∈ Icc (0 : ℝ) b <;> simp [f, hx]
    rw [hfun, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub, setIntegral_const]
    simp [Real.volume_real_Icc_of_le hb0.le]
  have hquad : (∫ x in Icc (0 : ℝ) 1, 3 * x ^ 2 * f x) = b ^ 3 * c := by
    have hfun : (fun x => 3 * x ^ 2 * f x) = (Icc (0 : ℝ) b).indicator (fun x => 3 * x ^ 2 * c) := by
      ext x; by_cases hx : x ∈ Icc (0 : ℝ) b <;> simp [f, hx]
    rw [hfun, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb0.le,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hPhi : Phi f = b * c ^ 3 + b ^ 3 * c := by
    unfold Phi
    have h1 : IntegrableOn (fun x => f x ^ 3) (Icc (0 : ℝ) 1) volume := by
      have hfun : (fun x => f x ^ 3) = (Icc (0 : ℝ) b).indicator (fun _ => c ^ 3) := by
        ext x; by_cases hx : x ∈ Icc (0 : ℝ) b <;> simp [f, hx]
      rw [hfun]; exact (integrableOn_const (hs := by simp)).indicator measurableSet_Icc
    have h2 : IntegrableOn (fun x => 3 * x ^ 2 * f x) (Icc (0 : ℝ) 1) volume := by
      have hfun : (fun x => 3 * x ^ 2 * f x) = (Icc (0 : ℝ) b).indicator (fun x => 3 * x ^ 2 * c) := by
        ext x; by_cases hx : x ∈ Icc (0 : ℝ) b <;> simp [f, hx]
      rw [hfun]
      exact ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2 * c).continuousOn.integrableOn_compact
        isCompact_Icc).indicator measurableSet_Icc
    rw [integral_add h1 h2, hcube, hquad]
  exact ⟨hμ, by rw [hμ, hPhi]; ring⟩

/-! ### Section 4: Two-component convex perturbation (no Radon measures needed!) -/

/-- If `s, t : ℝ → ℝ` are convex, nondecreasing, bounded in `[0, M]` on `Ioo 0 b`,
and `|α|, |β| ≤ 1`, `|γ| ≤ 1 / (4 * (M + 1))`, then
`x ↦ s x + t x - log (1 + γ * (α * s x + β * t x))` is convex, nondecreasing, and nonnegative
on `Ioo 0 b`. -/
private lemma perturb_convex_mono {b M α β γ : ℝ} {s t : ℝ → ℝ}
    (hM : 0 ≤ M) (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1 / (4 * (M + 1)))
    (hs0 : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ s x ∧ s x ≤ M)
    (ht0 : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ t x ∧ t x ≤ M)
    (hs_mono : MonotoneOn s (Ioo (0 : ℝ) b)) (ht_mono : MonotoneOn t (Ioo (0 : ℝ) b))
    (hs_conv : ConvexOn ℝ (Ioo (0 : ℝ) b) s) (ht_conv : ConvexOn ℝ (Ioo (0 : ℝ) b) t) :
    let ψ : ℝ → ℝ := fun x => s x + t x - Real.log (1 + γ * (α * s x + β * t x))
    (∀ x ∈ Ioo (0 : ℝ) b, (1 / 2 : ℝ) ≤ 1 + γ * (α * s x + β * t x)) ∧
    (∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ ψ x) ∧
    MonotoneOn ψ (Ioo (0 : ℝ) b) ∧
    ConvexOn ℝ (Ioo (0 : ℝ) b) ψ := by
  intro ψ
  have hMp : 0 < 4 * (M + 1) := by linarith
  have hγ4 : |γ| * (4 * (M + 1)) ≤ 1 := (le_div_iff₀ hMp).mp hγ
  have hγ_half : |γ| ≤ 1 / 4 := by nlinarith
  have hlin_bound : ∀ u v : ℝ, 0 ≤ u → u ≤ M → 0 ≤ v → v ≤ M →
      (1 / 2 : ℝ) ≤ 1 + γ * (α * u + β * v) := by
    intro u v hu0 huM hv0 hvM
    have h1 : |α * u + β * v| ≤ 2 * M := by
      calc |α * u + β * v| ≤ |α * u| + |β * v| := abs_add_le _ _
        _ = |α| * u + |β| * v := by rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg hv0]
        _ ≤ 1 * M + 1 * M := by nlinarith
        _ = 2 * M := by ring
    have h2 : |γ * (α * u + β * v)| ≤ 1 / 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg γ, h1, hγ4]
    linarith [(abs_le.mp h2).1]
  -- Coordinatewise monotonicity of F(u, v) = u + v - log(1 + γ(α u + β v)) on [0, M]^2
  have hF_mono : ∀ u1 u2 v1 v2 : ℝ,
      0 ≤ u1 → u1 ≤ u2 → u2 ≤ M → 0 ≤ v1 → v1 ≤ v2 → v2 ≤ M →
      u1 + v1 - Real.log (1 + γ * (α * u1 + β * v1)) ≤
        u2 + v2 - Real.log (1 + γ * (α * u2 + β * v2)) := by
    intro u1 u2 v1 v2 hu1 hu12 hu2 hv1 hv12 hv2
    set w1 := 1 + γ * (α * u1 + β * v1)
    set w2 := 1 + γ * (α * u2 + β * v2)
    have hw1 : (1 / 2 : ℝ) ≤ w1 := hlin_bound u1 v1 hu1 (le_trans hu12 hu2) hv1 (le_trans hv12 hv2)
    have hw2 : (1 / 2 : ℝ) ≤ w2 := hlin_bound u2 v2 (le_trans hu1 hu12) hu2 (le_trans hv1 hv12) hv2
    have hlog : Real.log w2 - Real.log w1 ≤ (w2 - w1) / w1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      calc Real.log (w2 / w1) ≤ w2 / w1 - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
        _ = (w2 - w1) / w1 := by field_simp [(by linarith : w1 ≠ 0)]
    have hdiff : w2 - w1 = γ * (α * (u2 - u1) + β * (v2 - v1)) := by dsimp only [w1, w2]; ring
    have habs : w2 - w1 ≤ (1 / 2 : ℝ) * ((u2 - u1) + (v2 - v1)) := by
      rw [hdiff]
      have h1 : γ * (α * (u2 - u1) + β * (v2 - v1)) ≤ |γ * (α * (u2 - u1) + β * (v2 - v1))| :=
        le_abs_self _
      have h2 : |α * (u2 - u1) + β * (v2 - v1)| ≤ (u2 - u1) + (v2 - v1) := by
        calc |α * (u2 - u1) + β * (v2 - v1)| ≤ |α * (u2 - u1)| + |β * (v2 - v1)| := abs_add_le _ _
          _ = |α| * (u2 - u1) + |β| * (v2 - v1) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu12), abs_of_nonneg (sub_nonneg.mpr hv12)]
          _ ≤ (u2 - u1) + (v2 - v1) := by nlinarith
      rw [abs_mul] at h1
      nlinarith [abs_nonneg γ, hγ_half]
    have hdiv : (w2 - w1) / w1 ≤ (u2 - u1) + (v2 - v1) := by
      rw [div_le_iff₀ (by linarith : 0 < w1)]
      nlinarith
    linarith
  refine ⟨fun x hx => hlin_bound (s x) (t x) (hs0 x hx).1 (hs0 x hx).2 (ht0 x hx).1 (ht0 x hx).2,
    fun x hx => ?_, fun x hx y hy hxy => ?_, ⟨convex_Ioo 0 b, fun x hx y hy p q hp hq hpq => ?_⟩⟩
  · have := hF_mono 0 (s x) 0 (t x) le_rfl (hs0 x hx).1 (hs0 x hx).2 le_rfl (ht0 x hx).1 (ht0 x hx).2
    simpa [ψ] using this
  · exact hF_mono (s x) (s y) (t x) (t y) (hs0 x hx).1 (hs_mono hx hy hxy) (hs0 y hy).2
      (ht0 x hx).1 (ht_mono hx hy hxy) (ht0 y hy).2
  · have hxy_mem : p • x + q • y ∈ Ioo (0 : ℝ) b := convex_Ioo 0 b hx hy hp hq hpq
    have hs_le : s (p * x + q * y) ≤ p * s x + q * s y := by
      simpa [smul_eq_mul] using hs_conv.2 hx hy hp hq hpq
    have ht_le : t (p * x + q * y) ≤ p * t x + q * t y := by
      simpa [smul_eq_mul] using ht_conv.2 hx hy hp hq hpq
    have hsu_le : p * s x + q * s y ≤ M := by nlinarith [(hs0 x hx).2, (hs0 y hy).2]
    have htu_le : p * t x + q * t y ≤ M := by nlinarith [(ht0 x hx).2, (ht0 y hy).2]
    have h1 := hF_mono (s (p * x + q * y)) (p * s x + q * s y) (t (p * x + q * y)) (p * t x + q * t y)
      (hs0 _ hxy_mem).1 hs_le hsu_le (ht0 _ hxy_mem).1 ht_le htu_le
    set wx := 1 + γ * (α * s x + β * t x)
    set wy := 1 + γ * (α * s y + β * t y)
    have hwx : 0 < wx := lt_of_lt_of_le (by norm_num) (hlin_bound _ _ (hs0 x hx).1 (hs0 x hx).2 (ht0 x hx).1 (ht0 x hx).2)
    have hwy : 0 < wy := lt_of_lt_of_le (by norm_num) (hlin_bound _ _ (hs0 y hy).1 (hs0 y hy).2 (ht0 y hy).1 (ht0 y hy).2)
    have hw_comb : 1 + γ * (α * (p * s x + q * s y) + β * (p * t x + q * t y)) = p * wx + q * wy := by
      dsimp only [wx, wy]; linear_combination -hpq
    have hlog_conc : p * Real.log wx + q * Real.log wy ≤ Real.log (p * wx + q * wy) := by
      simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hwx hwy hp hq hpq
    simp only [smul_eq_mul, ψ] at h1 ⊢
    rw [hw_comb] at h1
    linarith

/-- Elementary three-point secant monotonicity for a convex function on `Ioo 0 b`. -/
private lemma convex_secant_le {b : ℝ} {W : ℝ → ℝ} (hW : ConvexOn ℝ (Ioo (0 : ℝ) b) W)
    {u v w : ℝ} (hu : u ∈ Ioo (0 : ℝ) b) (hw : w ∈ Ioo (0 : ℝ) b) (huv : u < v) (hvw : v < w) :
    (W v - W u) / (v - u) ≤ (W w - W v) / (w - v) := by
  have huw : 0 < w - u := by linarith
  have h1 : 0 ≤ (w - v) / (w - u) := div_nonneg (by linarith) huw.le
  have h2 : 0 ≤ (v - u) / (w - u) := div_nonneg (by linarith) huw.le
  have hsum : (w - v) / (w - u) + (v - u) / (w - u) = 1 := by field_simp [huw.ne']; ring
  have hv_eq : ((w - v) / (w - u)) * u + ((v - u) / (w - u)) * w = v := by
    field_simp [huw.ne']; ring
  have hcv := hW.2 hu hw h1 h2 hsum
  simp only [smul_eq_mul, hv_eq] at hcv
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hmul := mul_le_mul_of_nonneg_left hcv huw.le
  have hlhs : (w - u) * (((w - v) / (w - u)) * W u + ((v - u) / (w - u)) * W w) =
      (w - v) * W u + (v - u) * W w := by field_simp [huw.ne']
  linarith

/-- Continuity of a convex function on an open interval `Ioo 0 b` via local Lipschitzness. -/
private lemma convexOn_Ioo_continuousOn {b : ℝ} {W : ℝ → ℝ} (hW : ConvexOn ℝ (Ioo (0 : ℝ) b) W) :
    ContinuousOn W (Ioo (0 : ℝ) b) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set r := min (x / 2) ((b - x) / 2) with hr_def
  have hr0 : 0 < r := lt_min (half_pos hx.1) (half_pos (by linarith [hx.2]))
  have hr1 : r ≤ x / 2 := min_le_left _ _
  have hr2 : r ≤ (b - x) / 2 := min_le_right _ _
  set aL := x - r with haL_def
  set aR := x + r with haR_def
  have haL : aL ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
  have haR : aR ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
  -- For any y with |y - x| < r/2, the slope |(W y - W x)/(y - x)| is bounded by
  -- L := max |(W x - W aL)/(x - aL)| |(W aR - W x)/(aR - x)| + 1!
  set sL := (W x - W aL) / (x - aL) with hsL_def
  set sR := (W aR - W x) / (aR - x) with hsR_def
  set L := max |sL| |sR| + 1 with hL_def
  have hL0 : 0 < L := by positivity
  refine ⟨min (r / 2) (ε / L), lt_min (half_pos hr0) (div_pos hε hL0), fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hyr : |y - x| < r / 2 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyε : |y - x| < ε / L := lt_of_lt_of_le hy (min_le_right _ _)
  have hy_Ioo : y ∈ Ioo (0 : ℝ) b := ⟨by linarith [(abs_lt.mp hyr).1], by linarith [(abs_lt.mp hyr).2]⟩
  have hlip : |W y - W x| ≤ L * |y - x| := by
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have h1 := convex_secant_le hW haL hx (by linarith [(abs_lt.mp hyr).1, haL_def]) hyx
      have h2 := convex_secant_le hW hy_Ioo haR hyx (by linarith [haR_def])
      have hlo : sL ≤ (W x - W y) / (x - y) := by
        have ha : (W y - W aL) / (y - aL) ≤ (W x - W y) / (x - y) := h1
        -- Also (W x - W aL)/(x - aL) ≤ (W x - W y)/(x - y)!
        rw [hsL_def, div_le_div_iff₀ (by linarith [haL_def]) (by linarith)]
        have h1' := (div_le_div_iff₀ (by linarith [haL_def, (abs_lt.mp hyr).1]) (by linarith)).mp h1
        have hcomb : (W x - W aL) * (x - y) = (W x - W y) * (x - aL) - ((W x - W y) * (y - aL) - (W y - W aL) * (x - y)) := by ring
        nlinarith
      have hhi : (W x - W y) / (x - y) ≤ sR := h2
      have hbd : |(W x - W y) / (x - y)| ≤ L := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le sL, le_max_left |sL| |sR|, hL_def]
        · linarith [le_abs_self sR, le_max_right |sL| |sR|, hL_def]
      have hrew : |W y - W x| = |(W x - W y) / (x - y)| * |y - x| := by
        rw [abs_div, abs_sub_comm y x, div_mul_cancel₀ _ (abs_pos.mpr (by linarith : x - y ≠ 0)).ne', abs_sub_comm]
      rw [hrew]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    · simp
    · have h1 := convex_secant_le hW haL hy_Ioo (by linarith [haL_def]) hxy
      have h2 := convex_secant_le hW hx haR hxy (by linarith [haR_def, (abs_lt.mp hyr).2])
      have hlo : sL ≤ (W y - W x) / (y - x) := h1
      have hhi : (W y - W x) / (y - x) ≤ sR := by
        have hb := (div_le_div_iff₀ (by linarith) (by linarith [haR_def, (abs_lt.mp hyr).2])).mp h2
        rw [hsR_def, div_le_div_iff₀ (by linarith) (by linarith [haR_def])]
        nlinarith
      have hbd : |(W y - W x) / (y - x)| ≤ L := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le sL, le_max_left |sL| |sR|, hL_def]
        · linarith [le_abs_self sR, le_max_right |sL| |sR|, hL_def]
      have hrew : |W y - W x| = |(W y - W x) / (y - x)| * |y - x| := by
        rw [abs_div, div_mul_cancel₀ _ (by linarith [abs_pos.mpr (by linarith : y - x ≠ 0)])]
      rw [hrew]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  have hlt : L * |y - x| < ε := (lt_div_iff₀' hL0).mp hyε
  linarith

/-- Split a convex nondecreasing function `W : Ioo 0 b → [0, ∞)` at a slope `M` where `y ↦ W y - M y`
attains its minimum at `xM ∈ Ioo 0 b`. -/
private lemma convex_slope_split_clean {b M xM : ℝ} {W : ℝ → ℝ}
    (hxM : xM ∈ Ioo (0 : ℝ) b)
    (hW0 : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ W x)
    (hWmono : MonotoneOn W (Ioo (0 : ℝ) b))
    (hWconv : ConvexOn ℝ (Ioo (0 : ℝ) b) W)
    (hM0 : 0 ≤ M)
    (hmin : ∀ y ∈ Ioo (0 : ℝ) b, W xM - M * xM ≤ W y - M * y) :
    let s : ℝ → ℝ := fun x => if x ≤ xM then W x else W xM + M * (x - xM)
    let r : ℝ → ℝ := fun x => if x ≤ xM then 0 else W x - W xM - M * (x - xM)
    (∀ x ∈ Ioo (0 : ℝ) b, s x + r x = W x) ∧
    (∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ s x ∧ s x ≤ W xM + M * b) ∧
    (∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ r x) ∧
    MonotoneOn s (Ioo (0 : ℝ) b) ∧
    MonotoneOn r (Ioo (0 : ℝ) b) ∧
    ConvexOn ℝ (Ioo (0 : ℝ) b) s ∧
    ConvexOn ℝ (Ioo (0 : ℝ) b) r := by
  intro s r
  have hsum : ∀ x ∈ Ioo (0 : ℝ) b, s x + r x = W x := by
    intro x _; dsimp only [s, r]; split_ifs <;> ring
  have hsec_left : ∀ u v : ℝ, u ∈ Ioo (0 : ℝ) b → v ∈ Ioo (0 : ℝ) b → u ≤ v → v ≤ xM →
      W v - W u ≤ M * (v - u) := by
    intro u v hu hv huv hvM
    rcases eq_or_lt_of_le huv with rfl | huv'
    · simp
    rcases eq_or_lt_of_le hvM with rfl | hvM'
    · linarith [hmin u hu]
    · have hslope := convex_secant_le hWconv hu hxM huv' hvM'
      have h1 : (W v - W u) * (xM - u) ≤ (W xM - W u) * (v - u) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at hslope; nlinarith
      have hminu : W xM - W u ≤ M * (xM - u) := by linarith [hmin u hu]
      nlinarith
  have hsec_right : ∀ u v : ℝ, u ∈ Ioo (0 : ℝ) b → v ∈ Ioo (0 : ℝ) b → xM ≤ u → u ≤ v →
      M * (v - u) ≤ W v - W u := by
    intro u v hu hv hMu huv
    rcases eq_or_lt_of_le huv with rfl | huv'
    · simp
    rcases eq_or_lt_of_le hMu with rfl | hMu'
    · linarith [hmin v hv]
    · have hslope := convex_secant_le hWconv hxM hv hMu' huv'
      have hminu : M ≤ (W u - W xM) / (u - xM) := by
        rw [le_div_iff₀ (by linarith)]; linarith [hmin u hu]
      exact (le_div_iff₀ (by linarith)).mp (le_trans hminu hslope)
  -- Key property of s: s(u) ≥ W(xM) + M*(u - xM) everywhere, AND s(u) ≤ W(u) everywhere!
  -- Even better: for ANY u, v ∈ Ioo 0 b with u ≤ v, s is convex iff for x < z < y:
  -- (s z - s x)/(z - x) ≤ (s y - s z)/(y - z), i.e., (y - z)*(s z - s x) ≤ (z - x)*(s y - s z)!
  -- Notice: s(u) = W(u) if u ≤ xM else W(xM) + M*(u - xM).
  -- For ANY u ≤ v in Ioo 0 b:
  -- - if v ≤ xM: (s v - s u) = W v - W u ≤ M*(v - u)
  -- - if xM ≤ u: (s v - s u) = M*(v - u)
  -- - if u ≤ xM ≤ v: s v - s u = (W xM - W u) + M*(v - xM) ≤ M*(v - u)!
  --Wait: s has slope ≤ M everywhere on (0, xM], and slope = M everywhere on [xM, b)!
  have hs_slope_le : ∀ u v : ℝ, u ∈ Ioo (0 : ℝ) b → v ∈ Ioo (0 : ℝ) b → u ≤ v →
      s v - s u ≤ M * (v - u) := by
    intro u v hu hv huv
    dsimp only [s]; split_ifs with h1 h2 h2
    · exact hsec_left u v hu hv huv h1
    · linarith
    · have := hsec_left u xM hu hxM h2 le_rfl
      linarith
    · ring_nf; exact le_rfl
  have hs_ge_lin : ∀ u : ℝ, u ∈ Ioo (0 : ℝ) b → W xM + M * (u - xM) ≤ s u := by
    intro u hu; dsimp only [s]; split_ifs with h
    · linarith [hmin u hu]
    · exact le_rfl
  have hs_conv : ConvexOn ℝ (Ioo (0 : ℝ) b) s := by
    refine ⟨convex_Ioo 0 b, fun x hx y hy p q hp hq hpq => ?_⟩
    wlog hxy : x ≤ y generalizing x y p q
    · have := this y hy x hx q p hq hp (by linarith) (le_of_not_ge hxy)
      simpa only [add_comm, smul_eq_mul] using this
    set z := p * x + q * y with hz_def
    have hz : z ∈ Ioo (0 : ℝ) b := convex_Ioo 0 b hx hy hp hq hpq
    simp only [smul_eq_mul, ← hz_def]
    by_cases hzM : z ≤ xM
    · by_cases hyM : y ≤ xM
      · have hxM' : x ≤ xM := le_trans hxy hyM
        simp only [s, hxM', hyM, hzM, ↓reduceIte]
        simpa [smul_eq_mul, ← hz_def] using hWconv.2 hx hy hp hq hpq
      · have hxM' : x ≤ xM := by
          by_contra h; push_neg at h
          have h1 : p * xM + q * xM = xM := by linear_combination xM * hpq
          have h2 : xM < p * x + q * y := by nlinarith
          linarith [hz_def]
        have h1 : s y = W xM + M * (y - xM) := by simp [s, hyM]
        have h2 : s x = W x := by simp [s, hxM']
        have h3 : s z = W z := by simp [s, hzM]
        rw [h1, h2, h3]
        rcases eq_or_lt_of_le hxM' with rfl | hxM_lt
        · have hyM_gt : x < y := not_le.mp hyM
          have hq0 : q = 0 := by
            by_contra hqne
            have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hqne)
            have h1 : p * x + q * x = x := by linear_combination x * hpq
            have h2 : x < p * x + q * y := by nlinarith
            linarith [hz_def]
          have hp1 : p = 1 := by linarith
          have hzx : z = x := by rw [hz_def, hq0, hp1]; ring
          rw [hzx, hq0, hp1]; ring_nf; exact le_rfl
        · set θ : ℝ := (xM - z) / (xM - x) with hθ_def
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
          have hθ1 : 0 ≤ 1 - θ := by
            have hxz : x ≤ z := by
              have h1 : p * x + q * x = x := by linear_combination x * hpq
              rw [hz_def]; nlinarith
            have : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          have hz_comb : z = θ * x + (1 - θ) * xM := by
            rw [hθ_def]; field_simp [(sub_pos.mpr hxM_lt).ne']; ring
          have hW_z : W z ≤ θ * W x + (1 - θ) * W xM := by
            have := hWconv.2 hx hxM hθ0 hθ1 (by ring)
            simpa [smul_eq_mul, ← hz_comb] using this
          have hrem : (p - θ) * W x + (q - (1 - θ)) * W xM + q * (M * (y - xM)) =
              q * (y - xM) / (xM - x) * (M * (xM - x) - (W xM - W x)) := by
            have h1t : 1 - θ = q * (y - x) / (xM - x) := by
              have hp_eq : p = 1 - q := by linarith
              have hne : xM - x ≠ 0 := (sub_pos.mpr hxM_lt).ne'
              rw [hθ_def, hz_def, hp_eq, one_sub_div hne]
              congr 1; ring
            have hpt : p - θ = q * (y - xM) / (xM - x) := by
              have : p - θ = (1 - θ) - q := by linarith
              rw [this, h1t]; field_simp [(by linarith : xM - x ≠ 0)]; ring
            have hqt : q - (1 - θ) = -(q * (y - xM) / (xM - x)) := by linarith
            rw [hpt, hqt]; field_simp [(sub_pos.mpr hxM_lt).ne']; ring
          have hpos : 0 ≤ q * (y - xM) / (xM - x) * (M * (xM - x) - (W xM - W x)) := by
            have h1 : 0 ≤ q * (y - xM) / (xM - x) :=
              div_nonneg (mul_nonneg hq (by linarith [not_le.mp hyM])) (by linarith)
            have h2 : 0 ≤ M * (xM - x) - (W xM - W x) := by
              linarith [hsec_left x xM hx hxM hxM' le_rfl]
            exact mul_nonneg h1 h2
          linarith
    · have hsz : s z = W xM + M * (z - xM) := by simp [s, hzM]
      have hlin : W xM + M * (z - xM) =
          p * (W xM + M * (x - xM)) + q * (W xM + M * (y - xM)) := by
        rw [hz_def]; linear_combination (M * xM - W xM) * hpq
      rw [hsz, hlin]
      nlinarith [hs_ge_lin x hx, hs_ge_lin y hy]
  -- Convexity of r: r(u) = 0 for u ≤ xM, and r(u) = W u - W xM - M*(u - xM) ≥ 0 for u > xM
  have hr_conv : ConvexOn ℝ (Ioo (0 : ℝ) b) r := by
    refine ⟨convex_Ioo 0 b, fun x hx y hy p q hp hq hpq => ?_⟩
    wlog hxy : x ≤ y generalizing x y p q
    · have := this y hy x hx q p hq hp (by linarith) (le_of_not_ge hxy)
      simpa only [add_comm, smul_eq_mul] using this
    set z := p * x + q * y with hz_def
    have hz : z ∈ Ioo (0 : ℝ) b := convex_Ioo 0 b hx hy hp hq hpq
    simp only [smul_eq_mul, ← hz_def]
    by_cases hzM : z ≤ xM
    · have hrz : r z = 0 := by simp [r, hzM]
      rw [hrz]
      have hrx : 0 ≤ r x := by dsimp only [r]; split_ifs; exact le_rfl; linarith [hmin x hx]
      have hry : 0 ≤ r y := by dsimp only [r]; split_ifs; exact le_rfl; linarith [hmin y hy]
      nlinarith
    · have hyM : ¬ (y ≤ xM) := by
        intro h
        have h1 : p * xM + q * xM = xM := by linear_combination xM * hpq
        have h2 : p * x + q * y ≤ xM := by nlinarith
        linarith [hz_def]
      have hrz : r z = W z - W xM - M * (z - xM) := by simp [r, hzM]
      have hry : r y = W y - W xM - M * (y - xM) := by simp [r, hyM]
      by_cases hxM' : x ≤ xM
      · have hrx : r x = 0 := by simp [r, hxM']
        rw [hrz, hrx, hry, mul_zero, zero_add]
        have hyM_pos : 0 < y - xM := by linarith [not_le.mp hyM]
        set θ : ℝ := (y - z) / (y - xM) with hθ_def
        have hzy : z ≤ y := by
          have h1 : p * y + q * y = y := by linear_combination y * hpq
          rw [hz_def]; nlinarith
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hyM_pos.le
        have hθ1 : 0 ≤ 1 - θ := by
          have : θ ≤ 1 := (div_le_one hyM_pos).mpr (by linarith [not_le.mp hzM])
          linarith
        have hz_comb : z = θ * xM + (1 - θ) * y := by
          rw [hθ_def]; field_simp [hyM_pos.ne']; ring
        have hWz : W z ≤ θ * W xM + (1 - θ) * W y := by
          have := hWconv.2 hxM hy hθ0 hθ1 (by ring)
          simpa [smul_eq_mul, ← hz_comb] using this
        have h1t_le_q : 1 - θ ≤ q := by
          have h1t : 1 - θ = (z - xM) / (y - xM) := by
            rw [hθ_def]; field_simp [hyM_pos.ne']; ring
          rw [h1t, div_le_iff₀ hyM_pos]
          have hp_eq : p = 1 - q := by linarith
          rw [hz_def, hp_eq]; nlinarith
        have hlin : W z - W xM - M * (z - xM) ≤ (1 - θ) * (W y - W xM - M * (y - xM)) := by
          have hzM_eq : z - xM = (1 - θ) * (y - xM) := by
            rw [hθ_def]; field_simp [hyM_pos.ne']; ring
          rw [hzM_eq]; linarith
        have hry_nn : 0 ≤ W y - W xM - M * (y - xM) := by linarith [hmin y hy]
        nlinarith
      · have hrx : r x = W x - W xM - M * (x - xM) := by simp [r, hxM']
        rw [hrz, hrx, hry]
        have hWz := hWconv.2 hx hy hp hq hpq
        simp only [smul_eq_mul, ← hz_def] at hWz
        have hlin : p * (W xM + M * (x - xM)) + q * (W xM + M * (y - xM)) =
            W xM + M * (z - xM) := by
          rw [hz_def]; linear_combination (W xM - M * xM) * hpq
        linarith
  have hs_bounds : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ s x ∧ s x ≤ W xM + M * b := by
    intro x hx; dsimp only [s]; split_ifs with h
    · exact ⟨hW0 x hx, by linarith [hWmono hx hxM h, hx.1, hx.2, mul_nonneg hM0 (le_trans hx.1.le hx.2.le)]⟩
    · refine ⟨by linarith [hW0 xM hxM, mul_nonneg hM0 (by linarith : 0 ≤ x - xM)], ?_⟩
      have : x - xM ≤ b := by linarith [hx.2, hxM.1]
      nlinarith
  have hr_nonneg : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ r x := by
    intro x hx; dsimp only [r]; split_ifs with h
    · exact le_rfl
    · linarith [hmin x hx]
  have hs_mono : MonotoneOn s (Ioo (0 : ℝ) b) := by
    intro x hx y hy hxy
    dsimp only [s]; split_ifs with h1 h2 h2
    · exact hWmono hx hy hxy
    · have := hWmono hx hxM h1
      have : 0 ≤ M * (y - xM) := mul_nonneg hM0 (by linarith)
      linarith
    · linarith
    · nlinarith
  have hr_mono : MonotoneOn r (Ioo (0 : ℝ) b) := by
    intro x hx y hy hxy
    dsimp only [r]; split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith [hmin y hy]
    · linarith
    · linarith [hsec_right x y hx hy (by linarith) hxy]
  exact ⟨hsum, hs_bounds, hr_nonneg, hs_mono, hr_mono, hs_conv, hr_conv⟩

/-- Every convex nondecreasing `W : Ioo 0 b → [0, ∞)` with `W(0+) = 0` either equals
`λ * max (x - a) 0` on `Ioo 0 b` (for some `a ∈ [0, b]` and `λ ≥ 0`), OR splits as
`W = W_rem + s + t` with `s, t` bounded, nonnegative, convex, nondecreasing, linearly independent
on `Ioo 0 b`, and `W_rem` nonnegative, convex, nondecreasing on `Ioo 0 b`. -/
private lemma decompose_convex_nonneg {b : ℝ} (hb : 0 < b) {W : ℝ → ℝ}
    (hW0 : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ W x)
    (hWmono : MonotoneOn W (Ioo (0 : ℝ) b))
    (hWconv : ConvexOn ℝ (Ioo (0 : ℝ) b) W)
    (hWzero : ∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) b, W x < ε) :
    (∃ a lam : ℝ, 0 ≤ a ∧ a ≤ b ∧ 0 ≤ lam ∧
      ∀ x ∈ Ioo (0 : ℝ) b, W x = lam * max (x - a) 0) ∨
    (∃ (s t Wrem : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ x ∈ Ioo (0 : ℝ) b, W x = Wrem x + s x + t x) ∧
      (∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ s x ∧ s x ≤ M) ∧
      (∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ t x ∧ t x ≤ M) ∧
      (∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ Wrem x) ∧
      MonotoneOn s (Ioo (0 : ℝ) b) ∧ MonotoneOn t (Ioo (0 : ℝ) b) ∧ MonotoneOn Wrem (Ioo (0 : ℝ) b) ∧
      ConvexOn ℝ (Ioo (0 : ℝ) b) s ∧ ConvexOn ℝ (Ioo (0 : ℝ) b) t ∧ ConvexOn ℝ (Ioo (0 : ℝ) b) Wrem ∧
      ∃ x₁ ∈ Ioo (0 : ℝ) b, ∃ x₂ ∈ Ioo (0 : ℝ) b, s x₁ > 0 ∧ t x₁ = 0 ∧ t x₂ > 0) := by
  by_cases hzero : ∀ x ∈ Ioo (0 : ℝ) b, W x = 0
  · exact Or.inl ⟨b, 0, hb.le, le_rfl, le_rfl, fun x hx => by simp [hzero x hx]⟩
  push_neg at hzero
  obtain ⟨x_pos, hx_pos, hWx_pos⟩ := hzero
  have hWx_gt : 0 < W x_pos := lt_of_le_of_ne (hW0 x_pos hx_pos) (Ne.symm hWx_pos)
  -- Define a = inf {x ∈ (0, b) : W x > 0}
  let S_pos : Set ℝ := {x ∈ Ioo (0 : ℝ) b | 0 < W x}
  have hS_ne : S_pos.Nonempty := ⟨x_pos, hx_pos, hWx_gt⟩
  have hS_bdd : BddBelow S_pos := ⟨0, fun _ hx => hx.1.1.le⟩
  let a : ℝ := sInf S_pos
  have ha0 : 0 ≤ a := le_csInf hS_ne fun _ hx => hx.1.1.le
  have ha_lt : a < b := lt_of_le_of_lt (csInf_le hS_bdd ⟨hx_pos, hWx_gt⟩) hx_pos.2
  have hW_pos_gt : ∀ x ∈ Ioo a b, 0 < W x := by
    intro x hx
    obtain ⟨y, hyS, hyx⟩ := exists_lt_of_csInf_lt hS_ne hx.1
    exact lt_of_lt_of_le hyS.2 (hWmono hyS.1 ⟨lt_of_le_of_lt ha0 hx.1, hx.2⟩ hyx.le)
  have hW_zero_lt : ∀ x ∈ Ioo (0 : ℝ) b, x < a → W x = 0 := by
    intro x hx hxa
    by_contra hne
    have hgt : 0 < W x := lt_of_le_of_ne (hW0 x hx) (Ne.symm hne)
    exact not_le_of_gt hxa (csInf_le hS_bdd ⟨hx, hgt⟩)
  have hW_cont : ContinuousOn W (Ioo (0 : ℝ) b) := convexOn_Ioo_continuousOn hWconv
  have hW_at_a : ∀ ha_pos : 0 < a, W a = 0 := by
    intro ha_pos
    have ha_mem : a ∈ Ioo (0 : ℝ) b := ⟨ha_pos, ha_lt⟩
    have htend : Tendsto W (𝓝[<] a) (𝓝 (W a)) :=
      (hW_cont.continuousAt (isOpen_Ioo.mem_nhds ha_mem)).tendsto.mono_left nhdsWithin_le_nhds
    have hzero_ev : ∀ᶠ x in 𝓝[<] a, W x = 0 := by
      have hmem : Ioo (0 : ℝ) a ∈ 𝓝[<] a := Ioo_mem_nhdsLT ha_pos
      filter_upwards [hmem] with x hx
      exact hW_zero_lt x ⟨hx.1, lt_trans hx.2 ha_lt⟩ hx.2
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h => h.symm))
  -- Check whether W has strictly increasing secant slopes on (a, b)
  by_cases hstrict : ∃ x₁ ∈ Ioo a b, ∃ x₂ ∈ Ioo a b, ∃ x₃ ∈ Ioo a b,
      x₁ < x₂ ∧ x₂ < x₃ ∧ (W x₂ - W x₁) / (x₂ - x₁) < (W x₃ - W x₂) / (x₃ - x₂)
  · right
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h23, hslope⟩ := hstrict
    have hx₁' : x₁ ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_lt ha0 hx₁.1, hx₁.2⟩
    have hx₂' : x₂ ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_lt ha0 hx₂.1, hx₂.2⟩
    have hx₃' : x₃ ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_lt ha0 hx₃.1, hx₃.2⟩
    set m₁ := (W x₂ - W x₁) / (x₂ - x₁) with hm₁_def
    set m₂ := (W x₃ - W x₂) / (x₃ - x₂) with hm₂_def
    set M₁ := (m₁ + m₂) / 2 with hM₁_def
    have hm₁_nn : 0 ≤ m₁ := div_nonneg (by linarith [hWmono hx₁' hx₂' h12.le]) (by linarith)
    have hM₁_pos : 0 < M₁ := by linarith
    have hsub13 : Icc x₁ x₃ ⊆ Ioo (0 : ℝ) b := fun y hy => ⟨lt_of_lt_of_le hx₁'.1 hy.1, lt_of_le_of_lt hy.2 hx₃'.2⟩
    have hg_cont : ContinuousOn (fun y => W y - M₁ * y) (Icc x₁ x₃) :=
      (hW_cont.mono hsub13).sub (continuous_const.mul continuous_id).continuousOn
    obtain ⟨xM, hxM_Icc, hxM_min⟩ := isCompact_Icc.exists_isMinOn ⟨x₂, h12.le, h23.le⟩ hg_cont
    have hxM : xM ∈ Ioo (0 : ℝ) b := hsub13 hxM_Icc
    have hxM_gt_a : a < xM := lt_of_lt_of_le hx₁.1 hxM_Icc.1
    have hg_x2_lt_x1 : W x₂ - M₁ * x₂ < W x₁ - M₁ * x₁ := by
      have : (W x₂ - W x₁) / (x₂ - x₁) < M₁ := by linarith
      have := (div_lt_iff₀ (by linarith : 0 < x₂ - x₁)).mp this
      linarith
    have hg_x2_lt_x3 : W x₂ - M₁ * x₂ < W x₃ - M₁ * x₃ := by
      have : M₁ < (W x₃ - W x₂) / (x₃ - x₂) := by linarith
      have := (lt_div_iff₀ (by linarith : 0 < x₃ - x₂)).mp this
      linarith
    have hxM_le_x2 : W xM - M₁ * xM ≤ W x₂ - M₁ * x₂ := hxM_min ⟨h12.le, h23.le⟩
    have hxM_ne1 : xM ≠ x₁ := by intro h; subst h; linarith
    have hxM_ne3 : xM ≠ x₃ := by intro h; subst h; linarith
    have hxM_lt3 : xM < x₃ := lt_of_le_of_ne hxM_Icc.2 hxM_ne3
    have hxM_gt1 : x₁ < xM := lt_of_le_of_ne hxM_Icc.1 (Ne.symm hxM_ne1)
    have hglobal : ∀ y ∈ Ioo (0 : ℝ) b, W xM - M₁ * xM ≤ W y - M₁ * y := by
      intro y hy
      by_cases hyI : y ∈ Icc x₁ x₃
      · exact hxM_min hyI
      · have hg_conv : ConvexOn ℝ (Ioo (0 : ℝ) b) (fun u => W u - M₁ * u) :=
          hWconv.sub ((concaveOn_id (convex_Ioo 0 b)).smul hM₁_pos.le)
        -- If y < x₁ < xM, write x₁ as convex combo of y and xM; if y > x₃ > xM, write x₃ as convex combo of xM and y
        rcases lt_or_gt_of_ne (show y ≠ xM from fun h => hyI (h ▸ hxM_Icc)) with hlt | hgt
        · have hy1 : y < x₁ := by by_contra h; push_neg at h; exact hyI ⟨h, le_trans hlt.le hxM_Icc.2⟩
          set θ := (xM - x₁) / (xM - y)
          have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
          have hθ1 : 0 < 1 - θ := by
            have : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            linarith
          have hx1_comb : x₁ = θ * y + (1 - θ) * xM := by
            dsimp only [θ]; field_simp [(by linarith : xM - y ≠ 0)]; ring
          have hcv := hg_conv.2 hy hxM hθ0.le hθ1.le (by ring)
          simp only [smul_eq_mul, ← hx1_comb] at hcv
          nlinarith
        · have hy3 : x₃ < y := by by_contra h; push_neg at h; exact hyI ⟨le_trans hxM_Icc.1 hgt.le, h⟩
          set θ := (y - x₃) / (y - xM)
          have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
          have hθ1 : 0 < 1 - θ := by
            have : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            linarith
          have hx3_comb : x₃ = θ * xM + (1 - θ) * y := by
            dsimp only [θ]; field_simp [(by linarith : y - xM ≠ 0)]; ring
          have hcv := hg_conv.2 hxM hy hθ0.le hθ1.le (by ring)
          simp only [smul_eq_mul, ← hx3_comb] at hcv
          nlinarith
    -- First split: W = s + r
    obtain ⟨hsum1, hs_bd, hr0, hs_mono, hr_mono, hs_conv, hr_conv⟩ :=
      convex_slope_split_clean hxM hW0 hWmono hWconv hM₁_pos.le hglobal
    let s : ℝ → ℝ := fun x => if x ≤ xM then W x else W xM + M₁ * (x - xM)
    let r : ℝ → ℝ := fun x => if x ≤ xM then 0 else W x - W xM - M₁ * (x - xM)
    have hr_x3_pos : 0 < r x₃ := by
      simp only [r, show ¬ (x₃ ≤ xM) by linarith, ↓reduceIte]
      linarith
    have hs_xM_pos : 0 < s xM := by
      simp only [s, le_rfl, ↓reduceIte]
      exact hW_pos_gt xM ⟨hxM_gt_a, hxM.2⟩
    have hr_xM_zero : r xM = 0 := by simp [r]
    -- Now ensure the second component t is ALSO bounded on (0, b)!
    set K : ℝ := r x₃ / (x₃ - xM) + 1
    have hK_pos : 0 < K := by positivity
    by_cases hslopeK : ∀ y ∈ Ioo x₃ b, r y - r x₃ ≤ K * (y - x₃)
    · refine ⟨s, r, fun _ => 0, max (W xM + M₁ * b) (r x₃ + K * b), by positivity,
        fun x hx => by linarith [hsum1 x hx],
        fun x hx => ⟨(hs_bd x hx).1, le_trans (hs_bd x hx).2 (le_max_left _ _)⟩,
        fun x hx => ⟨hr0 x hx, ?_⟩,
        fun _ _ => le_rfl, hs_mono, hr_mono, monotoneOn_const, hs_conv, hr_conv,
        convexOn_const 0 (convex_Ioo 0 b), xM, hxM, x₃, hx₃', hs_xM_pos, hr_xM_zero, hr_x3_pos⟩
      by_cases hy3 : x ≤ x₃
      · exact le_trans (hr_mono hx hx₃' hy3) (le_trans (by linarith [mul_nonneg hK_pos.le hb.le]) (le_max_right _ _))
      · push_neg at hy3
        have := hslopeK x ⟨hy3, hx.2⟩
        have : x - x₃ ≤ b := by linarith [hx.2, hx₃'.1]
        exact le_trans (by nlinarith) (le_max_right _ _)
    · push_neg at hslopeK
      obtain ⟨x₄, hx₄, hK_lt⟩ := hslopeK
      have hx₄' : x₄ ∈ Ioo (0 : ℝ) b := ⟨lt_trans hx₃'.1 hx₄.1, hx₄.2⟩
      have hr_cont : ContinuousOn r (Ioo (0 : ℝ) b) := convexOn_Ioo_continuousOn hr_conv
      have hsubM4 : Icc xM x₄ ⊆ Ioo (0 : ℝ) b := fun y hy => ⟨lt_of_lt_of_le hxM.1 hy.1, lt_of_le_of_lt hy.2 hx₄'.2⟩
      have hgr_cont : ContinuousOn (fun y => r y - K * y) (Icc xM x₄) :=
        (hr_cont.mono hsubM4).sub (continuous_const.mul continuous_id).continuousOn
      obtain ⟨xK, hxK_Icc, hxK_min⟩ := isCompact_Icc.exists_isMinOn ⟨x₃, hxM_lt3.le, hx₄.1.le⟩ hgr_cont
      have hxK : xK ∈ Ioo (0 : ℝ) b := hsubM4 hxK_Icc
      have hgr_x3_lt_xM : r x₃ - K * x₃ < r xM - K * xM := by
        rw [hr_xM_zero]
        have : K * (x₃ - xM) = r x₃ + (x₃ - xM) := by dsimp only [K]; field_simp [(by linarith : x₃ - xM ≠ 0)]
        linarith
      have hgr_x3_lt_x4 : r x₃ - K * x₃ < r x₄ - K * x₄ := by linarith
      have hxK_le3 : r xK - K * xK ≤ r x₃ - K * x₃ := hxK_min ⟨hxM_lt3.le, hx₄.1.le⟩
      have hxK_gtM : xM < xK := lt_of_le_of_ne hxK_Icc.1 (fun h => by subst h; linarith)
      have hxK_lt4 : xK < x₄ := lt_of_le_of_ne hxK_Icc.2 (fun h => by subst h; linarith)
      have hglobal2 : ∀ y ∈ Ioo (0 : ℝ) b, r xK - K * xK ≤ r y - K * y := by
        intro y hy
        by_cases hyI : y ∈ Icc xM x₄
        · exact hxK_min hyI
        · have hgr_conv : ConvexOn ℝ (Ioo (0 : ℝ) b) (fun u => r u - K * u) :=
            hr_conv.sub ((concaveOn_id (convex_Ioo 0 b)).smul hK_pos.le)
          rcases lt_or_gt_of_ne (show y ≠ xK from fun h => hyI (h ▸ hxK_Icc)) with hlt | hgt
          · have hyM : y < xM := by by_contra h; push_neg at h; exact hyI ⟨h, le_trans hlt.le hxK_Icc.2⟩
            set θ := (xK - xM) / (xK - y)
            have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
            have hθ1 : 0 < 1 - θ := by have : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
            have hxM_comb : xM = θ * y + (1 - θ) * xK := by
              dsimp only [θ]; field_simp [(by linarith : xK - y ≠ 0)]; ring
            have hcv := hgr_conv.2 hy hxK hθ0.le hθ1.le (by ring)
            simp only [smul_eq_mul, ← hxM_comb] at hcv
            nlinarith
          · have hy4 : x₄ < y := by by_contra h; push_neg at h; exact hyI ⟨le_trans hxK_Icc.1 hgt.le, h⟩
            set θ := (y - x₄) / (y - xK)
            have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
            have hθ1 : 0 < 1 - θ := by have : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
            have hx4_comb : x₄ = θ * xK + (1 - θ) * y := by
              dsimp only [θ]; field_simp [(by linarith : y - xK ≠ 0)]; ring
            have hcv := hgr_conv.2 hxK hy hθ0.le hθ1.le (by ring)
            simp only [smul_eq_mul, ← hx4_comb] at hcv
            nlinarith
      obtain ⟨hsum2, ht_bd, hrem0, ht_mono, hrem_mono, ht_conv, hrem_conv⟩ :=
        convex_slope_split_clean hxK hr0 hr_mono hr_conv hK_pos.le hglobal2
      let t : ℝ → ℝ := fun x => if x ≤ xK then r x else r xK + K * (x - xK)
      let Wrem : ℝ → ℝ := fun x => if x ≤ xK then 0 else r x - r xK - K * (x - xK)
      have ht_xM_zero : t xM = 0 := by simp [t, hxK_gtM.le, hr_xM_zero]
      have ht_x4_pos : 0 < t x₄ := by
        simp only [t, show ¬ (x₄ ≤ xK) by linarith, ↓reduceIte]
        have := hr0 xK hxK
        nlinarith
      refine ⟨s, t, Wrem, max (W xM + M₁ * b) (r xK + K * b),
        le_trans (add_nonneg (hW0 xM hxM) (mul_nonneg hM₁_pos.le hb.le)) (le_max_left _ _),
        fun x hx => by linarith [hsum1 x hx, hsum2 x hx],
        fun x hx => ⟨(hs_bd x hx).1, le_trans (hs_bd x hx).2 (le_max_left _ _)⟩,
        fun x hx => ⟨(ht_bd x hx).1, le_trans (ht_bd x hx).2 (le_max_right _ _)⟩,
        hrem0, hs_mono, ht_mono, hrem_mono, hs_conv, ht_conv, hrem_conv,
        xM, hxM, x₄, hx₄', hs_xM_pos, ht_xM_zero, ht_x4_pos⟩
  · -- Not hstrict: all secant slopes on (a, b) are equal (since W is convex, slopes are monotone!)
    left
    push_neg at hstrict
    -- For any a < x₁ < x₂ < x₃ < b, slope(x₁,x₂) ≤ slope(x₂,x₃) by convexity AND ≥ by hstrict, so equal!
    have hslope_eq : ∀ x₁ x₂ x₃ : ℝ, x₁ ∈ Ioo a b → x₂ ∈ Ioo a b → x₃ ∈ Ioo a b →
        x₁ < x₂ → x₂ < x₃ → (W x₂ - W x₁) / (x₂ - x₁) = (W x₃ - W x₂) / (x₃ - x₂) := by
      intro x₁ x₂ x₃ hx₁ hx₂ hx₃ h12 h23
      have hx₁' : x₁ ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_lt ha0 hx₁.1, hx₁.2⟩
      have hx₂' : x₂ ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_lt ha0 hx₂.1, hx₂.2⟩
      have hx₃' : x₃ ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_lt ha0 hx₃.1, hx₃.2⟩
      exact le_antisymm (convex_secant_le hWconv hx₁' hx₃' h12 h23)
        (hstrict x₁ hx₁ x₂ hx₂ x₃ hx₃ h12 h23)
    set u := (2 * a + b) / 3 with hu_def
    set v := (a + 2 * b) / 3 with hv_def
    have hu : u ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hv : v ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have huv : u < v := by linarith
    set lam := (W v - W u) / (v - u) with hlam_def
    have hlam0 : 0 ≤ lam := div_nonneg
      (by linarith [hWmono ⟨lt_of_le_of_lt ha0 hu.1, hu.2⟩ ⟨lt_of_le_of_lt ha0 hv.1, hv.2⟩ huv.le])
      (by linarith)
    -- W is affine with slope lam on all of (a, b): W x - W u = lam * (x - u)
    have haff : ∀ x ∈ Ioo a b, W x = W u + lam * (x - u) := by
      intro x hx
      rcases lt_trichotomy x u with hxu | rfl | hux
      · have heq := hslope_eq x u v hx hu hv hxu huv
        have : W u - W x = lam * (u - x) := by
          dsimp only [lam]; rw [← heq]; field_simp [(by linarith : u - x ≠ 0)]
        linarith
      · simp
      · rcases lt_trichotomy x v with hxv | rfl | hvx
        · have heq := hslope_eq u x v hu hx hv hux hxv
          -- (W x - W u)/(x - u) = (W v - W x)/(v - x) = (W v - W u)/(v - u) = lam
          have h1 : (W x - W u) * (v - x) = (W v - W x) * (x - u) := by
            have := heq; field_simp [(by linarith : x - u ≠ 0), (by linarith : v - x ≠ 0)] at this
            linarith
          have h2 : (W x - W u) * (v - u) = (W v - W u) * (x - u) := by linarith
          have h3 : W x - W u = lam * (x - u) := by
            dsimp only [lam]; field_simp [(by linarith : v - u ≠ 0)]; linarith
          linarith
        · dsimp only [lam]; field_simp [(by linarith : v - u ≠ 0)]; ring
        · have heq := hslope_eq u v x hu hv hx huv hvx
          have h1 : W x - W v = lam * (x - v) := by
            dsimp only [lam]; rw [heq]; field_simp [(by linarith : x - v ≠ 0)]
          have h2 : W v - W u = lam * (v - u) := by
            dsimp only [lam]; field_simp [(by linarith : v - u ≠ 0)]
          linarith
    -- Compute the constant W u - lam * u = -lam * a (because W(a+) = 0!)
    have hconst : W u - lam * u = -lam * a := by
      by_cases ha_pos : 0 < a
      · have htend : Tendsto W (𝓝[>] a) (𝓝 (W a)) :=
          (hW_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨ha_pos, ha_lt⟩)).tendsto.mono_left
            nhdsWithin_le_nhds
        have hl : Tendsto (fun x => W u + lam * (x - u)) (𝓝[>] a) (𝓝 (W u + lam * (a - u))) :=
          ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
        have heq_ev : ∀ᶠ x in 𝓝[>] a, W x = W u + lam * (x - u) := by
          filter_upwards [Ioo_mem_nhdsGT ha_lt] with x hx
          exact haff x hx
        have hlim : W a = W u + lam * (a - u) := tendsto_nhds_unique htend (hl.congr' (heq_ev.mono fun _ h => h.symm))
        rw [hW_at_a ha_pos] at hlim; linarith
      · have ha_eq0 : a = 0 := le_antisymm (le_of_not_gt ha_pos) ha0
        have hle0 : W u - lam * u ≤ 0 := by
          by_contra hpos; push_neg at hpos
          obtain ⟨x, hx, hWx⟩ := hWzero (W u - lam * u) hpos
          have hx_aff := haff x (by rw [ha_eq0]; exact hx)
          have : 0 ≤ lam * x := mul_nonneg hlam0 hx.1.le
          linarith
        have hge0 : 0 ≤ W u - lam * u := by
          by_contra hneg; push_neg at hneg
          set δ := min (b / 2) (-(W u - lam * u) / (2 * (lam + 1))) with hδ_def
          have hδ0 : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
          have hδ_mem : δ ∈ Ioo (0 : ℝ) b := ⟨hδ0, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
          have hWδ := hW0 δ hδ_mem
          have haffδ := haff δ (by rw [ha_eq0]; exact hδ_mem)
          have hδ2 : δ ≤ -(W u - lam * u) / (2 * (lam + 1)) := min_le_right _ _
          have hmul : lam * δ < -(W u - lam * u) := by
            have h1 : δ * (2 * (lam + 1)) ≤ -(W u - lam * u) := (le_div_iff₀ (by linarith)).mp hδ2
            nlinarith
          linarith
        rw [ha_eq0]; linarith
    refine ⟨a, lam, ha0, ha_lt.le, hlam0, fun x hx => ?_⟩
    rcases lt_trichotomy x a with hxa | rfl | hax
    · rw [hW_zero_lt x hx hxa, max_eq_right (by linarith), mul_zero]
    · rw [hW_at_a hx.1, sub_self, max_self, mul_zero]
    · rw [haff x ⟨hax, hx.2⟩, max_eq_left (by linarith)]
      linarith

set_option maxHeartbeats 800000 in
/-- Any maximizer `f` of `Phi` over `{g : Admissible g ∧ ∫ g = μ}` (with `0 < μ < 1`)
cannot have two linearly independent convex bounded perturbations on its positive interior,
hence is a.e. equal to a rectangle `c * 1_{[0, b]}` or a hinge-exponential `exp(-λ (x-a)_+) 1_{[0, b]}`. -/
private lemma maximizer_classification {f : ℝ → ℝ} (hf : Admissible f)
    (hμ0 : 0 < ∫ x in Icc (0 : ℝ) 1, f x) (hμ1 : (∫ x in Icc (0 : ℝ) 1, f x) < 1)
    (hmax : ∀ g, Admissible g → (∫ x in Icc (0 : ℝ) 1, g x) = (∫ x in Icc (0 : ℝ) 1, f x) →
      Phi g ≤ Phi f) :
    (∃ b c : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = (Icc (0 : ℝ) b).indicator (fun _ => c) x) ∨
    (∃ a b lam : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 < lam ∧
      ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
        f x = (Icc (0 : ℝ) b).indicator (fun t => Real.exp (-lam * max (t - a) 0)) x) := by
  let S_pos : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | 0 < f x}
  have hS_ne : S_pos.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hf0 : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := fun x hx =>
      le_antisymm (not_lt.mp fun hgt => by
        have : x ∈ S_pos := ⟨hx, hgt⟩; rw [h] at this; exact this) (hf.1 x hx).1
    have hzero : (∫ x in Icc (0 : ℝ) 1, f x) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Icc fun x hx => hf0 x hx, integral_zero]
    linarith
  have hS_bdd : BddAbove S_pos := ⟨1, fun _ hx => hx.1.2⟩
  let b : ℝ := sSup S_pos
  have hb1 : b ≤ 1 := csSup_le hS_ne fun _ hx => hx.1.2
  have hb0 : 0 < b := by
    by_contra h; push_neg at h
    have hb_eq0 : b ≤ 0 := h
    have hf_ae0 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = 0 := by
      have hne0 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hnull : volume ({(0 : ℝ), (1 : ℝ)} : Set ℝ) = 0 :=
          Set.Finite.measure_zero ((Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)) volume
        have hcompl : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) ∧ x ≠ (1 : ℝ) := by
          rw [ae_iff]
          refine measure_mono_null (fun x hx => ?_) hnull
          simp only [mem_setOf_eq, not_and_or, not_not] at hx
          rcases hx with rfl | rfl <;> simp
        filter_upwards [hcompl] with x ⟨hx0, hx1⟩ hxI
        exact ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx0), lt_of_le_of_ne hxI.2 hx1⟩
      filter_upwards [hne0] with x hx
      by_contra hne
      have hgt : 0 < f x := lt_of_le_of_ne (hf.1 x ⟨hx.1.le, hx.2.le⟩).1 (Ne.symm hne)
      have := le_csSup hS_bdd ⟨⟨hx.1.le, hx.2.le⟩, hgt⟩
      linarith [hx.1]
    have hzero : (∫ x in Icc (0 : ℝ) 1, f x) = 0 := by
      rw [integral_congr_ae hf_ae0, integral_zero]
    linarith
  have hf_pos : ∀ x ∈ Ioo (0 : ℝ) b, 0 < f x := by
    intro x hx
    obtain ⟨y, hyS, hxy⟩ := exists_lt_of_lt_csSup hS_ne hx.2
    exact lt_of_lt_of_le hyS.2 (hf.2.1 ⟨hx.1.le, le_trans hx.2.le hb1⟩ hyS.1 hxy.le)
  have hf_zero_gt : ∀ x ∈ Icc (0 : ℝ) 1, b < x → f x = 0 := by
    intro x hx hbx
    by_contra hne
    have hgt : 0 < f x := lt_of_le_of_ne (hf.1 x hx).1 (Ne.symm hne)
    exact not_le_of_gt hbx (le_csSup hS_bdd ⟨hx, hgt⟩)
  -- Define V(x) = -log(f x) on (0, b): nonnegative, monotone, convex
  let V : ℝ → ℝ := fun x => -Real.log (f x)
  have hV0 : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ V x := fun x hx =>
    neg_nonneg.mpr (Real.log_nonpos (hf_pos x hx).le (hf.1 x ⟨hx.1.le, le_trans hx.2.le hb1⟩).2)
  have hVmono : MonotoneOn V (Ioo (0 : ℝ) b) := by
    intro x hx y hy hxy
    simp only [V, neg_le_neg_iff]
    exact Real.log_le_log (hf_pos y hy)
      (hf.2.1 ⟨hx.1.le, le_trans hx.2.le hb1⟩ ⟨hy.1.le, le_trans hy.2.le hb1⟩ hxy)
  have hVconv : ConvexOn ℝ (Ioo (0 : ℝ) b) V := by
    refine ⟨convex_Ioo 0 b, fun x hx y hy p q hp hq hpq => ?_⟩
    rcases eq_or_lt_of_le hp with rfl | hp'
    · have hq1 : q = 1 := by linarith
      simp [hq1]
    rcases eq_or_lt_of_le hq with rfl | hq'
    · have hp1 : p = 1 := by linarith
      simp [hp1]
    have hp_lt1 : p < 1 := by linarith
    have hq_eq : q = 1 - p := by linarith
    have hq_lt1 : q < 1 := by linarith
    have hlc := hf.2.2 x ⟨hx.1.le, le_trans hx.2.le hb1⟩ y ⟨hy.1.le, le_trans hy.2.le hb1⟩ q hq' hq_lt1
    have h1q : 1 - q = p := by linarith
    rw [h1q] at hlc
    have hxy_mem : p * x + q * y ∈ Ioo (0 : ℝ) b := convex_Ioo 0 b hx hy hp hq hpq
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hf_pos x hx) p)
      (Real.rpow_pos_of_pos (hf_pos y hy) q)) hlc
    rw [Real.log_mul (Real.rpow_pos_of_pos (hf_pos x hx) p).ne'
      (Real.rpow_pos_of_pos (hf_pos y hy) q).ne',
      Real.log_rpow (hf_pos x hx), Real.log_rpow (hf_pos y hy)] at hlog
    simp only [V, smul_eq_mul]; linarith
  -- Split off a₀ = sInf (V '' Ioo 0 b) ≥ 0
  have hV_ne : (V '' Ioo (0 : ℝ) b).Nonempty := ⟨V (b / 2), b / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hV_bdd : BddBelow (V '' Ioo (0 : ℝ) b) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hV0 x hx⟩
  let a₀ : ℝ := sInf (V '' Ioo (0 : ℝ) b)
  have ha₀_nn : 0 ≤ a₀ := le_csInf hV_ne (by rintro _ ⟨x, hx, rfl⟩; exact hV0 x hx)
  let W : ℝ → ℝ := fun x => V x - a₀
  have hW0 : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ W x := fun x hx =>
    sub_nonneg.mpr (csInf_le hV_bdd ⟨x, hx, rfl⟩)
  have hWmono : MonotoneOn W (Ioo (0 : ℝ) b) := fun x hx y hy hxy =>
    sub_le_sub_right (hVmono hx hy hxy) a₀
  have hWconv : ConvexOn ℝ (Ioo (0 : ℝ) b) W := hVconv.sub (concaveOn_const a₀ (convex_Ioo 0 b))
  have hWzero : ∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) b, W x < ε := by
    intro ε hε
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hV_ne (lt_add_of_pos_right a₀ hε)
    exact ⟨x, hx, by dsimp only [W]; linarith⟩
  -- Helper: given two bounded convex nondecreasing s, t on (0, b) with V - s - t convex/mono/nonneg
  -- and points x₁, x₂ ∈ (0, b) with s x₁ > 0, t x₁ = 0, t x₂ > 0, derive contradiction with hmax!
  have hno_perturb : ∀ (s t Vrem : ℝ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x ∈ Ioo (0 : ℝ) b, V x = Vrem x + s x + t x) →
      (∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ s x ∧ s x ≤ M) →
      (∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ t x ∧ t x ≤ M) →
      (∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ Vrem x) →
      MonotoneOn s (Ioo (0 : ℝ) b) → MonotoneOn t (Ioo (0 : ℝ) b) → MonotoneOn Vrem (Ioo (0 : ℝ) b) →
      ConvexOn ℝ (Ioo (0 : ℝ) b) s → ConvexOn ℝ (Ioo (0 : ℝ) b) t → ConvexOn ℝ (Ioo (0 : ℝ) b) Vrem →
      ∀ (x₁ : ℝ), x₁ ∈ Ioo (0 : ℝ) b → ∀ (x₂ : ℝ), x₂ ∈ Ioo (0 : ℝ) b →
      0 < s x₁ → 0 < t x₂ → s x₁ * t x₂ ≠ s x₂ * t x₁ → False := by
    intro s t Vrem M hM hVeq hs0 ht0 hVr0 hsm htm hVrm hsc htc hVrc x₁ hx₁ x₂ hx₂ hs1 ht2 hdet
    have hscont : ContinuousOn s (Ioo (0 : ℝ) b) := convexOn_Ioo_continuousOn hsc
    have htcont : ContinuousOn t (Ioo (0 : ℝ) b) := convexOn_Ioo_continuousOn htc
    have hVcont : ContinuousOn V (Ioo (0 : ℝ) b) := convexOn_Ioo_continuousOn hVconv
    have hfcont : ContinuousOn f (Ioo (0 : ℝ) b) := by
      have hfeq : EqOn f (fun x => Real.exp (-V x)) (Ioo (0 : ℝ) b) := fun x hx => by
        simp only [V, neg_neg, Real.exp_log (hf_pos x hx)]
      exact (Real.continuous_exp.comp_continuousOn hVcont.neg).congr hfeq
    -- Integrability of f*s and f*t on Ioo 0 b
    have hfs_int : IntegrableOn (fun x => f x * s x) (Ioo (0 : ℝ) b) volume := by
      refine Integrable.of_bound
        ((hfcont.mul hscont).aestronglyMeasurable measurableSet_Ioo) M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_pos x hx).le (hs0 x hx).1)]
      nlinarith [(hf.1 x ⟨hx.1.le, le_trans hx.2.le hb1⟩).2, (hs0 x hx).1, (hs0 x hx).2]
    have hft_int : IntegrableOn (fun x => f x * t x) (Ioo (0 : ℝ) b) volume := by
      refine Integrable.of_bound
        ((hfcont.mul htcont).aestronglyMeasurable measurableSet_Ioo) M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_pos x hx).le (ht0 x hx).1)]
      nlinarith [(hf.1 x ⟨hx.1.le, le_trans hx.2.le hb1⟩).2, (ht0 x hx).1, (ht0 x hx).2]
    set I_s := ∫ x in Ioo (0 : ℝ) b, f x * s x
    set I_t := ∫ x in Ioo (0 : ℝ) b, f x * t x
    have hIs_nn : 0 ≤ I_s := setIntegral_nonneg measurableSet_Ioo fun x hx =>
      mul_nonneg (hf_pos x hx).le (hs0 x hx).1
    have hIt_nn : 0 ≤ I_t := setIntegral_nonneg measurableSet_Ioo fun x hx =>
      mul_nonneg (hf_pos x hx).le (ht0 x hx).1
    -- Both I_s and I_t are strictly positive (since f*s > 0 at x₁ and f*t > 0 at x₂ and continuous!)
    have hIs_pos : 0 < I_s := by
      have hfs_pos : 0 < f x₁ * s x₁ := mul_pos (hf_pos x₁ hx₁) hs1
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp
        ((hfcont.mul hscont).continuousAt (isOpen_Ioo.mem_nhds hx₁)) ((f x₁ * s x₁) / 2) (half_pos hfs_pos)
      set r := min (δ / 2) (min (x₁ / 2) ((b - x₁) / 2))
      have hr0 : 0 < r := lt_min (half_pos hδ0) (lt_min (half_pos hx₁.1) (half_pos (by linarith [hx₁.2])))
      have hsub : Ioo (x₁ - r) (x₁ + r) ⊆ Ioo (0 : ℝ) b := fun x hx => by
        have hr1 : r ≤ x₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr2 : r ≤ (b - x₁) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hmono := setIntegral_mono_set hfs_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => mul_nonneg (hf_pos x hx).le (hs0 x hx).1)
        (Eventually.of_forall hsub)
      have hlow : (f x₁ * s x₁ / 2) * (2 * r) ≤ ∫ x in Ioo (x₁ - r) (x₁ + r), f x * s x := by
        have hconst : (∫ _x in Ioo (x₁ - r) (x₁ + r), (f x₁ * s x₁ / 2)) = (f x₁ * s x₁ / 2) * (2 * r) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (hs := by simp))
          (hfs_int.mono_set hsub) measurableSet_Ioo fun x hx => ?_
        have hdist : dist x x₁ < δ := by
          rw [Real.dist_eq, abs_lt]
          have hrδ : r ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hx.1, hx.2, hrδ, hδ0]
        have := hδ hdist
        rw [Real.dist_eq, abs_lt] at this
        change -(f x₁ * s x₁ / 2) < f x * s x - f x₁ * s x₁ ∧ _ at this
        linarith
      have hpos_low : 0 < (f x₁ * s x₁ / 2) * (2 * r) := by positivity
      exact lt_of_lt_of_le hpos_low (le_trans hlow hmono)
    have hIt_pos : 0 < I_t := by
      have hft_pos : 0 < f x₂ * t x₂ := mul_pos (hf_pos x₂ hx₂) ht2
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp
        ((hfcont.mul htcont).continuousAt (isOpen_Ioo.mem_nhds hx₂)) ((f x₂ * t x₂) / 2) (half_pos hft_pos)
      set r := min (δ / 2) (min (x₂ / 2) ((b - x₂) / 2))
      have hr0 : 0 < r := lt_min (half_pos hδ0) (lt_min (half_pos hx₂.1) (half_pos (by linarith [hx₂.2])))
      have hsub : Ioo (x₂ - r) (x₂ + r) ⊆ Ioo (0 : ℝ) b := fun x hx => by
        have hr1 : r ≤ x₂ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr2 : r ≤ (b - x₂) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hmono := setIntegral_mono_set hft_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => mul_nonneg (hf_pos x hx).le (ht0 x hx).1)
        (Eventually.of_forall hsub)
      have hlow : (f x₂ * t x₂ / 2) * (2 * r) ≤ ∫ x in Ioo (x₂ - r) (x₂ + r), f x * t x := by
        have hconst : (∫ _x in Ioo (x₂ - r) (x₂ + r), (f x₂ * t x₂ / 2)) = (f x₂ * t x₂ / 2) * (2 * r) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (hs := by simp))
          (hft_int.mono_set hsub) measurableSet_Ioo fun x hx => ?_
        have hdist : dist x x₂ < δ := by
          rw [Real.dist_eq, abs_lt]
          have hrδ : r ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hx.1, hx.2, hrδ, hδ0]
        have := hδ hdist
        rw [Real.dist_eq, abs_lt] at this
        change -(f x₂ * t x₂ / 2) < f x * t x - f x₂ * t x₂ ∧ _ at this
        linarith
      have hpos_low : 0 < (f x₂ * t x₂ / 2) * (2 * r) := by positivity
      exact lt_of_lt_of_le hpos_low (le_trans hlow hmono)
    -- Choose α, β with |α|, |β| ≤ 1, α > 0, β < 0, and α * I_s + β * I_t = 0!
    set D := max I_s I_t
    have hD_pos : 0 < D := lt_of_lt_of_le hIs_pos (le_max_left _ _)
    set α := I_t / D
    set β := -(I_s / D)
    have hα_pos : 0 < α := div_pos hIt_pos hD_pos
    have hα1 : |α| ≤ 1 := by
      rw [abs_of_pos hα_pos]; exact (div_le_one hD_pos).mpr (le_max_right _ _)
    have hβ1 : |β| ≤ 1 := by
      rw [abs_neg, abs_of_pos (div_pos hIs_pos hD_pos)]; exact (div_le_one hD_pos).mpr (le_max_left _ _)
    let h : ℝ → ℝ := fun x => α * s x + β * t x
    have hh_orth : (∫ x in Ioo (0 : ℝ) b, f x * h x) = 0 := by
      have hfun : (fun x => f x * h x) = fun x => α * (f x * s x) + β * (f x * t x) := by
        ext x; dsimp only [h]; ring
      rw [hfun, integral_add (hfs_int.const_mul α) (hft_int.const_mul β),
        integral_const_mul, integral_const_mul]
      dsimp only [α, β, I_s, I_t]; field_simp [hD_pos.ne']; ring
    have hh_nz : ∃ x₀ ∈ Ioo (0 : ℝ) b, h x₀ ≠ 0 := by
      by_contra hall; push_neg at hall
      have h1 : α * s x₁ + β * t x₁ = 0 := hall x₁ hx₁
      have h2 : α * s x₂ + β * t x₂ = 0 := hall x₂ hx₂
      have hdet0 : α * (s x₁ * t x₂ - s x₂ * t x₁) = 0 := by linear_combination t x₂ * h1 - t x₁ * h2
      rcases mul_eq_zero.mp hdet0 with hα0 | hd0
      · exact hα_pos.ne' hα0
      · exact hdet (sub_eq_zero.mp hd0)
    obtain ⟨x₀, hx₀, hh_x0_ne⟩ := hh_nz
    -- Pick γ = 1 / (4 * (M + 1)) > 0 and construct g_pos, g_neg
    set γ : ℝ := 1 / (4 * (M + 1))
    have hγ0 : 0 < γ := by positivity
    -- Build admissible g(σ) for σ = ± γ using perturb_convex_mono
    have hbuild : ∀ (σ : ℝ), |σ| ≤ γ →
        ∃ g : ℝ → ℝ, Admissible g ∧
          (∀ x ∈ Ioo (0 : ℝ) b, g x = f x * (1 + σ * h x)) ∧
          (∀ x ∈ Icc (0 : ℝ) 1, b < x → g x = 0) := by
      intro σ hσ
      obtain ⟨hpos1, hψ0, hψm, hψc⟩ :=
        perturb_convex_mono hM hα1 hβ1 hσ hs0 ht0 hsm htm hsc htc
      let Vσ : ℝ → ℝ := fun x => Vrem x + (s x + t x - Real.log (1 + σ * h x))
      have hVσ_eq : ∀ x ∈ Ioo (0 : ℝ) b, Real.exp (-Vσ x) = f x * (1 + σ * h x) := by
        intro x hx
        have h1 : Vσ x = V x - Real.log (1 + σ * h x) := by dsimp only [Vσ]; linarith [hVeq x hx]
        rw [h1, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith [hpos1 x hx])]
        simp only [V, neg_neg, Real.exp_log (hf_pos x hx), mul_comm]
      have hVσ0 : ∀ x ∈ Ioo (0 : ℝ) b, 0 ≤ Vσ x := fun x hx => add_nonneg (hVr0 x hx) (hψ0 x hx)
      have hVσm : MonotoneOn Vσ (Ioo (0 : ℝ) b) := hVrm.add hψm
      have hVσc : ConvexOn ℝ (Ioo (0 : ℝ) b) Vσ := hVrc.add hψc
      -- Define g on [0, 1]: at 0 take sSup of exp(-Vσ) on (0, b), on (0, b) take exp(-Vσ), on [b, 1] take 0!
      let g0_val : ℝ := sSup ((fun x => Real.exp (-Vσ x)) '' Ioo (0 : ℝ) b)
      have hne_g : ((fun x => Real.exp (-Vσ x)) '' Ioo (0 : ℝ) b).Nonempty :=
        ⟨_, b / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have hbdd_g : BddAbove ((fun x => Real.exp (-Vσ x)) '' Ioo (0 : ℝ) b) :=
        ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact Real.exp_le_one_iff.mpr (by linarith [hVσ0 x hx])⟩
      have hg0_le1 : g0_val ≤ 1 := csSup_le hne_g (by rintro _ ⟨x, hx, rfl⟩; exact Real.exp_le_one_iff.mpr (by linarith [hVσ0 x hx]))
      have hg0_ge : ∀ x ∈ Ioo (0 : ℝ) b, Real.exp (-Vσ x) ≤ g0_val := fun x hx =>
        le_csSup hbdd_g ⟨x, hx, rfl⟩
      have hg0_pos : 0 < g0_val := lt_of_lt_of_le (Real.exp_pos _) (hg0_ge (b / 2) ⟨by linarith, by linarith⟩)
      let g : ℝ → ℝ := fun x =>
        if x = 0 then g0_val
        else if x ∈ Ioo (0 : ℝ) b then Real.exp (-Vσ x)
        else 0
      refine ⟨g, ⟨?_, ?_, ?_⟩, fun x hx => ?_, fun x _ hbx => ?_⟩
      · intro x _
        dsimp only [g]; split_ifs with h1 h2
        · exact ⟨hg0_pos.le, hg0_le1⟩
        · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hVσ0 x h2])⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · intro x hx y hy hxy
        dsimp only [g]
        by_cases hx0 : x = 0
        · subst hx0
          by_cases hy0 : y = 0
          · simp [hy0]
          · by_cases hyI : y ∈ Ioo (0 : ℝ) b
            · simp [hy0, hyI, hg0_ge y hyI]
            · simp [hy0, hyI, hg0_pos.le]
        · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          have hy0 : y ≠ 0 := by linarith
          by_cases hxI : x ∈ Ioo (0 : ℝ) b
          · by_cases hyI : y ∈ Ioo (0 : ℝ) b
            · simp [hx0, hy0, hxI, hyI, Real.exp_le_exp.mpr (neg_le_neg (hVσm hxI hyI hxy))]
            · simp [hx0, hy0, hxI, hyI, (Real.exp_pos _).le]
          · have hxb : b ≤ x := by by_contra h; exact hxI ⟨hx_pos, not_le.mp h⟩
            have hyI : y ∉ Ioo (0 : ℝ) b := fun hm => by linarith [hm.2]
            simp [hx0, hy0, hxI, hyI]
      · intro x hx y hy θ hθ0 hθ1
        have h1θ : 0 < 1 - θ := by linarith
        set z := (1 - θ) * x + θ * y with hz_def
        by_cases hgx0 : g x = 0
        · rw [hgx0, Real.zero_rpow h1θ.ne', zero_mul]
          dsimp only [g]; split_ifs with h1 h2
          · exact hg0_pos.le
          · exact (Real.exp_pos _).le
          · exact le_rfl
        by_cases hgy0 : g y = 0
        · rw [hgy0, Real.zero_rpow hθ0.ne', mul_zero]
          dsimp only [g]; split_ifs with h1 h2
          · exact hg0_pos.le
          · exact (Real.exp_pos _).le
          · exact le_rfl
        have hx_ltb : x < b := by
          by_contra h; push_neg at h
          have hx0 : x ≠ 0 := by linarith
          have hxI : x ∉ Ioo (0 : ℝ) b := fun hm => by linarith [hm.2]
          exact hgx0 (by simp only [g, if_neg hx0, if_neg hxI])
        have hy_ltb : y < b := by
          by_contra h; push_neg at h
          have hy0 : y ≠ 0 := by linarith
          have hyI : y ∉ Ioo (0 : ℝ) b := fun hm => by linarith [hm.2]
          exact hgy0 (by simp only [g, if_neg hy0, if_neg hyI])
        have hz_ltb : z < b := by rw [hz_def]; nlinarith
        by_cases hz0 : z = 0
        · have hx0 : x = 0 := by nlinarith [hx.1, hy.1, hz_def]
          have hy0 : y = 0 := by nlinarith [hx.1, hy.1, hz_def]
          subst hx0; subst hy0
          simp only [g, if_pos rfl, hz_def, mul_zero, add_zero]
          rw [← Real.rpow_add hg0_pos]; simp
        have hz_mem : z ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_ne (by rw [hz_def]; nlinarith [hx.1, hy.1]) (Ne.symm hz0), hz_ltb⟩
        have hgz : g z = Real.exp (-Vσ z) := by simp only [g, if_neg hz0, if_pos hz_mem]
        have hVσ_cont : ContinuousOn Vσ (Ioo (0 : ℝ) b) := convexOn_Ioo_continuousOn hVσc
        have hinner : ∀ x' ∈ Ioo (0 : ℝ) b, ∀ y' ∈ Ioo (0 : ℝ) b,
            Real.exp (-Vσ x') ^ (1 - θ) * Real.exp (-Vσ y') ^ θ ≤
              Real.exp (-Vσ ((1 - θ) * x' + θ * y')) := by
          intro x' hx' y' hy'
          rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have := hVσc.2 hx' hy' h1θ.le hθ0.le (by ring)
          simp only [smul_eq_mul] at this
          linarith
        by_cases hx0 : x = 0
        · subst hx0
          have hy_pos : 0 < y := by by_contra h; push_neg at h; exact hz0 (by rw [hz_def]; nlinarith [hy.1])
          have hy_mem : y ∈ Ioo (0 : ℝ) b := ⟨hy_pos, hy_ltb⟩
          have hgx : g 0 = g0_val := by simp only [g, if_pos rfl]
          have hgy : g y = Real.exp (-Vσ y) := by simp only [g, if_neg hy_pos.ne', if_pos hy_mem]
          rw [hgx, hgy, hgz]
          have hgoal_iff : g0_val ^ (1 - θ) * Real.exp (-Vσ y) ^ θ ≤ Real.exp (-Vσ z) ↔
              g0_val ≤ (Real.exp (-Vσ z) / Real.exp (-Vσ y) ^ θ) ^ ((1 - θ)⁻¹) := by
            rw [← le_div_iff₀ (Real.rpow_pos_of_pos (Real.exp_pos _) _)]
            constructor
            · intro h
              have := Real.rpow_le_rpow (Real.rpow_nonneg hg0_pos.le _) h (inv_pos.mpr h1θ).le
              rwa [← Real.rpow_mul hg0_pos.le, mul_inv_cancel₀ h1θ.ne', Real.rpow_one] at this
            · intro h
              have := Real.rpow_le_rpow hg0_pos.le h h1θ.le
              rwa [← Real.rpow_mul (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Real.exp_pos _).le _)),
                inv_mul_cancel₀ h1θ.ne', Real.rpow_one] at this
          rw [hgoal_iff]
          refine csSup_le hne_g ?_
          rintro _ ⟨x0, hx0, rfl⟩
          have hle_all : ∀ x' ∈ Ioo (0 : ℝ) x0,
              Real.exp (-Vσ x0) ^ (1 - θ) * Real.exp (-Vσ y) ^ θ ≤
                Real.exp (-Vσ ((1 - θ) * x' + θ * y)) := by
            intro x' hx'
            have hx'_mem : x' ∈ Ioo (0 : ℝ) b := ⟨hx'.1, lt_trans hx'.2 hx0.2⟩
            have hmono' : Real.exp (-Vσ x0) ≤ Real.exp (-Vσ x') :=
              Real.exp_le_exp.mpr (neg_le_neg (hVσm hx'_mem hx0 hx'.2.le))
            exact le_trans (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (Real.exp_pos _).le hmono' h1θ.le)
              (Real.rpow_nonneg (Real.exp_pos _).le _)) (hinner x' hx'_mem y hy_mem)
          have htend : Tendsto (fun x' => Real.exp (-Vσ ((1 - θ) * x' + θ * y))) (𝓝[>] (0 : ℝ))
              (𝓝 (Real.exp (-Vσ z))) := by
            have hz_eq : (1 - θ) * 0 + θ * y = z := by rw [hz_def]
            have hlin : Tendsto (fun x' : ℝ => (1 - θ) * x' + θ * y) (𝓝[>] 0) (𝓝 z) := by
              rw [← hz_eq]
              exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            exact (Real.continuous_exp.comp_continuousOn hVσ_cont.neg).continuousAt
              (isOpen_Ioo.mem_nhds hz_mem) |>.tendsto.comp hlin
          have hbound : Real.exp (-Vσ x0) ^ (1 - θ) * Real.exp (-Vσ y) ^ θ ≤ Real.exp (-Vσ z) :=
            ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT hx0.1] with x' hx'; exact hle_all x' hx')
          have := Real.rpow_le_rpow (Real.rpow_nonneg (Real.exp_pos _).le _)
            ((le_div_iff₀ (Real.rpow_pos_of_pos (Real.exp_pos _) _)).mpr hbound) (inv_pos.mpr h1θ).le
          rwa [← Real.rpow_mul (Real.exp_pos _).le, mul_inv_cancel₀ h1θ.ne', Real.rpow_one] at this
        · by_cases hy0 : y = 0
          · subst hy0
            have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
            have hx_mem : x ∈ Ioo (0 : ℝ) b := ⟨hx_pos, hx_ltb⟩
            have hgx : g x = Real.exp (-Vσ x) := by simp only [g, if_neg hx_pos.ne', if_pos hx_mem]
            have hgy : g 0 = g0_val := by simp only [g, if_pos rfl]
            rw [hgx, hgy, hgz]
            have hgoal_iff : Real.exp (-Vσ x) ^ (1 - θ) * g0_val ^ θ ≤ Real.exp (-Vσ z) ↔
                g0_val ≤ (Real.exp (-Vσ z) / Real.exp (-Vσ x) ^ (1 - θ)) ^ (θ⁻¹) := by
              rw [mul_comm, ← le_div_iff₀ (Real.rpow_pos_of_pos (Real.exp_pos _) _)]
              constructor
              · intro h
                have := Real.rpow_le_rpow (Real.rpow_nonneg hg0_pos.le _) h (inv_pos.mpr hθ0).le
                rwa [← Real.rpow_mul hg0_pos.le, mul_inv_cancel₀ hθ0.ne', Real.rpow_one] at this
              · intro h
                have := Real.rpow_le_rpow hg0_pos.le h hθ0.le
                rwa [← Real.rpow_mul (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Real.exp_pos _).le _)),
                  inv_mul_cancel₀ hθ0.ne', Real.rpow_one] at this
            rw [hgoal_iff]
            refine csSup_le hne_g ?_
            rintro _ ⟨y0, hy0, rfl⟩
            have hle_all : ∀ y' ∈ Ioo (0 : ℝ) y0,
                Real.exp (-Vσ x) ^ (1 - θ) * Real.exp (-Vσ y0) ^ θ ≤
                  Real.exp (-Vσ ((1 - θ) * x + θ * y')) := by
              intro y' hy'
              have hy'_mem : y' ∈ Ioo (0 : ℝ) b := ⟨hy'.1, lt_trans hy'.2 hy0.2⟩
              have hmono' : Real.exp (-Vσ y0) ≤ Real.exp (-Vσ y') :=
                Real.exp_le_exp.mpr (neg_le_neg (hVσm hy'_mem hy0 hy'.2.le))
              exact le_trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Real.exp_pos _).le hmono' hθ0.le)
                (Real.rpow_nonneg (Real.exp_pos _).le _)) (hinner x hx_mem y' hy'_mem)
            have htend : Tendsto (fun y' => Real.exp (-Vσ ((1 - θ) * x + θ * y'))) (𝓝[>] (0 : ℝ))
                (𝓝 (Real.exp (-Vσ z))) := by
              have hz_eq : (1 - θ) * x + θ * 0 = z := by rw [hz_def]
              have hlin : Tendsto (fun y' : ℝ => (1 - θ) * x + θ * y') (𝓝[>] 0) (𝓝 z) := by
                rw [← hz_eq]
                exact (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
                  nhdsWithin_le_nhds
              exact (Real.continuous_exp.comp_continuousOn hVσ_cont.neg).continuousAt
                (isOpen_Ioo.mem_nhds hz_mem) |>.tendsto.comp hlin
            have hbound : Real.exp (-Vσ x) ^ (1 - θ) * Real.exp (-Vσ y0) ^ θ ≤ Real.exp (-Vσ z) :=
              ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT hy0.1] with y' hy'; exact hle_all y' hy')
            have hbound' : Real.exp (-Vσ y0) ^ θ * Real.exp (-Vσ x) ^ (1 - θ) ≤ Real.exp (-Vσ z) := by
              rwa [mul_comm]
            have hdiv : Real.exp (-Vσ y0) ^ θ ≤ Real.exp (-Vσ z) / Real.exp (-Vσ x) ^ (1 - θ) :=
              (le_div_iff₀ (Real.rpow_pos_of_pos (Real.exp_pos (-Vσ x)) (1 - θ))).mpr hbound'
            have := Real.rpow_le_rpow (Real.rpow_nonneg (Real.exp_pos (-Vσ y0)).le θ) hdiv (inv_pos.mpr hθ0).le
            rwa [← Real.rpow_mul (Real.exp_pos (-Vσ y0)).le, mul_inv_cancel₀ hθ0.ne', Real.rpow_one] at this
          · have hx_mem : x ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx_ltb⟩
            have hy_mem : y ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy_ltb⟩
            rw [show g x = Real.exp (-Vσ x) by simp only [g, if_neg hx0, if_pos hx_mem],
              show g y = Real.exp (-Vσ y) by simp only [g, if_neg hy0, if_pos hy_mem], hgz]
            exact hinner x hx_mem y hy_mem
      · simp only [g, if_neg hx.1.ne', if_pos hx, hVσ_eq x hx]
      · have hx0 : x ≠ 0 := by linarith
        have hxI : x ∉ Ioo (0 : ℝ) b := fun hm => by linarith [hm.2]
        simp only [g, if_neg hx0, if_neg hxI]
    -- Apply hbuild at σ = +γ and σ = -γ!
    obtain ⟨gp, hgp_adm, hgp_in, hgp_out⟩ := hbuild γ (by rw [abs_of_pos hγ0])
    obtain ⟨gm, hgm_adm, hgm_in, hgm_out⟩ := hbuild (-γ) (by rw [abs_neg, abs_of_pos hγ0])
    -- Helper: integrals over Icc 0 1 for functions vanishing on (b, 1] equal integrals over Ioo 0 b!
    have hint_eq_Ioo : ∀ (u : ℝ → ℝ), (∀ x ∈ Icc (0 : ℝ) 1, b < x → u x = 0) →
        (∫ x in Icc (0 : ℝ) 1, u x) = ∫ x in Ioo (0 : ℝ) b, u x := by
      intro u hu
      have hsub : Ioo (0 : ℝ) b ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1.le, le_trans hx.2.le hb1⟩
      have hae : (Icc (0 : ℝ) 1).indicator u =ᵐ[volume] (Ioo (0 : ℝ) b).indicator u := by
        have hnull : volume ({(0 : ℝ), b} : Set ℝ) = 0 := Set.Finite.measure_zero (by simp) volume
        have hcompl : ∀ᵐ x ∂volume, x ≠ 0 ∧ x ≠ b := by
          rw [ae_iff]
          refine measure_mono_null (fun x hx => ?_) hnull
          simp only [mem_setOf_eq, not_and_or, not_not] at hx
          rcases hx with rfl | rfl <;> simp
        filter_upwards [hcompl] with x ⟨hx0, hxb⟩
        by_cases hxI : x ∈ Icc (0 : ℝ) 1
        · by_cases hlt : x < b
          · have hmem : x ∈ Ioo (0 : ℝ) b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx0), hlt⟩
            simp [hxI, hmem]
          · have hgt : b < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxb)
            have hnot : x ∉ Ioo (0 : ℝ) b := fun hm => by linarith [hm.2]
            simp [hxI, hnot, hu x hxI hgt]
        · have hnot : x ∉ Ioo (0 : ℝ) b := fun hm => hxI (hsub hm)
          simp [hxI, hnot]
      rw [← integral_indicator measurableSet_Icc, integral_congr_ae hae, integral_indicator measurableSet_Ioo]
    -- Show ∫ gp = ∫ f and ∫ gm = ∫ f
    have hgp_mass : (∫ x in Icc (0 : ℝ) 1, gp x) = ∫ x in Icc (0 : ℝ) 1, f x := by
      rw [hint_eq_Ioo gp hgp_out, hint_eq_Ioo f hf_zero_gt]
      rw [setIntegral_congr_fun measurableSet_Ioo hgp_in]
      have hfun : (fun x => f x * (1 + γ * h x)) = fun x => f x + γ * (f x * h x) := by ext x; ring
      have hf_Ioo : IntegrableOn f (Ioo (0 : ℝ) b) volume :=
        (integrableOn_of_admissible hf).1.mono_set (fun x hx => ⟨hx.1.le, le_trans hx.2.le hb1⟩)
      have hfh_Ioo : IntegrableOn (fun x => f x * h x) (Ioo (0 : ℝ) b) volume := by
        have hrew : (fun x => f x * h x) = fun x => α * (f x * s x) + β * (f x * t x) := by
          ext x; dsimp only [h]; ring
        rw [hrew]; exact (hfs_int.const_mul α).add (hft_int.const_mul β)
      rw [hfun, integral_add hf_Ioo (hfh_Ioo.const_mul γ), integral_const_mul, hh_orth, mul_zero, add_zero]
    have hgm_mass : (∫ x in Icc (0 : ℝ) 1, gm x) = ∫ x in Icc (0 : ℝ) 1, f x := by
      rw [hint_eq_Ioo gm hgm_out, hint_eq_Ioo f hf_zero_gt]
      rw [setIntegral_congr_fun measurableSet_Ioo hgm_in]
      have hfun : (fun x => f x * (1 + -γ * h x)) = fun x => f x + (-γ) * (f x * h x) := by ext x; ring
      have hf_Ioo : IntegrableOn f (Ioo (0 : ℝ) b) volume :=
        (integrableOn_of_admissible hf).1.mono_set (fun x hx => ⟨hx.1.le, le_trans hx.2.le hb1⟩)
      have hfh_Ioo : IntegrableOn (fun x => f x * h x) (Ioo (0 : ℝ) b) volume := by
        have hrew : (fun x => f x * h x) = fun x => α * (f x * s x) + β * (f x * t x) := by
          ext x; dsimp only [h]; ring
        rw [hrew]; exact (hfs_int.const_mul α).add (hft_int.const_mul β)
      rw [hfun, integral_add hf_Ioo (hfh_Ioo.const_mul (-γ)), integral_const_mul, hh_orth, mul_zero, add_zero]
    -- Compute Phi gp + Phi gm - 2 * Phi f = 6 * γ^2 * ∫_{Ioo 0 b} f^3 * h^2 > 0!
    have hPhi_sum : Phi gp + Phi gm - 2 * Phi f =
        6 * γ ^ 2 * ∫ x in Ioo (0 : ℝ) b, f x ^ 3 * h x ^ 2 := by
      have hint_gp := integrableOn_of_admissible hgp_adm
      have hint_gm := integrableOn_of_admissible hgm_adm
      have hint_f := integrableOn_of_admissible hf
      have hsub : Ioo (0 : ℝ) b ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1.le, le_trans hx.2.le hb1⟩
      have hrew_Phi : ∀ (u : ℝ → ℝ), (∀ x ∈ Icc (0 : ℝ) 1, b < x → u x = 0) →
          Phi u = ∫ x in Ioo (0 : ℝ) b, (u x ^ 3 + 3 * x ^ 2 * u x) := by
        intro u hu
        exact hint_eq_Ioo (fun x => u x ^ 3 + 3 * x ^ 2 * u x) (fun x hx hbx => by simp [hu x hx hbx])
      rw [hrew_Phi gp hgp_out, hrew_Phi gm hgm_out, hrew_Phi f hf_zero_gt]
      have hIgp : IntegrableOn (fun x => gp x ^ 3 + 3 * x ^ 2 * gp x) (Ioo (0 : ℝ) b) volume :=
        (hint_gp.2.1.add hint_gp.2.2).mono_set hsub
      have hIgm : IntegrableOn (fun x => gm x ^ 3 + 3 * x ^ 2 * gm x) (Ioo (0 : ℝ) b) volume :=
        (hint_gm.2.1.add hint_gm.2.2).mono_set hsub
      have hIf : IntegrableOn (fun x => f x ^ 3 + 3 * x ^ 2 * f x) (Ioo (0 : ℝ) b) volume :=
        (hint_f.2.1.add hint_f.2.2).mono_set hsub
      have hIgp_gm : IntegrableOn (fun x => (gp x ^ 3 + 3 * x ^ 2 * gp x) + (gm x ^ 3 + 3 * x ^ 2 * gm x))
          (Ioo (0 : ℝ) b) volume := hIgp.add hIgm
      have hIf2 : IntegrableOn (fun x => 2 * (f x ^ 3 + 3 * x ^ 2 * f x)) (Ioo (0 : ℝ) b) volume :=
        hIf.const_mul 2
      rw [← integral_add hIgp hIgm, ← integral_const_mul, ← integral_sub hIgp_gm hIf2,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [hgp_in x hx, hgm_in x hx]; ring
    -- Show ∫_{Ioo 0 b} f^3 * h^2 > 0 (since f x₁^3 * h x₁^2 > 0 and continuous!)
    have hfh2_pos : 0 < ∫ x in Ioo (0 : ℝ) b, f x ^ 3 * h x ^ 2 := by
      have hhcont : ContinuousOn h (Ioo (0 : ℝ) b) :=
        (continuousOn_const.mul hscont).add (continuousOn_const.mul htcont)
      have hcont : ContinuousOn (fun x => f x ^ 3 * h x ^ 2) (Ioo (0 : ℝ) b) :=
        (hfcont.pow 3).mul (hhcont.pow 2)
      have hfh2_int : IntegrableOn (fun x => f x ^ 3 * h x ^ 2) (Ioo (0 : ℝ) b) volume := by
        refine Integrable.of_bound (hcont.aestronglyMeasurable measurableSet_Ioo) ((2 * M) ^ 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hf_pos x hx).le 3) (sq_nonneg _))]
        have hf1 : f x ^ 3 ≤ 1 :=
          pow_le_one₀ (hf_pos x hx).le (hf.1 x ⟨hx.1.le, le_trans hx.2.le hb1⟩).2
        have hhM : |h x| ≤ 2 * M := by
          dsimp only [h]
          calc |α * s x + β * t x| ≤ |α * s x| + |β * t x| := abs_add_le _ _
            _ = |α| * s x + |β| * t x := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hs0 x hx).1, abs_of_nonneg (ht0 x hx).1]
            _ ≤ 2 * M := by nlinarith [hα1, hβ1, (hs0 x hx).1, (hs0 x hx).2, (ht0 x hx).1, (ht0 x hx).2, hM]
        have hh2 : h x ^ 2 ≤ (2 * M) ^ 2 := by nlinarith [sq_abs (h x), abs_nonneg (h x)]
        nlinarith [hf1, hh2, sq_nonneg (h x), pow_nonneg (hf_pos x hx).le 3]
      have hval_pos : 0 < f x₀ ^ 3 * h x₀ ^ 2 := mul_pos (pow_pos (hf_pos x₀ hx₀) 3) (sq_pos_of_ne_zero hh_x0_ne)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp
        (hcont.continuousAt (isOpen_Ioo.mem_nhds hx₀)) ((f x₀ ^ 3 * h x₀ ^ 2) / 2) (half_pos hval_pos)
      set r := min (δ / 2) (min (x₀ / 2) ((b - x₀) / 2))
      have hr0 : 0 < r := lt_min (half_pos hδ0) (lt_min (half_pos hx₀.1) (half_pos (by linarith [hx₀.2])))
      have hsub : Ioo (x₀ - r) (x₀ + r) ⊆ Ioo (0 : ℝ) b := fun x hx => by
        have hr1 : r ≤ x₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr2 : r ≤ (b - x₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hmono := setIntegral_mono_set hfh2_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => mul_nonneg (pow_nonneg (hf_pos x hx).le 3) (sq_nonneg _))
        (Eventually.of_forall hsub)
      have hlow : (f x₀ ^ 3 * h x₀ ^ 2 / 2) * (2 * r) ≤ ∫ x in Ioo (x₀ - r) (x₀ + r), f x ^ 3 * h x ^ 2 := by
        have hconst : (∫ _x in Ioo (x₀ - r) (x₀ + r), (f x₀ ^ 3 * h x₀ ^ 2 / 2)) =
            (f x₀ ^ 3 * h x₀ ^ 2 / 2) * (2 * r) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (hs := by simp))
          (hfh2_int.mono_set hsub) measurableSet_Ioo fun x hx => ?_
        have hdist : dist x x₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          have hrδ : r ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hx.1, hx.2, hrδ, hδ0]
        have := hδ hdist
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hpos_low : 0 < (f x₀ ^ 3 * h x₀ ^ 2 / 2) * (2 * r) := by positivity
      exact lt_of_lt_of_le hpos_low (le_trans hlow hmono)
    have hlt : 2 * Phi f < Phi gp + Phi gm := by
      have : 0 < 6 * γ ^ 2 * ∫ x in Ioo (0 : ℝ) b, f x ^ 3 * h x ^ 2 := by positivity
      linarith
    have hp_le := hmax gp hgp_adm hgp_mass
    have hm_le := hmax gm hgm_adm hgm_mass
    linarith
  -- Apply decompose_convex_nonneg to W!
  rcases decompose_convex_nonneg hb0 hW0 hWmono hWconv hWzero with
    ⟨a, lam, ha0, hab, hlam0, hW_hinge⟩ |
    ⟨s, t, Wrem, M, hM, hWeq, hs0, ht0, hWr0, hsm, htm, hWrm, hsc, htc, hWrc, x₁, hx₁, x₂, hx₂, hs1, ht1, ht2⟩
  · -- W x = lam * max (x - a) 0 on (0, b), so V x = a₀ + lam * max (x - a) 0 on (0, b)!
    have hV_hinge : ∀ x ∈ Ioo (0 : ℝ) b, V x = a₀ + lam * max (x - a) 0 := fun x hx => by
      have := hW_hinge x hx; dsimp only [W] at this; linarith
    -- Helper: a.e. equality on Icc 0 1 from equality on Ioo 0 b and 0 on (b, 1]
    have hae_from_Ioo : ∀ (u : ℝ → ℝ), (∀ x ∈ Ioo (0 : ℝ) b, f x = u x) →
        (∀ x ∈ Icc (0 : ℝ) 1, b < x → u x = 0) →
        ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = u x := by
      intro u hu_in hu_out
      rw [ae_restrict_iff' measurableSet_Icc]
      have hnull : volume ({(0 : ℝ), b} : Set ℝ) = 0 := Set.Finite.measure_zero (by simp) volume
      have hcompl : ∀ᵐ x ∂volume, x ≠ 0 ∧ x ≠ b := by
        rw [ae_iff]
        refine measure_mono_null (fun x hx => ?_) hnull
        simp only [mem_setOf_eq, not_and_or, not_not] at hx
        rcases hx with rfl | rfl <;> simp
      filter_upwards [hcompl] with x ⟨hx0, hxb⟩ hxI
      by_cases hlt : x < b
      · exact hu_in x ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx0), hlt⟩
      · have hgt : b < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxb)
        rw [hf_zero_gt x hxI hgt, hu_out x hxI hgt]
    by_cases hcase : lam = 0 ∨ a = b
    · -- Rectangle case: f x = exp(-a₀) on (0, b)!
      left
      refine ⟨b, Real.exp (-a₀), hb0, hb1, Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith), ?_⟩
      refine hae_from_Ioo _ (fun x hx => ?_) (fun x _ hbx => by simp [show ¬ (x ∈ Icc (0 : ℝ) b) from fun h => by linarith [h.2]])
      have hVx : V x = a₀ := by
        rw [hV_hinge x hx]
        rcases hcase with rfl | rfl
        · simp
        · rw [max_eq_right (by linarith [hx.2])]; simp
      have hfx : f x = Real.exp (-a₀) := by
        rw [← hVx]; simp [V, Real.exp_log (hf_pos x hx)]
      simp [hx.1.le, hx.2.le, hfx]
    · push_neg at hcase
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hcase.1)
      have ha_lt : a < b := lt_of_le_of_ne hab hcase.2
      by_cases ha₀_pos : 0 < a₀
      · -- Both a₀ > 0 and lam > 0 with a < b: perturb with s(x) = a₀ and t(x) = lam * max(x - a) 0!
        exfalso
        let s : ℝ → ℝ := fun _ => a₀
        let t : ℝ → ℝ := fun x => lam * max (x - a) 0
        have hM : 0 ≤ max a₀ (lam * b) := le_trans ha₀_nn (le_max_left _ _)
        have ht_mono : MonotoneOn t (Ioo (0 : ℝ) b) := fun x _ y _ hxy =>
          mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) hlam_pos.le
        have ht_conv : ConvexOn ℝ (Ioo (0 : ℝ) b) t := by
          refine ⟨convex_Ioo 0 b, fun x _ y _ p q hp hq hpq => ?_⟩
          simp only [t, smul_eq_mul]
          have hmax : max (p * x + q * y - a) 0 ≤ p * max (x - a) 0 + q * max (y - a) 0 := by
            have h1 : p * x + q * y - a = p * (x - a) + q * (y - a) := by
              linear_combination a * hpq
            rw [h1]
            exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hq))
              (add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _)))
          nlinarith
        set p₁ := (a + b) / 2 with hp₁_def
        set p₂ := (a + 3 * b) / 4 with hp₂_def
        have hp₁ : p₁ ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
        have hp₂ : p₂ ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
        have ht_p₁ : t p₁ = lam * ((b - a) / 2) := by
          simp only [t, p₁]; rw [max_eq_left (by linarith)]; ring
        have ht_p₂ : t p₂ = lam * (3 * (b - a) / 4) := by
          simp only [t, p₂]; rw [max_eq_left (by linarith)]; ring
        exact hno_perturb s t (fun _ => 0) (max a₀ (lam * b)) hM
          (fun x hx => by simp [s, t, hV_hinge x hx])
          (fun _ _ => ⟨ha₀_nn, le_max_left _ _⟩)
          (fun x hx => ⟨mul_nonneg hlam_pos.le (le_max_right _ _),
            le_trans (mul_le_mul_of_nonneg_left (max_le (by linarith [hx.2]) hb0.le) hlam_pos.le) (le_max_right _ _)⟩)
          (fun _ _ => le_rfl)
          monotoneOn_const ht_mono monotoneOn_const
          (convexOn_const a₀ (convex_Ioo 0 b)) ht_conv (convexOn_const 0 (convex_Ioo 0 b))
          p₁ hp₁ p₂ hp₂ ha₀_pos (by rw [ht_p₂]; positivity)
          (by
            simp only [s, ht_p₁, ht_p₂]
            have : 0 < a₀ * (lam * ((b - a) / 4)) := by positivity
            linarith)
      · -- a₀ = 0, lam > 0, a < b: hinge-exponential case!
        have ha₀_eq : a₀ = 0 := le_antisymm (le_of_not_gt ha₀_pos) ha₀_nn
        right
        refine ⟨a, b, lam, ha0, ha_lt, hb1, hlam_pos, ?_⟩
        refine hae_from_Ioo _ (fun x hx => ?_) (fun x _ hbx => by simp [show ¬ (x ∈ Icc (0 : ℝ) b) from fun h => by linarith [h.2]])
        have hfx : f x = Real.exp (-lam * max (x - a) 0) := by
          have := hV_hinge x hx
          rw [ha₀_eq, zero_add] at this
          have h1 : f x = Real.exp (-V x) := by simp [V, Real.exp_log (hf_pos x hx)]
          rw [h1, this]; congr 1; ring
        simp [hx.1.le, hx.2.le, hfx]
  · -- W split into Wrem + s + t: V = (a₀ + Wrem) + s + t!
    exfalso
    exact hno_perturb s t (fun x => a₀ + Wrem x) M hM
      (fun x hx => by have := hWeq x hx; dsimp only [W] at this; linarith)
      hs0 ht0 (fun x hx => add_nonneg ha₀_nn (hWr0 x hx))
      hsm htm (monotoneOn_const.add hWrm)
      hsc htc ((convexOn_const a₀ (convex_Ioo 0 b)).add hWrc)
      x₁ hx₁ x₂ hx₂ hs1 ht2 (by rw [ht1, mul_zero]; exact (mul_pos hs1 ht2).ne')

/-! ### Section 5: Helly compactness & existence of a maximizer -/

/-- Helly selection + dominated convergence: for `0 < μ < 1`, there exists an admissible `f*`
with `∫ f* = μ` maximizing `Phi` among all admissible functions of integral `μ`. -/
private lemma exists_maximizer {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ f : ℝ → ℝ, Admissible f ∧ (∫ x in Icc (0 : ℝ) 1, f x) = μ ∧
      ∀ g, Admissible g → (∫ x in Icc (0 : ℝ) 1, g x) = μ → Phi g ≤ Phi f := by
  let S : Set ℝ := {v | ∃ g, Admissible g ∧ (∫ x in Icc (0 : ℝ) 1, g x) = μ ∧ v = Phi g}
  have hconst_adm : Admissible (fun _ => μ) := by
    refine ⟨fun _ _ => ⟨hμ0.le, hμ1.le⟩, antitoneOn_const, fun _ _ _ _ t _ _ => ?_⟩
    rw [← Real.rpow_add hμ0]; simp
  have hconst_mass : (∫ _x in Icc (0 : ℝ) 1, μ) = μ := by simp [setIntegral_const]
  have hS_ne : S.Nonempty := ⟨Phi (fun _ => μ), fun _ => μ, hconst_adm, hconst_mass, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨4, ?_⟩
    rintro _ ⟨g, hg, _, rfl⟩
    unfold Phi
    have hint := integrableOn_of_admissible hg
    have hint_sum : IntegrableOn (fun x => g x ^ 3 + 3 * x ^ 2 * g x) (Icc (0 : ℝ) 1) volume :=
      hint.2.1.add hint.2.2
    have hle := setIntegral_mono_on hint_sum
      (integrableOn_const (C := (4 : ℝ)) (hs := by simp))
      measurableSet_Icc fun x hx => by
        have h1 : g x ^ 3 ≤ 1 := pow_le_one₀ (hg.1 x hx).1 (hg.1 x hx).2
        have h2 : 3 * x ^ 2 * g x ≤ 3 := by
          have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
          nlinarith [(hg.1 x hx).1, (hg.1 x hx).2]
        linarith
    simpa [setIntegral_const] using hle
  let M_sup : ℝ := sSup S
  -- Extract a maximizing sequence f_n with Admissible (f_n), ∫ f_n = μ, Phi (f_n) → M_sup
  have hseq : ∃ fn : ℕ → ℝ → ℝ,
      (∀ k, Admissible (fn k)) ∧
      (∀ k, (∫ x in Icc (0 : ℝ) 1, fn k x) = μ) ∧
      Tendsto (fun k => Phi (fn k)) atTop (𝓝 M_sup) := by
    have hex : ∀ k : ℕ, ∃ g, Admissible g ∧ (∫ x in Icc (0 : ℝ) 1, g x) = μ ∧
        M_sup - 1 / ((k : ℝ) + 1) < Phi g := by
      intro k
      have hlt : M_sup - 1 / ((k : ℝ) + 1) < M_sup := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      obtain ⟨v, ⟨g, hg, hgm, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact ⟨g, hg, hgm, hv⟩
    choose fn hfn_adm hfn_mass hfn_gt using hex
    refine ⟨fn, hfn_adm, hfn_mass, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ => M_sup - 1 / ((k : ℝ) + 1)) (h := fun _ => M_sup) ?_ tendsto_const_nhds
      (fun k => (hfn_gt k).le) (fun k => le_csSup hS_bdd ⟨fn k, hfn_adm k, hfn_mass k, rfl⟩)
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨fn, hfn_adm, hfn_mass, hfn_tend⟩ := hseq
  -- Restrict fn to Q = {q : ℚ // (q : ℝ) ∈ Icc 0 1}; Q → Icc 0 1 is compact metrizable!
  let Q := {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) 1}
  let seqQ : ℕ → (Q → Icc (0 : ℝ) 1) := fun k q => ⟨fn k (q.1 : ℝ), (hfn_adm k).1 _ q.2⟩
  obtain ⟨hQ, _, sub, hsub_mono, hsub_tend⟩ := isCompact_univ.tendsto_subseq (x := seqQ) (fun _ => mem_univ _)
  have hQ_lim : ∀ q : Q, Tendsto (fun k => fn (sub k) (q.1 : ℝ)) atTop (𝓝 (hQ q : ℝ)) := by
    intro q
    have h1 := (continuous_apply q).continuousAt.tendsto.comp hsub_tend
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  have hQ_anti : ∀ q₁ q₂ : Q, (q₁.1 : ℝ) ≤ (q₂.1 : ℝ) → (hQ q₂ : ℝ) ≤ (hQ q₁ : ℝ) := by
    intro q₁ q₂ hle
    exact le_of_tendsto_of_tendsto (hQ_lim q₂) (hQ_lim q₁)
      (Eventually.of_forall fun k => (hfn_adm (sub k)).2.1 q₁.2 q₂.2 hle)
  -- Define right-continuous limit g on [0, 1]:
  -- g(x) = sSup { (hQ q : ℝ) | q : Q, x < q } for x < 1, and g(1) = sInf { (hQ q : ℝ) | q : Q, q < 1 }
  let g_raw : ℝ → ℝ := fun x =>
    if x < 1 then sSup {v : ℝ | ∃ q : Q, x < (q.1 : ℝ) ∧ v = (hQ q : ℝ)}
    else sInf {v : ℝ | ∃ q : Q, (q.1 : ℝ) < 1 ∧ v = (hQ q : ℝ)}
  have hne_gt : ∀ x : ℝ, x < 1 → {v : ℝ | ∃ q : Q, x < (q.1 : ℝ) ∧ v = (hQ q : ℝ)}.Nonempty :=
    fun x hx => ⟨(hQ ⟨1, by norm_num⟩ : ℝ), ⟨1, by norm_num⟩, by simpa using hx, rfl⟩
  have hbdd_gt : ∀ x : ℝ, BddAbove {v : ℝ | ∃ q : Q, x < (q.1 : ℝ) ∧ v = (hQ q : ℝ)} :=
    fun _ => ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hQ q).2.2⟩
  have hne_lt1 : {v : ℝ | ∃ q : Q, (q.1 : ℝ) < 1 ∧ v = (hQ q : ℝ)}.Nonempty :=
    ⟨(hQ ⟨0, by norm_num⟩ : ℝ), ⟨0, by norm_num⟩, by norm_num, rfl⟩
  have hbdd_lt1 : BddBelow {v : ℝ | ∃ q : Q, (q.1 : ℝ) < 1 ∧ v = (hQ q : ℝ)} :=
    ⟨0, by rintro _ ⟨q, _, rfl⟩; exact (hQ q).2.1⟩
  have hg_bounds : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g_raw x ∧ g_raw x ≤ 1 := by
    intro x _
    dsimp only [g_raw]; split_ifs with h
    · refine ⟨le_trans (hQ ⟨1, by norm_num⟩).2.1 (le_csSup (hbdd_gt x) ⟨⟨1, by norm_num⟩, by simpa using h, rfl⟩),
        csSup_le (hne_gt x h) (by rintro _ ⟨q, _, rfl⟩; exact (hQ q).2.2)⟩
    · refine ⟨le_csInf hne_lt1 (by rintro _ ⟨q, _, rfl⟩; exact (hQ q).2.1),
        le_trans (csInf_le hbdd_lt1 ⟨⟨0, by norm_num⟩, by norm_num, rfl⟩) (hQ ⟨0, by norm_num⟩).2.2⟩
  have hg_anti : AntitoneOn g_raw (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    dsimp only [g_raw]
    by_cases hx1 : x < 1
    · by_cases hy1 : y < 1
      · simp only [if_pos hx1, if_pos hy1]
        exact csSup_le (hne_gt y hy1) fun v ⟨q, hqy, hv⟩ =>
          le_csSup (hbdd_gt x) ⟨q, lt_of_le_of_lt hxy hqy, hv⟩
      · simp only [if_pos hx1, if_neg hy1]
        obtain ⟨q, hxq, hq1⟩ := exists_rat_btwn hx1
        have hq_mem : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_trans hx.1 hxq.le, hq1.le⟩
        have h1 : sInf {v : ℝ | ∃ q' : Q, (q'.1 : ℝ) < 1 ∧ v = (hQ q' : ℝ)} ≤ (hQ ⟨q, hq_mem⟩ : ℝ) :=
          csInf_le hbdd_lt1 ⟨⟨q, hq_mem⟩, hq1, rfl⟩
        have h2 : (hQ ⟨q, hq_mem⟩ : ℝ) ≤ sSup {v : ℝ | ∃ q' : Q, x < (q'.1 : ℝ) ∧ v = (hQ q' : ℝ)} :=
          le_csSup (hbdd_gt x) ⟨⟨q, hq_mem⟩, hxq, rfl⟩
        exact le_trans h1 h2
    · have hy1 : ¬ (y < 1) := fun h => hx1 (lt_of_le_of_lt hxy h)
      simp only [if_neg hx1, if_neg hy1, le_rfl]
  -- Sandwich: for x < q (q : Q), hQ q ≤ g_raw x; for q < x < 1, g_raw x ≤ hQ q!
  have hg_ge_rat : ∀ (x : ℝ) (q : Q), x < (q.1 : ℝ) → (hQ q : ℝ) ≤ g_raw x := by
    intro x q hxq
    have hx1 : x < 1 := lt_of_lt_of_le hxq q.2.2
    simp only [g_raw, hx1, ↓reduceIte]
    exact le_csSup (hbdd_gt x) ⟨q, hxq, rfl⟩
  have hg_le_rat : ∀ (x : ℝ) (q : Q), (q.1 : ℝ) < x → x ≤ 1 → g_raw x ≤ (hQ q : ℝ) := by
    intro x q hqx hx1
    dsimp only [g_raw]; split_ifs with h
    · exact csSup_le (hne_gt x h) fun v ⟨q', hxq', hv⟩ => hv ▸ hQ_anti q q' (le_trans hqx.le hxq'.le)
    · exact csInf_le hbdd_lt1 ⟨q, lt_of_lt_of_le hqx hx1, rfl⟩
  -- At every continuity point x ∈ (0, 1) of g_raw, fn (φ k) x → g_raw x!
  have hg_tend_cont : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousAt g_raw x →
      Tendsto (fun k => fn (sub k) x) atTop (𝓝 (g_raw x)) := by
    intro x hx hcont
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show max 0 (x - δ) < x by exact max_lt hx.1 (by linarith))
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show x < min 1 (x + δ) by exact lt_min hx.2 (by linarith))
    have hq₁_mem : (q₁ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_trans (le_max_left _ _) hq₁a.le, le_trans hq₁b.le hx.2.le⟩
    have hq₂_mem : (q₂ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_trans hx.1.le hq₂a.le, le_trans hq₂b.le (min_le_left _ _)⟩
    let Q₁ : Q := ⟨q₁, hq₁_mem⟩
    let Q₂ : Q := ⟨q₂, hq₂_mem⟩
    -- Pick intermediate x₁ ∈ (q₁, x) and x₂ ∈ (x, q₂) to bound hQ Q₁ and hQ Q₂ close to g_raw x!
    -- Wait: we know g_raw (q₁) ≥ hQ Q₁? Actually for q₁' ∈ (max 0 (x-δ), q₁): hQ Q₁ ≤ g_raw q₁'
    -- Simpler: pick q₁' ∈ (max 0 (x - δ), q₁) so g_raw q₁' ≥ hQ Q₁ and |q₁' - x| < δ;
    -- and pick q₂' ∈ (q₂, min 1 (x + δ)) so g_raw q₂' ≤ hQ Q₂ and |q₂' - x| < δ!
    obtain ⟨q₁', hq₁'a, hq₁'b⟩ := exists_rat_btwn hq₁a
    obtain ⟨q₂', hq₂'a, hq₂'b⟩ := exists_rat_btwn hq₂b
    have hQ₁_ub : (hQ Q₁ : ℝ) < g_raw x + ε / 2 := by
      have h1 : (hQ Q₁ : ℝ) ≤ g_raw (q₁' : ℝ) := hg_ge_rat (q₁' : ℝ) Q₁ hq₁'b
      have hdist : dist (q₁' : ℝ) x < δ := by
        rw [Real.dist_eq, abs_lt]
        have : x - δ < (q₁' : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq₁'a
        constructor <;> linarith [hq₁'b, hq₁b]
      have h2 := hδ hdist
      rw [Real.dist_eq, abs_lt] at h2
      linarith
    have hQ₂_lb : g_raw x - ε / 2 < (hQ Q₂ : ℝ) := by
      have h1 : g_raw (q₂' : ℝ) ≤ (hQ Q₂ : ℝ) := hg_le_rat (q₂' : ℝ) Q₂ hq₂'a (le_trans hq₂'b.le (min_le_left _ _))
      have hdist : dist (q₂' : ℝ) x < δ := by
        rw [Real.dist_eq, abs_lt]
        have : (q₂' : ℝ) < x + δ := lt_of_lt_of_le hq₂'b (min_le_right _ _)
        constructor <;> linarith [hq₂a, hq₂'a]
      have h2 := hδ hdist
      rw [Real.dist_eq, abs_lt] at h2
      linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hQ_lim Q₁) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hQ_lim Q₂) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have hk₁ := hN₁ k (le_trans (le_max_left _ _) hk)
    have hk₂ := hN₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, abs_lt] at hk₁ hk₂ ⊢
    have hle1 : fn (sub k) x ≤ fn (sub k) (q₁ : ℝ) := (hfn_adm (sub k)).2.1 hq₁_mem ⟨hx.1.le, hx.2.le⟩ hq₁b.le
    have hle2 : fn (sub k) (q₂ : ℝ) ≤ fn (sub k) x := (hfn_adm (sub k)).2.1 ⟨hx.1.le, hx.2.le⟩ hq₂_mem hq₂a.le
    constructor <;> linarith
  -- Antitone function on [0, 1] has at most countably many discontinuity points!
  have hae_cont : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt g_raw x := by
    -- Extend g_raw to an antitone function on all of ℝ
    let g_ext : ℝ → ℝ := fun x => if x < 0 then 1 else if x ≤ 1 then g_raw x else 0
    have hg_ext_anti : Antitone g_ext := by
      intro x y hxy
      dsimp only [g_ext]
      by_cases hx0 : x < 0
      · simp only [if_pos hx0]
        by_cases hy0 : y < 0
        · simp [if_pos hy0]
        · by_cases hy1 : y ≤ 1
          · simp only [if_neg hy0, if_pos hy1]; exact (hg_bounds y ⟨not_lt.mp hy0, hy1⟩).2
          · simp [if_neg hy0, if_neg hy1]
      · have hy0 : ¬ (y < 0) := fun h => hx0 (lt_of_le_of_lt hxy h)
        by_cases hx1 : x ≤ 1
        · by_cases hy1 : y ≤ 1
          · simp only [if_neg hx0, if_neg hy0, if_pos hx1, if_pos hy1]
            exact hg_anti ⟨not_lt.mp hx0, hx1⟩ ⟨not_lt.mp hy0, hy1⟩ hxy
          · simp only [if_neg hx0, if_neg hy0, if_pos hx1, if_neg hy1]
            exact (hg_bounds x ⟨not_lt.mp hx0, hx1⟩).1
        · have hy1 : ¬ (y ≤ 1) := fun h => hx1 (le_trans hxy h)
          simp only [if_neg hx0, if_neg hy0, if_neg hx1, if_neg hy1, le_rfl]
    have hcount : {x : ℝ | ¬ ContinuousAt g_ext x}.Countable :=
      hg_ext_anti.countable_not_continuousAt
    have hnull_disc : volume {x : ℝ | ¬ ContinuousAt g_ext x} = 0 := hcount.measure_zero volume
    have hnull_end : volume ({(0 : ℝ), 1} : Set ℝ) = 0 := Set.Finite.measure_zero (by simp) volume
    rw [ae_restrict_iff' measurableSet_Icc]
    have hgood : ∀ᵐ x ∂volume, x ∉ ({(0 : ℝ), 1} : Set ℝ) ∧ ContinuousAt g_ext x := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) (measure_union_null hnull_end hnull_disc)
      simp only [mem_setOf_eq, not_and_or, not_not] at hx
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr h
    filter_upwards [hgood] with x ⟨hnotend, hcext⟩ hxI
    have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hxI.1 (fun h => hnotend (by simp [h.symm])),
        lt_of_le_of_ne hxI.2 (fun h => hnotend (by simp [h]))⟩
    refine ⟨hx_Ioo, ?_⟩
    have hev : g_ext =ᶠ[𝓝 x] g_raw := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_Ioo] with y hy
      simp [g_ext, show ¬ (y < 0) by linarith [hy.1], hy.2.le]
    exact hcext.congr hev
  -- Prove g_raw is right-continuous on [0, 1) and left-continuous at 1!
  have hg_right_cont : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt g_raw (Ici x) x := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hx1 : x < 1 := hx.2
    have hgx_eq : g_raw x = sSup {v : ℝ | ∃ q : Q, x < (q.1 : ℝ) ∧ v = (hQ q : ℝ)} := by
      simp [g_raw, hx1]
    obtain ⟨v, ⟨q, hxq, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (hne_gt x hx1)
      (show g_raw x - ε < sSup {v : ℝ | ∃ q : Q, x < (q.1 : ℝ) ∧ v = (hQ q : ℝ)} by rw [← hgx_eq]; linarith)
    refine ⟨(q.1 : ℝ) - x, by linarith, fun y hy hdist => ?_⟩
    have hyx : x ≤ y := hy
    have hyq : y < (q.1 : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist; linarith
    have hy_Icc : y ∈ Icc (0 : ℝ) 1 := ⟨le_trans hx.1 hyx, le_trans hyq.le q.2.2⟩
    have h1 : g_raw y ≤ g_raw x := hg_anti ⟨hx.1, hx.2.le⟩ hy_Icc hyx
    have h2 : (hQ q : ℝ) ≤ g_raw y := hg_ge_rat y q hyq
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- Prove g_raw is log-concave on [0, 1]!
  have hg_lc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → t < 1 →
      g_raw x ^ (1 - t) * g_raw y ^ t ≤ g_raw ((1 - t) * x + t * y) := by
    -- First prove it for continuity points x, y, z ∈ (0, 1) directly from fn (φ k)!
    have hcont_pts : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t → t < 1 →
        ContinuousAt g_raw x → ContinuousAt g_raw y → ContinuousAt g_raw ((1 - t) * x + t * y) →
        g_raw x ^ (1 - t) * g_raw y ^ t ≤ g_raw ((1 - t) * x + t * y) := by
      intro x hx y hy t ht0 ht1 hcx hcy hcz
      have h1 : Tendsto (fun k => fn (sub k) x ^ (1 - t) * fn (sub k) y ^ t) atTop
          (𝓝 (g_raw x ^ (1 - t) * g_raw y ^ t)) := by
        have htx := hg_tend_cont x hx hcx
        have hty := hg_tend_cont y hy hcy
        exact (Tendsto.rpow_const htx (Or.inr (by linarith))).mul
          (Tendsto.rpow_const hty (Or.inr ht0.le))
      have hz_Ioo : (1 - t) * x + t * y ∈ Ioo (0 : ℝ) 1 :=
        convex_Ioo 0 1 hx hy (by linarith) ht0.le (by ring)
      have h2 := hg_tend_cont _ hz_Ioo hcz
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k =>
        (hfn_adm (sub k)).2.2 x ⟨hx.1.le, hx.2.le⟩ y ⟨hy.1.le, hy.2.le⟩ t ht0 ht1)
    -- Next, since continuity points are dense in (0, 1), extend to all x, y ∈ [0, 1) by right-continuity!
    have hdense_cont : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ u ∈ Ioo a b, ContinuousAt g_raw u := by
      intro a b ha hab hb
      have hpos : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      by_contra hall; push_neg at hall
      have hsub : Ioo a b ⊆ {u ∈ Icc (0 : ℝ) 1 | ¬ (u ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt g_raw u)} :=
        fun u hu => ⟨⟨le_trans ha hu.1.le, le_trans hu.2.le hb⟩, fun h => hall u hu h.2⟩
      have hzero : volume {u ∈ Icc (0 : ℝ) 1 | ¬ (u ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt g_raw u)} = 0 := by
        have := hae_cont
        rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at this
        have hset : {u ∈ Icc (0 : ℝ) 1 | ¬ (u ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt g_raw u)} =
            {u : ℝ | ¬ (u ∈ Icc (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt g_raw u)} := by
          ext u; simp only [mem_ofPred_eq, not_imp]
        rw [hset]; exact this
      exact hpos.ne' (measure_mono_null hsub hzero)
    have hopen_lc : ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, ∀ t : ℝ, 0 < t → t < 1 →
        g_raw x ^ (1 - t) * g_raw y ^ t ≤ g_raw ((1 - t) * x + t * y) := by
      intro x hx y hy t ht0 ht1
      -- Pick sequences x_k ↓ x, y_k ↓ y such that x_k, y_k, z_k are ALL continuity points!
      -- Wait: for fixed x, y < 1, for any ε > 0, pick z_c ∈ (z, z + ε) continuity point?
      -- Even easier: for any δ > 0 small, let U_x = Ioo x (x + δ), U_y = Ioo y (y + δ).
      -- Since {discontinuities} is countable, for a fixed continuity point x' ∈ (x, x + δ),
      -- the set {y' ∈ (y, y + δ) : y' or (1-t)x' + t y' is a discontinuity} is countable, so pick y' outside it!
      have happrox : ∀ k : ℕ, ∃ x' y' : ℝ,
          x' ∈ Ioo x (min 1 (x + 1 / ((k : ℝ) + 1))) ∧
          y' ∈ Ioo y (min 1 (y + 1 / ((k : ℝ) + 1))) ∧
          ContinuousAt g_raw x' ∧ ContinuousAt g_raw y' ∧ ContinuousAt g_raw ((1 - t) * x' + t * y') := by
        intro k
        have hkx : x < min 1 (x + 1 / ((k : ℝ) + 1)) := lt_min hx.2 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
        have hky : y < min 1 (y + 1 / ((k : ℝ) + 1)) := lt_min hy.2 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
        obtain ⟨x', hx', hcx'⟩ := hdense_cont x (min 1 (x + 1 / ((k : ℝ) + 1))) hx.1 hkx (min_le_left _ _)
        -- Now find y' ∈ Ioo y (min 1 (y + 1/(k+1))) such that both y' and (1-t)*x' + t*y' are continuity points!
        -- Notice {u ∈ Ioo 0 1 | ¬ ContinuousAt g_raw u} is countable (via g_ext)!
        have hD_count : {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ ¬ ContinuousAt g_raw u}.Countable := by
          let g_ext : ℝ → ℝ := fun u => if u < 0 then 1 else if u ≤ 1 then g_raw u else 0
          have hg_ext_anti : Antitone g_ext := by
            intro u v huv; dsimp only [g_ext]
            by_cases hu0 : u < 0
            · simp only [if_pos hu0]
              by_cases hv0 : v < 0
              · simp [if_pos hv0]
              · by_cases hv1 : v ≤ 1
                · simp only [if_neg hv0, if_pos hv1]; exact (hg_bounds v ⟨not_lt.mp hv0, hv1⟩).2
                · simp [if_neg hv0, if_neg hv1]
            · have hv0 : ¬ (v < 0) := fun h => hu0 (lt_of_le_of_lt huv h)
              by_cases hu1 : u ≤ 1
              · by_cases hv1 : v ≤ 1
                · simp only [if_neg hu0, if_neg hv0, if_pos hu1, if_pos hv1]
                  exact hg_anti ⟨not_lt.mp hu0, hu1⟩ ⟨not_lt.mp hv0, hv1⟩ huv
                · simp only [if_neg hu0, if_neg hv0, if_pos hu1, if_neg hv1]
                  exact (hg_bounds u ⟨not_lt.mp hu0, hu1⟩).1
              · have hv1 : ¬ (v ≤ 1) := fun h => hu1 (le_trans huv h)
                simp only [if_neg hu0, if_neg hv0, if_neg hu1, if_neg hv1, le_rfl]
          refine hg_ext_anti.countable_not_continuousAt.mono ?_
          intro u hu hc
          apply hu.2
          have hev : g_ext =ᶠ[𝓝 u] g_raw := by
            filter_upwards [isOpen_Ioo.mem_nhds hu.1] with w hw
            simp [g_ext, show ¬ (w < 0) by linarith [hw.1], hw.2.le]
          exact hc.congr hev
        let bad : Set ℝ := {u | u ∈ Ioo (0 : ℝ) 1 ∧ ¬ ContinuousAt g_raw u} ∪
            (fun u => (1 - t) * x' + t * u) ⁻¹' {u | u ∈ Ioo (0 : ℝ) 1 ∧ ¬ ContinuousAt g_raw u}
        have hbad_count : bad.Countable := by
          refine hD_count.union ?_
          have hinj : Function.Injective (fun u : ℝ => (1 - t) * x' + t * u) :=
            fun u₁ u₂ h => by nlinarith [ht0]
          exact hD_count.preimage hinj
        have hpos : 0 < volume (Ioo y (min 1 (y + 1 / ((k : ℝ) + 1)))) := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
        have hne : (Ioo y (min 1 (y + 1 / ((k : ℝ) + 1))) \ bad).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
          exact hpos.ne' (measure_mono_null hemp (hbad_count.measure_zero volume))
        obtain ⟨y', hy', hnotbad⟩ := hne
        have hy'_Ioo : y' ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hy.1 hy'.1, lt_of_lt_of_le hy'.2 (min_le_left _ _)⟩
        have hx'_Ioo : x' ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hx'.1, lt_of_lt_of_le hx'.2 (min_le_left _ _)⟩
        have hz'_Ioo : (1 - t) * x' + t * y' ∈ Ioo (0 : ℝ) 1 := convex_Ioo 0 1 hx'_Ioo hy'_Ioo (by linarith) ht0.le (by ring)
        have hcy' : ContinuousAt g_raw y' := by by_contra h; exact hnotbad (Or.inl ⟨hy'_Ioo, h⟩)
        have hcz' : ContinuousAt g_raw ((1 - t) * x' + t * y') := by by_contra h; exact hnotbad (Or.inr ⟨hz'_Ioo, h⟩)
        exact ⟨x', y', hx', hy', hcx', hcy', hcz'⟩
      choose xk yk hxk hyk hcxk hcyk hczk using happrox
      have hxk_tend : Tendsto xk atTop (𝓝[≥] x) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k => (hxk k).1.le⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (show Tendsto (fun k : ℕ => x + 1 / ((k : ℝ) + 1)) atTop (𝓝 x) by
            simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (fun k => (hxk k).1.le) (fun k => le_trans (hxk k).2.le (min_le_right _ _))
      have hyk_tend : Tendsto yk atTop (𝓝[≥] y) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k => (hyk k).1.le⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (show Tendsto (fun k : ℕ => y + 1 / ((k : ℝ) + 1)) atTop (𝓝 y) by
            simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (fun k => (hyk k).1.le) (fun k => le_trans (hyk k).2.le (min_le_right _ _))
      have hzk_tend : Tendsto (fun k => (1 - t) * xk k + t * yk k) atTop (𝓝[≥] ((1 - t) * x + t * y)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨((tendsto_const_nhds.mul (tendsto_nhds_of_tendsto_nhdsWithin hxk_tend)).add
            (tendsto_const_nhds.mul (tendsto_nhds_of_tendsto_nhdsWithin hyk_tend))),
          Eventually.of_forall fun k => show (1 - t) * x + t * y ≤ (1 - t) * xk k + t * yk k by
            nlinarith [(hxk k).1, (hyk k).1, ht0, ht1]⟩
      have hz_Ico : (1 - t) * x + t * y ∈ Ico (0 : ℝ) 1 := ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
      have hlhs : Tendsto (fun k => g_raw (xk k) ^ (1 - t) * g_raw (yk k) ^ t) atTop
          (𝓝 (g_raw x ^ (1 - t) * g_raw y ^ t)) :=
        ((Tendsto.rpow_const ((hg_right_cont x hx).tendsto.comp hxk_tend) (Or.inr (by linarith))).mul
          (Tendsto.rpow_const ((hg_right_cont y hy).tendsto.comp hyk_tend) (Or.inr ht0.le)))
      have hrhs : Tendsto (fun k => g_raw ((1 - t) * xk k + t * yk k)) atTop
          (𝓝 (g_raw ((1 - t) * x + t * y))) :=
        (hg_right_cont _ hz_Ico).tendsto.comp hzk_tend
      refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k => ?_)
      exact hcont_pts (xk k) ⟨lt_of_le_of_lt hx.1 (hxk k).1, lt_of_lt_of_le (hxk k).2 (min_le_left _ _)⟩
        (yk k) ⟨lt_of_le_of_lt hy.1 (hyk k).1, lt_of_lt_of_le (hyk k).2 (min_le_left _ _)⟩
        t ht0 ht1 (hcxk k) (hcyk k) (hczk k)
    -- Finally extend to endpoints x = 1 or y = 1 using g_raw(1) ≤ g_raw(u) for all u < 1!
    intro x hx y hy t ht0 ht1
    by_cases hx1 : x = 1
    · subst hx1
      by_cases hy1 : y = 1
      · subst hy1
        have h1 : (1 - t) * (1 : ℝ) + t * 1 = 1 := by ring
        rw [h1]
        rcases eq_or_lt_of_le (hg_bounds 1 (by norm_num)).1 with h0 | hp
        · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
        · rw [← Real.rpow_add hp]; simp
      · have hy_lt : y < 1 := lt_of_le_of_ne hy.2 hy1
        have hz_lt : (1 - t) * 1 + t * y < 1 := by nlinarith
        -- For every u ∈ (y, 1), g_raw 1 ≤ g_raw u and (1-t)*u + t*y → (1-t)*1 + t*y from below!
        -- Wait: from below, g_raw is antitone so g_raw((1-t)*u + t*y) ≥ g_raw((1-t)*1 + t*y)!
        -- We want g_raw 1 ^ (1-t) * g_raw y ^ t ≤ g_raw((1-t)*1 + t*y)!
        -- Take u ↑ 1 and use left-continuity? NO! Take s ∈ (0, 1) with (1-t)*1 + t*y < (1-s)*u + s*y? No:
        -- For ANY δ > 0 with z + δ < 1, pick u < 1 and y' > y so that (1-t)*u + t*y' = z + δ?
        -- EVEN BETTER: g_raw(1) = inf_{q < 1} hQ q ≤ g_raw(u) for ALL u < 1, AND if we approximate z from ABOVE
        -- by increasing y to y_k ↓ y and u_k ↑ 1 with (1-t)*u_k + t*y_k ≥ z!
        -- Pick u_k = 1 - t/(k+1) and y_k = y + (1-t)/(k+1) -> (1-t)*u_k + t*y_k = z EXACTLY!!
        have h1t_pos : 0 < 1 - t := by linarith
        have hev : ∀ᶠ k : ℕ in atTop, y + (1 - t) / ((k : ℝ) + 1) < 1 ∧ 0 < 1 - t / ((k : ℝ) + 1) := by
          have h1 : Tendsto (fun k : ℕ => y + (1 - t) / ((k : ℝ) + 1)) atTop (𝓝 y) := by
            simpa [div_eq_mul_inv] using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - t))
          have h2 : Tendsto (fun k : ℕ => 1 - t / ((k : ℝ) + 1)) atTop (𝓝 1) := by
            simpa [div_eq_mul_inv] using tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t)
          exact (h1.eventually (gt_mem_nhds hy_lt)).and (h2.eventually (lt_mem_nhds zero_lt_one))
        have hstep : ∀ᶠ k : ℕ in atTop,
            g_raw 1 ^ (1 - t) * g_raw (y + (1 - t) / ((k : ℝ) + 1)) ^ t ≤ g_raw ((1 - t) * 1 + t * y) := by
          filter_upwards [hev] with k ⟨hyk1, huk0⟩
          have huk_lt1 : 1 - t / ((k : ℝ) + 1) < 1 := by linarith [show (0 : ℝ) < t / ((k : ℝ) + 1) by positivity]
          have hyk_ge : y ≤ y + (1 - t) / ((k : ℝ) + 1) := by linarith [show (0 : ℝ) < (1 - t) / ((k : ℝ) + 1) by positivity]
          have hcomb : (1 - t) * (1 - t / ((k : ℝ) + 1)) + t * (y + (1 - t) / ((k : ℝ) + 1)) =
              (1 - t) * 1 + t * y := by ring
          have h1 : g_raw 1 ≤ g_raw (1 - t / ((k : ℝ) + 1)) :=
            hg_anti ⟨huk0.le, huk_lt1.le⟩ (by norm_num) huk_lt1.le
          calc g_raw 1 ^ (1 - t) * g_raw (y + (1 - t) / ((k : ℝ) + 1)) ^ t
              ≤ g_raw (1 - t / ((k : ℝ) + 1)) ^ (1 - t) * g_raw (y + (1 - t) / ((k : ℝ) + 1)) ^ t :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (hg_bounds 1 (by norm_num)).1 h1 (by linarith))
                  (Real.rpow_nonneg (hg_bounds _ ⟨le_trans hy.1 hyk_ge, hyk1.le⟩).1 _)
            _ ≤ g_raw ((1 - t) * (1 - t / ((k : ℝ) + 1)) + t * (y + (1 - t) / ((k : ℝ) + 1))) :=
                hopen_lc _ ⟨huk0.le, huk_lt1⟩ _ ⟨le_trans hy.1 hyk_ge, hyk1⟩ t ht0 ht1
            _ = g_raw ((1 - t) * 1 + t * y) := by rw [hcomb]
        have hyk_tend : Tendsto (fun k : ℕ => y + (1 - t) / ((k : ℝ) + 1)) atTop (𝓝[≥] y) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa [div_eq_mul_inv] using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - t)),
            Eventually.of_forall fun k => show y ≤ y + (1 - t) / ((k : ℝ) + 1) by
              linarith [show (0 : ℝ) < (1 - t) / ((k : ℝ) + 1) by positivity]⟩
        have hlhs : Tendsto (fun k : ℕ => g_raw 1 ^ (1 - t) * g_raw (y + (1 - t) / ((k : ℝ) + 1)) ^ t) atTop
            (𝓝 (g_raw 1 ^ (1 - t) * g_raw y ^ t)) :=
          tendsto_const_nhds.mul (Tendsto.rpow_const ((hg_right_cont y ⟨hy.1, hy_lt⟩).tendsto.comp hyk_tend) (Or.inr ht0.le))
        exact le_of_tendsto hlhs hstep
    · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
      by_cases hy1 : y = 1
      · subst hy1
        have h1t_pos : 0 < 1 - t := by linarith
        have hev : ∀ᶠ k : ℕ in atTop, x + t / ((k : ℝ) + 1) < 1 ∧ 0 < 1 - (1 - t) / ((k : ℝ) + 1) := by
          have h1 : Tendsto (fun k : ℕ => x + t / ((k : ℝ) + 1)) atTop (𝓝 x) := by
            simpa [div_eq_mul_inv] using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t)
          have h2 : Tendsto (fun k : ℕ => 1 - (1 - t) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
            simpa [div_eq_mul_inv] using tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - t))
          exact (h1.eventually (gt_mem_nhds hx_lt)).and (h2.eventually (lt_mem_nhds zero_lt_one))
        have hstep : ∀ᶠ k : ℕ in atTop,
            g_raw (x + t / ((k : ℝ) + 1)) ^ (1 - t) * g_raw 1 ^ t ≤ g_raw ((1 - t) * x + t * 1) := by
          filter_upwards [hev] with k ⟨hxk1, huk0⟩
          have huk_lt1 : 1 - (1 - t) / ((k : ℝ) + 1) < 1 := by linarith [show (0 : ℝ) < (1 - t) / ((k : ℝ) + 1) by positivity]
          have hxk_ge : x ≤ x + t / ((k : ℝ) + 1) := by linarith [show (0 : ℝ) < t / ((k : ℝ) + 1) by positivity]
          have hcomb : (1 - t) * (x + t / ((k : ℝ) + 1)) + t * (1 - (1 - t) / ((k : ℝ) + 1)) =
              (1 - t) * x + t * 1 := by ring
          have h1 : g_raw 1 ≤ g_raw (1 - (1 - t) / ((k : ℝ) + 1)) :=
            hg_anti ⟨huk0.le, huk_lt1.le⟩ (by norm_num) huk_lt1.le
          calc g_raw (x + t / ((k : ℝ) + 1)) ^ (1 - t) * g_raw 1 ^ t
              ≤ g_raw (x + t / ((k : ℝ) + 1)) ^ (1 - t) * g_raw (1 - (1 - t) / ((k : ℝ) + 1)) ^ t :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (hg_bounds 1 (by norm_num)).1 h1 ht0.le)
                  (Real.rpow_nonneg (hg_bounds _ ⟨le_trans hx.1 hxk_ge, hxk1.le⟩).1 _)
            _ ≤ g_raw ((1 - t) * (x + t / ((k : ℝ) + 1)) + t * (1 - (1 - t) / ((k : ℝ) + 1))) :=
                hopen_lc _ ⟨le_trans hx.1 hxk_ge, hxk1⟩ _ ⟨huk0.le, huk_lt1⟩ t ht0 ht1
            _ = g_raw ((1 - t) * x + t * 1) := by rw [hcomb]
        have hxk_tend : Tendsto (fun k : ℕ => x + t / ((k : ℝ) + 1)) atTop (𝓝[≥] x) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa [div_eq_mul_inv] using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t),
            Eventually.of_forall fun k => show x ≤ x + t / ((k : ℝ) + 1) by
              linarith [show (0 : ℝ) < t / ((k : ℝ) + 1) by positivity]⟩
        have hlhs : Tendsto (fun k : ℕ => g_raw (x + t / ((k : ℝ) + 1)) ^ (1 - t) * g_raw 1 ^ t) atTop
            (𝓝 (g_raw x ^ (1 - t) * g_raw 1 ^ t)) :=
          (Tendsto.rpow_const ((hg_right_cont x ⟨hx.1, hx_lt⟩).tendsto.comp hxk_tend) (Or.inr (by linarith))).mul
            tendsto_const_nhds
        exact le_of_tendsto hlhs hstep
      · exact hopen_lc x ⟨hx.1, hx_lt⟩ y ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩ t ht0 ht1
  have hg_adm : Admissible g_raw := ⟨hg_bounds, hg_anti, hg_lc⟩
  -- Dominated convergence: ∫ fn (φ k) → ∫ g_raw = μ, and Phi (fn (φ k)) → Phi g_raw = M_sup!
  have hae_lim : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun k => fn (sub k) x) atTop (𝓝 (g_raw x)) :=
    hae_cont.mono fun x ⟨hx, hc⟩ => hg_tend_cont x hx hc
  have hg_mass : (∫ x in Icc (0 : ℝ) 1, g_raw x) = μ := by
    have htend : Tendsto (fun k => ∫ x in Icc (0 : ℝ) 1, fn (sub k) x) atTop
        (𝓝 (∫ x in Icc (0 : ℝ) 1, g_raw x)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => aestronglyMeasurable_of_antitoneOn (hfn_adm (sub k)).2.1)
        (integrableOn_const (hs := by simp))
        (fun k => by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg ((hfn_adm (sub k)).1 x hx).1]
          exact ((hfn_adm (sub k)).1 x hx).2)
        hae_lim
    have hconst : (fun k => ∫ x in Icc (0 : ℝ) 1, fn (sub k) x) = fun _ => μ := funext fun k => hfn_mass (sub k)
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hg_Phi : Phi g_raw = M_sup := by
    have htend : Tendsto (fun k => Phi (fn (sub k))) atTop (𝓝 (Phi g_raw)) := by
      unfold Phi
      refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
        (fun k => ((aestronglyMeasurable_of_antitoneOn (hfn_adm (sub k)).2.1).pow 3).add
          (((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).aestronglyMeasurable).mul
            (aestronglyMeasurable_of_antitoneOn (hfn_adm (sub k)).2.1)))
        (integrableOn_const (hs := by simp))
        (fun k => by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          have h0 := ((hfn_adm (sub k)).1 x hx).1
          have h1 := ((hfn_adm (sub k)).1 x hx).2
          have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
          have h3 : fn (sub k) x ^ 3 ≤ 1 := pow_le_one₀ h0 h1
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith)
        (hae_lim.mono fun x hx => (hx.pow 3).add (tendsto_const_nhds.mul hx))
    have htend2 : Tendsto (fun k => Phi (fn (sub k))) atTop (𝓝 M_sup) := hfn_tend.comp hsub_mono.tendsto_atTop
    exact tendsto_nhds_unique htend htend2
  refine ⟨g_raw, hg_adm, hg_mass, fun g hg hgm => ?_⟩
  rw [hg_Phi]
  exact le_csSup hS_bdd ⟨g, hg, hgm, rfl⟩

/-! ### Section 6: Main Theorem `strip_1d_ineq` -/

/-- **Lemma 12.1 (§12, eq. `strip3`).** -/
theorem strip_1d_ineq (f : ℝ → ℝ)
    (hf0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hf1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1)
    (hanti : AntitoneOn f (Icc (0 : ℝ) 1))
    (hlc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) * x + t * y)) :
    let μ : ℝ := ∫ x in Icc (0 : ℝ) 1, f x
    (∫ x in Icc (0 : ℝ) 1, (f x ^ 3 + 3 * x ^ 2 * f x)) ≤ μ + μ ^ 3 ∧
    ((∫ x in Icc (0 : ℝ) 1, (f x ^ 3 + 3 * x ^ 2 * f x)) = μ + μ ^ 3 ↔
      (∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = μ) ∨
      (∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = (Icc (0 : ℝ) μ).indicator (fun _ => 1) x)) := by
  intro μ
  have hf : Admissible f := ⟨fun x hx => ⟨hf0 x hx, hf1 x hx⟩, hanti, hlc⟩
  have hint := integrableOn_of_admissible hf
  have hμ0 : 0 ≤ μ := setIntegral_nonneg measurableSet_Icc fun x hx => hf0 x hx
  have hμ1 : μ ≤ 1 := by
    have hle := setIntegral_mono_on hint.1 (integrableOn_const (hs := by simp)) measurableSet_Icc hf1
    simpa [setIntegral_const] using hle
  -- Equality sufficiency (←) holds for ALL μ ∈ [0, 1]
  have heq_suff : ((∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = μ) ∨
      (∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = (Icc (0 : ℝ) μ).indicator (fun _ => 1) x)) →
      Phi f = μ + μ ^ 3 := by
    rintro (hconst | hind)
    · unfold Phi
      have hae : (fun x : ℝ => f x ^ 3 + 3 * x ^ 2 * f x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun x => μ ^ 3 + 3 * x ^ 2 * μ :=
        hconst.mono fun x hx => by dsimp only; rw [hx]
      rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2 * μ).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, integral_pow]
      simp; ring
    · unfold Phi
      have hae : (fun x : ℝ => f x ^ 3 + 3 * x ^ 2 * f x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun x => (Icc (0 : ℝ) μ).indicator (fun _ => (1 : ℝ)) x ^ 3 +
            3 * x ^ 2 * (Icc (0 : ℝ) μ).indicator (fun _ => (1 : ℝ)) x :=
        hind.mono fun x hx => by dsimp only; rw [hx]
      rw [integral_congr_ae hae]
      rcases eq_or_lt_of_le hμ0 with h0 | hp
      · have h0' : μ = 0 := h0.symm
        rw [h0']
        have hnull : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
            (Icc (0 : ℝ) 0).indicator (fun _ => (1 : ℝ)) x = 0 := by
          have : volume ({(0 : ℝ)} : Set ℝ) = 0 := Set.Finite.measure_zero (Set.finite_singleton (0 : ℝ)) volume
          rw [ae_restrict_iff' measurableSet_Icc]
          have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simpa using this
          filter_upwards [hne] with x hx _
          exact indicator_of_notMem (fun (h : x ∈ Icc (0 : ℝ) 0) => hx (le_antisymm h.2 h.1)) _
        have hae0 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
            (Icc (0 : ℝ) 0).indicator (fun _ => (1 : ℝ)) x ^ 3 +
              3 * x ^ 2 * (Icc (0 : ℝ) 0).indicator (fun _ => (1 : ℝ)) x = (0 : ℝ) :=
          hnull.mono fun x hx => by rw [hx]; ring
        rw [integral_congr_ae hae0, integral_zero]; ring
      · have hrect := rect_slack hp hμ1 zero_lt_one le_rfl
        dsimp only at hrect
        have hμ_r : (∫ x in Icc (0 : ℝ) 1, (Icc (0 : ℝ) μ).indicator (fun _ => (1 : ℝ)) x) = μ := by
          simpa using hrect.1
        rw [hμ_r] at hrect
        unfold Phi at hrect
        linarith [hrect.2]
  -- Boundary case μ = 0
  rcases eq_or_lt_of_le hμ0 with hμ_eq0 | hμ_pos
  · have hf_ae0 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = 0 := by
      have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f :=
        ae_restrict_of_forall_mem measurableSet_Icc hf0
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hint.1).mp hμ_eq0.symm
    have hconst : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = μ := by
      rwa [← hμ_eq0]
    have hPhi_eq : Phi f = μ + μ ^ 3 := heq_suff (Or.inl hconst)
    exact ⟨hPhi_eq.le, ⟨fun _ => Or.inl hconst, fun _ => hPhi_eq⟩⟩
  -- Boundary case μ = 1 vs interior case 0 < μ < 1
  rcases eq_or_lt_of_le hμ1 with hμ_eq1 | hμ_lt1
  · -- Boundary case μ = 1
    have hf_ae1 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = 1 := by
      have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun x => 1 - f x) :=
        ae_restrict_of_forall_mem measurableSet_Icc fun x hx => sub_nonneg.mpr (hf1 x hx)
      have hint_sub : IntegrableOn (fun x => 1 - f x) (Icc (0 : ℝ) 1) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).sub hint.1
      have hzero : (∫ x in Icc (0 : ℝ) 1, (1 - f x)) = 0 := by
        rw [integral_sub (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) hint.1, setIntegral_const]
        change (volume.real (Icc (0 : ℝ) 1)) * 1 - μ = 0
        simp [hμ_eq1]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_sub).mp hzero
      exact hae0.mono fun x hx => by change 1 - f x = 0 at hx; linarith
    have hconst : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = μ := by
      rwa [hμ_eq1]
    have hPhi_eq : Phi f = μ + μ ^ 3 := heq_suff (Or.inl hconst)
    exact ⟨hPhi_eq.le, ⟨fun _ => Or.inl hconst, fun _ => hPhi_eq⟩⟩
  · -- Main interior case: 0 < μ < 1!
    have hmax_bound : ∀ g : ℝ → ℝ, Admissible g → (∫ x in Icc (0 : ℝ) 1, g x) = μ →
        (∀ h, Admissible h → (∫ x in Icc (0 : ℝ) 1, h x) = μ → Phi h ≤ Phi g) →
        Phi g ≤ μ + μ ^ 3 ∧
        (Phi g = μ + μ ^ 3 →
          (∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), g x = μ) ∨
          (∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), g x = (Icc (0 : ℝ) μ).indicator (fun _ => 1) x)) := by
      intro g hg hgm hmax
      rcases maximizer_classification hg (by rw [hgm]; exact hμ_pos) (by rw [hgm]; exact hμ_lt1)
          (fun h hh hhm => hmax h hh (by rw [← hgm]; exact hhm)) with
        ⟨b, c, hb0, hb1, hc0, hc1, hae⟩ | ⟨a, b, lam, ha0, hab, hb1, hlam, hae⟩
      · have hPhi_eq : Phi g = Phi ((Icc (0 : ℝ) b).indicator (fun _ => c)) := by
          unfold Phi; exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
        have hm_eq : μ = ∫ x in Icc (0 : ℝ) 1, (Icc (0 : ℝ) b).indicator (fun _ => c) x := by
          rw [← hgm]; exact integral_congr_ae hae
        obtain ⟨hm_bc, hslack⟩ := rect_slack hb0 hb1 hc0 hc1
        rw [← hm_eq] at hm_bc hslack
        have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
        have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
        have hprod_nn : 0 ≤ b * c * (1 - b ^ 2) * (1 - c ^ 2) := by positivity
        refine ⟨by linarith [hPhi_eq, hslack], fun heq => ?_⟩
        have hprod0 : b * c * (1 - b ^ 2) * (1 - c ^ 2) = 0 := by linarith [hPhi_eq, hslack, heq]
        have hbc_ne : b * c ≠ 0 := (mul_pos hb0 hc0).ne'
        have hor : 1 - b ^ 2 = 0 ∨ 1 - c ^ 2 = 0 := by
          rcases mul_eq_zero.mp hprod0 with h1 | h2
          · rcases mul_eq_zero.mp h1 with h3 | h4
            · exact absurd h3 hbc_ne
            · exact Or.inl h4
          · exact Or.inr h2
        rcases hor with hb_sq | hc_sq
        · have hb_eq1 : b = 1 := by nlinarith
          have hc_eqμ : c = μ := by nlinarith [hm_bc, hb_eq1]
          left
          filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with x hx hxI
          rw [hx, hb_eq1, hc_eqμ, indicator_of_mem hxI]
        · have hc_eq1 : c = 1 := by nlinarith
          have hb_eqμ : b = μ := by nlinarith [hm_bc, hc_eq1]
          right
          filter_upwards [hae] with x hx
          rw [hx, hb_eqμ, hc_eq1]
      · exfalso
        have hPhi_eq : Phi g = Phi ((Icc (0 : ℝ) b).indicator (fun t => Real.exp (-lam * max (t - a) 0))) := by
          unfold Phi; exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
        have hm_eq : μ = ∫ x in Icc (0 : ℝ) 1, (Icc (0 : ℝ) b).indicator (fun t => Real.exp (-lam * max (t - a) 0)) x := by
          rw [← hgm]; exact integral_congr_ae hae
        have hstrict := hinge_exp_strict ha0 hab hb1 hlam
        dsimp only at hstrict
        rw [← hm_eq, ← hPhi_eq] at hstrict
        have hconst_adm : Admissible (fun _ => μ) := by
          refine ⟨fun _ _ => ⟨hμ_pos.le, hμ_lt1.le⟩, antitoneOn_const, fun _ _ _ _ t _ _ => ?_⟩
          rw [← Real.rpow_add hμ_pos]; simp
        have hconst_mass : (∫ _x in Icc (0 : ℝ) 1, μ) = μ := by simp [setIntegral_const]
        have hconst_Phi : Phi (fun _ => μ) = μ + μ ^ 3 := by
          have := rect_slack zero_lt_one le_rfl hμ_pos hμ_lt1.le
          dsimp only at this
          have hrew : Phi (fun _ => μ) = Phi ((Icc (0 : ℝ) 1).indicator (fun _ => μ)) := by
            unfold Phi
            refine setIntegral_congr_fun measurableSet_Icc fun x hx => by simp [hx]
          have hm1 : (∫ x in Icc (0 : ℝ) 1, (Icc (0 : ℝ) 1).indicator (fun _ => μ) x) = μ := by
            simpa using this.1
          rw [hm1] at this
          rw [hrew]; linarith [this.2]
        have hle := hmax (fun _ => μ) hconst_adm hconst_mass
        linarith
    obtain ⟨fstar, hfstar_adm, hfstar_mass, hfstar_max⟩ := exists_maximizer hμ_pos hμ_lt1
    have hstar_le : Phi fstar ≤ μ + μ ^ 3 := (hmax_bound fstar hfstar_adm hfstar_mass hfstar_max).1
    have hf_le : Phi f ≤ μ + μ ^ 3 := le_trans (hfstar_max f hf rfl) hstar_le
    refine ⟨hf_le, ⟨fun heq => ?_, heq_suff⟩⟩
    have hf_max : ∀ h, Admissible h → (∫ x in Icc (0 : ℝ) 1, h x) = μ → Phi h ≤ Phi f :=
      fun h hh hhm => by
        change Phi f = μ + μ ^ 3 at heq
        rw [heq]
        exact le_trans (hfstar_max h hh hhm) hstar_le
    exact (hmax_bound f hf rfl hf_max).2 heq

end CubeTV.Proofs.Strip1D
