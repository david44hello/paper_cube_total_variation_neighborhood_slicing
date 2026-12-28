-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.Foundations
public import CubeTV.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.ScalarMarginals

/-!
# Lemma 2.1 (`lem:scalar`, §2)

1. `scalar_logConcave_second_moment`: 1D log-concave density on `[-1, 1]` with mean `z` satisfies
   `3 * E[Y^2] - 1 ≤ C * z^2`.
2. `cube_logConcave_trace_lower` assumes `n ≥ 1` and measurable `f` nonnegative and log-concave on `Q_n`.
   For integrable `f` of positive cube integral, `-(∫ totalScore * f ∂cubeProb) ≥ -C * (∑ (∫ x_i * f ∂cubeProb)^2) / (∫ f ∂cubeProb)`.
3. `cube_bounded_first_moment`: measurable `0 ≤ h ≤ 1` on `Q_n` with mean `b > 0` satisfies
   `∑ (∫ x_i * h ∂cubeProb)^2 ≤ (C * b * √(log(e / b)))^2`.
-/

/-! ### Elementary hyperbolic / subgaussian & measure helpers -/

private lemma ae_cubeProb_mem (n : ℕ) : ∀ᵐ x ∂(cubeProb n), x ∈ cube n := by
  rw [ae_iff]; unfold cubeProb
  rw [Measure.smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have h : {a : Space n | a ∉ cube n} ∩ cube n = ∅ := by ext a; simp
  rw [h, measure_empty, smul_zero]

private lemma integral_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using integrable_zero α ℝ μ, by simp⟩
  | @insert a t ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add ht_int, by rw [integral_add ha_int ht_int, ht_eq]⟩

private lemma tendsto_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma my_hasDerivAt_sinh (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have h1 : Real.sinh = fun s => (Real.exp s - Real.exp (-s)) / 2 := funext Real.sinh_eq
  rw [h1, Real.cosh_eq]
  have hd : HasDerivAt (fun s => (Real.exp s - Real.exp (-s)) / 2)
      ((Real.exp t - Real.exp (-t) * (-1)) / 2) t :=
    ((Real.hasDerivAt_exp t).sub ((hasDerivAt_id t).neg.exp)).div_const 2
  convert hd using 1; ring

private lemma my_hasDerivAt_cosh (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  have h1 : Real.cosh = fun s => (Real.exp s + Real.exp (-s)) / 2 := funext Real.cosh_eq
  rw [h1, Real.sinh_eq]
  have hd : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2)
      ((Real.exp t + Real.exp (-t) * (-1)) / 2) t :=
    ((Real.hasDerivAt_exp t).add ((hasDerivAt_id t).neg.exp)).div_const 2
  convert hd using 1; ring

private lemma my_diff_sinh : Differentiable ℝ Real.sinh := fun t => (my_hasDerivAt_sinh t).differentiableAt
private lemma my_diff_cosh : Differentiable ℝ Real.cosh := fun t => (my_hasDerivAt_cosh t).differentiableAt

private lemma one_le_cosh (u : ℝ) : 1 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  have h : 0 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_nonneg _
  have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

private lemma le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_sinh.sub continuous_id).continuousOn)
      ((my_diff_sinh.sub differentiable_id).differentiableOn) fun t _ => ?_
    have hd : HasDerivAt (fun s : ℝ => Real.sinh s - s) (Real.cosh t - 1) t :=
      (my_hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]; linarith [one_le_cosh t]
  have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [Real.sinh_zero, sub_zero] at this
  linarith

private lemma sq_le_mul_sinh (u : ℝ) : u ^ 2 ≤ u * Real.sinh u := by
  rcases le_total 0 u with hu | hu
  · nlinarith [le_sinh_of_nonneg hu]
  · have h := le_sinh_of_nonneg (neg_nonneg.mpr hu)
    rw [Real.sinh_neg] at h
    nlinarith

private lemma cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  wlog hu : 0 ≤ u generalizing u
  · have := this (-u) (by linarith)
    simpa [Real.cosh_neg] using this
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    have hmono : MonotoneOn (fun s : ℝ => s * Real.cosh s - Real.sinh s) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
        ((differentiable_id.mul my_diff_cosh).sub my_diff_sinh).differentiableOn
        fun s hs => ?_
      have hd : HasDerivAt (fun r : ℝ => r * Real.cosh r - Real.sinh r) (s * Real.sinh s) s := by
        have h1 := (hasDerivAt_id s).mul (my_hasDerivAt_cosh s)
        have h2 := my_hasDerivAt_sinh s
        convert h1.sub h2 using 1
        · ext r; simp
        · simp only [id_eq]; ring
      rw [hd.deriv]
      exact le_trans (sq_nonneg s) (sq_le_mul_sinh s)
    have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [zero_mul, Real.sinh_zero, sub_self] at this
    linarith
  have hanti : AntitoneOn (fun t : ℝ => Real.cosh t * Real.exp (-(t ^ 2 / 2))) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (by fun_prop : Continuous fun t : ℝ => Real.cosh t * Real.exp (-(t ^ 2 / 2))).continuousOn
      (my_diff_cosh.mul ((differentiable_id.pow 2 |>.div_const 2 |>.neg).exp)).differentiableOn
      fun t ht => ?_
    have ht0 : 0 ≤ t := by
      rw [interior_Ici] at ht; exact ht.le
    have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-t) t := by
      have h1' : HasDerivAt (fun r : ℝ => r ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      exact h1'.neg
    have hd : HasDerivAt (fun r : ℝ => Real.cosh r * Real.exp (-(r ^ 2 / 2)))
        ((Real.sinh t - t * Real.cosh t) * Real.exp (-(t ^ 2 / 2))) t := by
      convert (my_hasDerivAt_cosh t).mul h1.exp using 1; ring
    rw [hd.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hsinh_le t ht0]) (Real.exp_pos _).le
  have hg := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [Real.cosh_zero, zero_pow (by omega : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one] at hg
  have hmul := mul_le_mul_of_nonneg_right hg (Real.exp_pos (u ^ 2 / 2)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

private lemma cosh_sub_one_le_on_Icc {u : ℝ} (hu : |u| ≤ 2) :
    Real.cosh u - 1 ≤ (Real.cosh 2 / 2) * u ^ 2 := by
  wlog hu0 : 0 ≤ u generalizing u
  · have := this (u := -u) (by simpa using hu) (by linarith)
    simpa [Real.cosh_neg] using this
  have hu2 : u ≤ 2 := by rwa [abs_of_nonneg hu0] at hu
  have hcosh_mono : MonotoneOn Real.cosh (Icc (0 : ℝ) 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) Real.continuous_cosh.continuousOn
      my_diff_cosh.differentiableOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(my_hasDerivAt_cosh t).deriv]
    exact le_trans ht.1.le (le_sinh_of_nonneg ht.1.le)
  have hq' : ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ Real.cosh 2 * t - Real.sinh t := by
    intro t ht
    have hmono : MonotoneOn (fun s : ℝ => Real.cosh 2 * s - Real.sinh s) (Icc (0 : ℝ) 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
        ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
        ((differentiable_id.const_mul _).sub my_diff_sinh).differentiableOn fun s hs => ?_
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun r : ℝ => Real.cosh 2 * r - Real.sinh r) (Real.cosh 2 - Real.cosh s) s := by
        have h1 : HasDerivAt (fun r : ℝ => Real.cosh 2 * r) (Real.cosh 2) s := by
          simpa using (hasDerivAt_id s).const_mul (Real.cosh 2)
        exact h1.sub (my_hasDerivAt_sinh s)
      rw [hd.deriv]
      linarith [hcosh_mono ⟨hs.1.le, hs.2.le⟩ ⟨by norm_num, le_rfl⟩ hs.2.le]
    have := hmono ⟨le_rfl, by norm_num⟩ ht ht.1
    simp only [mul_zero, Real.sinh_zero, sub_self] at this
    exact this
  have hq : MonotoneOn (fun s : ℝ => (Real.cosh 2 / 2) * s ^ 2 - (Real.cosh s - 1)) (Icc (0 : ℝ) 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
      (by fun_prop : Continuous fun s : ℝ => (Real.cosh 2 / 2) * s ^ 2 - (Real.cosh s - 1)).continuousOn
      (((differentiable_id.pow 2).const_mul _).sub (my_diff_cosh.sub (differentiable_const 1))).differentiableOn
      fun s hs => ?_
    rw [interior_Icc] at hs
    have hd : HasDerivAt (fun r : ℝ => (Real.cosh 2 / 2) * r ^ 2 - (Real.cosh r - 1))
        (Real.cosh 2 * s - Real.sinh s) s := by
      have h1 := ((hasDerivAt_pow 2 s).const_mul (Real.cosh 2 / 2))
      have h2 := (my_hasDerivAt_cosh s).sub_const 1
      convert h1.sub h2 using 1; ring
    rw [hd.deriv]
    exact hq' s ⟨hs.1.le, hs.2.le⟩
  have := hq ⟨le_rfl, by norm_num⟩ ⟨hu0, hu2⟩ hu0
  simp only [zero_pow (by omega : 2 ≠ 0), mul_zero, Real.cosh_zero, sub_self] at this
  linarith

/-! ### Part 1: 1D log-concave second moment bound -/

/-- **Lemma 2.1, Part 1 (§2 `lem:scalar`).** -/
theorem scalar_logConcave_second_moment :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : ℝ → ℝ),
        (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g x) →
        Measurable g →
        (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, 0 < t → t < 1 →
          g x ^ (1 - t) * g y ^ t ≤ g ((1 - t) * x + t * y)) →
        (∫ x in Icc (-1 : ℝ) 1, g x) = 1 →
        let z : ℝ := ∫ x in Icc (-1 : ℝ) 1, x * g x
        3 * (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * g x) - 1 ≤ C * z ^ 2 := by
  refine ⟨8000, by norm_num, fun g hg0 hgm hglc hgmass => ?_⟩
  intro z
  have hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume :=
    Integrable.of_integral_ne_zero (by rw [hgmass]; exact one_ne_zero)
  have hgx_int : IntegrableOn (fun x => x * g x) (Icc (-1 : ℝ) 1) volume := by
    refine Integrable.mono' hg_int (continuous_id.aestronglyMeasurable.mul hgm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x hx)]
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    nlinarith [hg0 x hx]
  have hgx2_int : IntegrableOn (fun x => x ^ 2 * g x) (Icc (-1 : ℝ) 1) volume := by
    refine Integrable.mono' hg_int ((continuous_pow 2).aestronglyMeasurable.mul hgm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (hg0 x hx)]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith [hg0 x hx]
  -- Trivial case: |z| ≥ 1/4
  by_cases hz_big : (1 / 4 : ℝ) ≤ |z|
  · have hle1 : (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * g x) ≤ 1 := by
      calc ∫ x in Icc (-1 : ℝ) 1, x ^ 2 * g x
          ≤ ∫ x in Icc (-1 : ℝ) 1, g x :=
            setIntegral_mono_on hgx2_int hg_int measurableSet_Icc fun x hx => by
              have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
              nlinarith [hg0 x hx]
        _ = 1 := hgmass
    have hz2 : (1 / 16 : ℝ) ≤ z ^ 2 := by nlinarith [sq_abs z]
    linarith
  push_neg at hz_big
  -- Main case: |z| < 1/4. Define exponential tilt family p_t(x) = exp(t * x) / Z(t) for t ∈ [-2, 2]!
  let Z : ℝ → ℝ := fun t => ∫ x in Icc (-1 : ℝ) 1, Real.exp (t * x)
  let M1 : ℝ → ℝ := fun t => ∫ x in Icc (-1 : ℝ) 1, x * Real.exp (t * x)
  let M2 : ℝ → ℝ := fun t => ∫ x in Icc (-1 : ℝ) 1, x ^ 2 * Real.exp (t * x)
  let μ_tilt : ℝ → ℝ := fun t => M1 t / Z t
  have hZ_even : ∀ t, Z t = ∫ x in Icc (-1 : ℝ) 1, Real.cosh (t * x) := by
    intro t
    have hneg : (∫ x in Icc (-1 : ℝ) 1, Real.exp (t * (-x))) = Z t := by
      dsimp only [Z]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      simpa using intervalIntegral.integral_comp_neg (fun x => Real.exp (t * x)) (a := (-1 : ℝ)) (b := 1)
    have hadd : (∫ x in Icc (-1 : ℝ) 1, (Real.exp (t * x) + Real.exp (t * (-x)))) = 2 * Z t := by
      rw [integral_add
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (t * x)).continuousOn.integrableOn_compact isCompact_Icc)
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (t * (-x))).continuousOn.integrableOn_compact isCompact_Icc),
        hneg]
      dsimp only [Z]; ring
    have hcosh : (fun x : ℝ => Real.cosh (t * x)) =
        fun x => (1 / 2 : ℝ) * (Real.exp (t * x) + Real.exp (t * (-x))) := by
      ext x; rw [Real.cosh_eq, mul_neg]; ring
    rw [hcosh, integral_const_mul, hadd]; ring
  have hZ_ge2 : ∀ t, 2 ≤ Z t := by
    intro t; rw [hZ_even t]
    have hle : (∫ _x in Icc (-1 : ℝ) 1, (1 : ℝ)) ≤ ∫ x in Icc (-1 : ℝ) 1, Real.cosh (t * x) :=
      setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
        ((by fun_prop : Continuous fun x : ℝ => Real.cosh (t * x)).continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc fun x _ => one_le_cosh (t * x)
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc] at hle
    norm_num at hle; linarith
  have hZ_le_8 : ∀ t ∈ Icc (-2 : ℝ) 2, Z t ≤ 2 * Real.cosh 2 := by
    intro t ht; rw [hZ_even t]
    have hle : (∫ x in Icc (-1 : ℝ) 1, Real.cosh (t * x)) ≤ ∫ _x in Icc (-1 : ℝ) 1, Real.cosh 2 := by
      refine setIntegral_mono_on
        ((by fun_prop : Continuous fun x : ℝ => Real.cosh (t * x)).continuousOn.integrableOn_compact isCompact_Icc)
        (integrableOn_const (hs := by simp)) measurableSet_Icc fun x hx => ?_
      have habs : |t * x| ≤ 2 := by
        rw [abs_mul]
        have h1 : |t| ≤ 2 := abs_le.mpr ht
        have h2 : |x| ≤ 1 := abs_le.mpr hx
        nlinarith [abs_nonneg t, abs_nonneg x]
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp (t * x) ≤ Real.exp 2 := Real.exp_le_exp.mpr (abs_le.mp habs).2
      have h2 : Real.exp (-(t * x)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).1])
      have h3 : Real.exp (-2) ≤ Real.exp (t * x) := Real.exp_le_exp.mpr (abs_le.mp habs).1
      -- Actually cosh (t * x) ≤ cosh 2 directly since cosh u = cosh |u| and cosh is monotone on [0, ∞)!
      have hcosh_ab : Real.cosh (t * x) = Real.cosh |t * x| := by
        rcases le_total 0 (t * x) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Real.cosh_neg]
      rw [← Real.cosh_eq, ← Real.cosh_eq, hcosh_ab]
      have hmono : MonotoneOn Real.cosh (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
          my_diff_cosh.differentiableOn fun s hs => by
            rw [interior_Ici] at hs; rw [(my_hasDerivAt_cosh s).deriv]
            exact le_trans hs.le (le_sinh_of_nonneg hs.le)
      exact hmono (abs_nonneg _) (by norm_num) habs
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc] at hle
    norm_num at hle; linarith
  have hM1_sinh : ∀ t, M1 t = ∫ x in Icc (-1 : ℝ) 1, x * Real.sinh (t * x) := by
    intro t
    have hneg : (∫ x in Icc (-1 : ℝ) 1, (-x) * Real.exp (t * (-x))) = M1 t := by
      dsimp only [M1]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      simpa using intervalIntegral.integral_comp_neg (fun x => x * Real.exp (t * x)) (a := (-1 : ℝ)) (b := 1)
    have hadd : (∫ x in Icc (-1 : ℝ) 1, (x * Real.exp (t * x) + (-x) * Real.exp (t * (-x)))) = 2 * M1 t := by
      rw [integral_add
        ((by fun_prop : Continuous fun x : ℝ => x * Real.exp (t * x)).continuousOn.integrableOn_compact isCompact_Icc)
        ((by fun_prop : Continuous fun x : ℝ => (-x) * Real.exp (t * (-x))).continuousOn.integrableOn_compact isCompact_Icc),
        hneg]
      dsimp only [M1]; ring
    have hsinh : (fun x : ℝ => x * Real.sinh (t * x)) =
        fun x => (1 / 2 : ℝ) * (x * Real.exp (t * x) + (-x) * Real.exp (t * (-x))) := by
      ext x; rw [Real.sinh_eq, mul_neg]; ring
    rw [hsinh, integral_const_mul, hadd]; ring
  have htM1_ge : ∀ t, (2 / 3 : ℝ) * t ^ 2 ≤ t * M1 t := by
    intro t
    rw [hM1_sinh t, ← integral_const_mul]
    have hle : (∫ x in Icc (-1 : ℝ) 1, (t * x) ^ 2) ≤ ∫ x in Icc (-1 : ℝ) 1, t * (x * Real.sinh (t * x)) :=
      setIntegral_mono_on
        ((by fun_prop : Continuous fun x : ℝ => (t * x) ^ 2).continuousOn.integrableOn_compact isCompact_Icc)
        ((by fun_prop : Continuous fun x : ℝ => t * (x * Real.sinh (t * x))).continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc fun x _ => by
          have := sq_le_mul_sinh (t * x)
          linarith
    have hval : (∫ x in Icc (-1 : ℝ) 1, (t * x) ^ 2) = (2 / 3 : ℝ) * t ^ 2 := by
      have hfun : (fun x : ℝ => (t * x) ^ 2) = fun x => t ^ 2 * x ^ 2 := by ext x; ring
      rw [hfun, integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
      ring
    linarith
  -- Continuity of Z, M1, μ_tilt on [-2, 2] via dominated convergence
  have hZ_cont : ContinuousOn Z (Icc (-2 : ℝ) 2) := by
    refine ContinuousOn.comp (g := fun t : ℝ => ∫ x in Icc (-1 : ℝ) 1, Real.exp (t * x))
      (f := id) ?_ continuousOn_id (mapsTo_id _)
    intro t ht
    refine ContinuousWithinAt.mono ?_ Subset.rfl
    have hc : ContinuousWithinAt (fun s => ∫ x in Icc (-1 : ℝ) 1, Real.exp (s * x)) (Icc (-2 : ℝ) 2) t := by
      refine continuousWithinAt_of_dominated (bound := fun _ => Real.exp 2)
        (Eventually.of_forall fun s =>
          (by fun_prop : Continuous fun x : ℝ => Real.exp (s * x)).aestronglyMeasurable)
        (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          have h1 : |s| ≤ 2 := abs_le.mpr hs
          have h2 : |x| ≤ 1 := abs_le.mpr hx
          have : s * x ≤ |s * x| := le_abs_self _
          rw [abs_mul] at this; nlinarith [abs_nonneg s, abs_nonneg x])
        (integrableOn_const (hs := by simp))
        (Eventually.of_forall fun x => (by fun_prop : Continuous fun s : ℝ => Real.exp (s * x)).continuousWithinAt)
    exact hc
  have hM1_cont : ContinuousOn M1 (Icc (-2 : ℝ) 2) := by
    intro t ht
    refine continuousWithinAt_of_dominated (bound := fun _ => Real.exp 2)
      (Eventually.of_forall fun s =>
        (by fun_prop : Continuous fun x : ℝ => x * Real.exp (s * x)).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |s| ≤ 2 := abs_le.mpr hs
        have h2 : |x| ≤ 1 := abs_le.mpr hx
        have he : Real.exp (s * x) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by
          have : s * x ≤ |s * x| := le_abs_self _
          rw [abs_mul] at this; nlinarith [abs_nonneg s, abs_nonneg x])
        nlinarith [Real.exp_pos (s * x), abs_nonneg x])
      (integrableOn_const (hs := by simp))
      (Eventually.of_forall fun x => (by fun_prop : Continuous fun s : ℝ => x * Real.exp (s * x)).continuousWithinAt)
  have hμ_cont : ContinuousOn μ_tilt (Icc (-2 : ℝ) 2) :=
    hM1_cont.div hZ_cont fun t _ => (lt_of_lt_of_le (by norm_num) (hZ_ge2 t)).ne'
  -- Check μ_tilt (-2) ≤ -1/4 and 1/4 ≤ μ_tilt 2 (since cosh 2 < 4, Z(2) < 8, M1(2) ≥ 4/3 -> μ_tilt(2) ≥ 1/6...
  -- Wait: 2 * cosh 2 = e^2 + e^{-2} < 7.39 + 0.14 = 7.53 < 8, and M1(2) = (e^2 + 3 e^{-2})/4 > 1.9!
  -- Actually let's check our lower bound htM1_ge at t = 2: 2 * M1 2 ≥ 8/3 => M1 2 ≥ 4/3, and Z 2 ≤ 8 => μ_tilt 2 ≥ 1/6!
  -- Wait: 1/6 < 1/4! So use |z| < 1/8 (or check t = 3)! Let's check |z| < 1/8:
  -- For |z| ≥ 1/8: 3 * E[x^2] - 1 ≤ 2 ≤ 128 * z^2 ≤ 2000 * z^2!!
  -- And at t = 2: μ_tilt 2 ≥ (4/3) / (2 * cosh 2) ≥ (4/3) / 8 = 1/6 > 1/8!!
  -- Even cleaner: check cosh 2 < 4 via Real.exp_one_lt_d9: e < 2.72 => e^2 < 7.4, e^{-2} < 1 => e^2 + e^{-2} < 8.4 -> 2*cosh 2 < 8.4!
  -- So (4/3) / 8.4 = 10/63 > 1/7 > 1/8!!
  -- Wait: we only had hz_big at 1/4 above; let's handle |z| ≥ 1/8 cleanly right here!
  by_cases hz_mid : (1 / 12 : ℝ) ≤ |z|
  · have hle1 : (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * g x) ≤ 1 := by
      calc ∫ x in Icc (-1 : ℝ) 1, x ^ 2 * g x
          ≤ ∫ x in Icc (-1 : ℝ) 1, g x :=
            setIntegral_mono_on hgx2_int hg_int measurableSet_Icc fun x hx => by
              have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
              nlinarith [hg0 x hx]
        _ = 1 := hgmass
    have hz2 : (1 / 144 : ℝ) ≤ z ^ 2 := by nlinarith [sq_abs z]
    linarith
  push_neg at hz_mid
  have hcosh2_lt : Real.cosh 2 < 7 := by
    rw [Real.cosh_eq]
    have hthird : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have he13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      rw [Real.exp_neg] at hthird
      have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at hthird
      linarith
    have he1 : Real.exp 1 ≤ 27 / 8 := by
      have : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num
      rw [this]
      calc (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he13 3
        _ = 27 / 8 := by norm_num
    have he2 : Real.exp 2 < 12 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith [Real.exp_pos 1]
    have hem2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hμ2 : (1 / 12 : ℝ) < μ_tilt 2 := by
    dsimp only [μ_tilt]
    have hZ_pos : 0 < Z 2 := lt_of_lt_of_le (by norm_num) (hZ_ge2 2)
    have hZ_ub : Z 2 < 14 := lt_of_le_of_lt (hZ_le_8 2 (by norm_num)) (by linarith)
    have hM1_lb : (4 / 3 : ℝ) ≤ M1 2 := by linarith [htM1_ge 2]
    rw [lt_div_iff₀ hZ_pos]; linarith
  have hμm2 : μ_tilt (-2) < -(1 / 12 : ℝ) := by
    dsimp only [μ_tilt]
    have hZ_pos : 0 < Z (-2) := lt_of_lt_of_le (by norm_num) (hZ_ge2 (-2))
    have hZ_ub : Z (-2) < 14 := lt_of_le_of_lt (hZ_le_8 (-2) (by norm_num)) (by linarith)
    have hM1_ub : M1 (-2) ≤ -(4 / 3 : ℝ) := by linarith [htM1_ge (-2)]
    rw [div_lt_iff₀ hZ_pos]; linarith
  -- By IVT, pick t ∈ [-2, 2] with μ_tilt t = z!
  have hz_mem : z ∈ Icc (μ_tilt (-2)) (μ_tilt 2) := by
    have := abs_lt.mp hz_mid
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2) hμ_cont hz_mem
  -- Define exponential tilt density p(x) = exp(t * x) / Z t
  let p : ℝ → ℝ := fun x => Real.exp (t * x) / Z t
  have hZt_pos : 0 < Z t := lt_of_lt_of_le (by norm_num) (hZ_ge2 t)
  have hp_pos : ∀ x, 0 < p x := fun x => div_pos (Real.exp_pos _) hZt_pos
  have hp_mass : (∫ x in Icc (-1 : ℝ) 1, p x) = 1 := by
    dsimp only [p]; rw [integral_div]; exact div_self hZt_pos.ne'
  have hp_mean : (∫ x in Icc (-1 : ℝ) 1, x * p x) = z := by
    have hfun : (fun x : ℝ => x * p x) = fun x => (x * Real.exp (t * x)) / Z t := by ext x; dsimp only [p]; ring
    rw [hfun, integral_div]; exact ht_eq
  -- Crossing comparison: ∫ x^2 * g ≤ ∫ x^2 * p!
  have h2nd_le : (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * g x) ≤ ∫ x in Icc (-1 : ℝ) 1, x ^ 2 * p x := by
    let I : Set ℝ := {x ∈ Icc (-1 : ℝ) 1 | p x < g x}
    have hp_int : IntegrableOn p (Icc (-1 : ℝ) 1) volume :=
      (by unfold p; fun_prop : Continuous p).continuousOn.integrableOn_compact isCompact_Icc
    have hpx_int : IntegrableOn (fun x => x * p x) (Icc (-1 : ℝ) 1) volume :=
      (by unfold p; fun_prop : Continuous fun x => x * p x).continuousOn.integrableOn_compact isCompact_Icc
    have hpx2_int : IntegrableOn (fun x => x ^ 2 * p x) (Icc (-1 : ℝ) 1) volume :=
      (by unfold p; fun_prop : Continuous fun x => x ^ 2 * p x).continuousOn.integrableOn_compact isCompact_Icc
    by_cases hIne : I.Nonempty
    · have hI_bddA : BddAbove I := ⟨1, fun _ hx => hx.1.2⟩
      have hI_bddB : BddBelow I := ⟨-1, fun _ hx => hx.1.1⟩
      let a := sInf I
      let b := sSup I
      have hab : a ≤ b := by obtain ⟨u, hu⟩ := hIne; exact le_trans (csInf_le hI_bddB hu) (le_csSup hI_bddA hu)
      have hmid_ge : ∀ x ∈ Ioo a b, p x ≤ g x := by
        intro x hx
        obtain ⟨u, huI, hux⟩ := exists_lt_of_csInf_lt hIne hx.1
        obtain ⟨v, hvI, hxv⟩ := exists_lt_of_lt_csSup hIne hx.2
        have huv : 0 < v - u := by linarith
        set θ := (x - u) / (v - u) with hθ_def
        have hθ0 : 0 < θ := div_pos (by linarith) huv
        have hθ1 : θ < 1 := (div_lt_one huv).mpr (by linarith)
        have hx_comb : (1 - θ) * u + θ * v = x := by
          rw [hθ_def]; field_simp [huv.ne']; ring
        have hlc := hglc u huI.1 v hvI.1 θ hθ0 hθ1
        rw [hx_comb] at hlc
        have hp_aff : p u ^ (1 - θ) * p v ^ θ = p x := by
          dsimp only [p]
          rw [Real.div_rpow (Real.exp_pos _).le hZt_pos.le, Real.div_rpow (Real.exp_pos _).le hZt_pos.le,
            div_mul_div_comm, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
            ← Real.rpow_add hZt_pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
          congr 2
          have : t * u * (1 - θ) + t * v * θ = t * ((1 - θ) * u + θ * v) := by ring
          rw [this, hx_comb]
        have hpow_le : p u ^ (1 - θ) * p v ^ θ ≤ g u ^ (1 - θ) * g v ^ θ :=
          mul_le_mul (Real.rpow_le_rpow (hp_pos u).le huI.2.le (by linarith))
            (Real.rpow_le_rpow (hp_pos v).le hvI.2.le hθ0.le)
            (Real.rpow_nonneg (hp_pos v).le _) (Real.rpow_nonneg (hg0 u huI.1) _)
        linarith
      -- For every x ∈ [-1, 1] \ {a, b}, (x - a) * (x - b) * (g x - p x) ≤ 0!
      have hquad_nonpos : ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          (x - a) * (x - b) * (g x - p x) ≤ 0 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hnull : volume ({a, b} : Set ℝ) = 0 :=
          Set.Finite.measure_zero ((Set.finite_singleton b).insert a) volume
        have hne : ∀ᵐ x ∂volume, x ≠ a ∧ x ≠ b := by
          rw [ae_iff]
          refine measure_mono_null (fun x hx => ?_) hnull
          simp only [mem_setOf_eq, not_and_or, not_not] at hx
          rcases hx with rfl | rfl <;> simp
        filter_upwards [hne] with x ⟨hxa, hxb⟩ hxI
        by_cases h1 : x < a
        · have hnot : x ∉ I := fun hm => not_le_of_gt h1 (csInf_le hI_bddB hm)
          have hgp : g x ≤ p x := not_lt.mp fun hlt => hnot ⟨hxI, hlt⟩
          have hq : 0 ≤ (x - a) * (x - b) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          nlinarith
        · have hxa' : a < x := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm hxa)
          by_cases h2 : x < b
          · have hgp : p x ≤ g x := hmid_ge x ⟨hxa', h2⟩
            have hq : (x - a) * (x - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
            nlinarith
          · have hxb' : b < x := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm hxb)
            have hnot : x ∉ I := fun hm => not_le_of_gt hxb' (le_csSup hI_bddA hm)
            have hgp : g x ≤ p x := not_lt.mp fun hlt => hnot ⟨hxI, hlt⟩
            have hq : 0 ≤ (x - a) * (x - b) := mul_nonneg (by linarith) (by linarith)
            nlinarith
      have hint_quad : IntegrableOn (fun x => (x - a) * (x - b) * (g x - p x)) (Icc (-1 : ℝ) 1) volume := by
        have hrew : (fun x => (x - a) * (x - b) * (g x - p x)) =
            fun x => ((x ^ 2 * g x - x ^ 2 * p x) - (a + b) * (x * g x - x * p x)) + a * b * (g x - p x) := by
          ext x; ring
        rw [hrew]
        exact (((hgx2_int.sub hpx2_int).sub ((hgx_int.sub hpx_int).const_mul (a + b))).add
          ((hg_int.sub hp_int).const_mul (a * b)))
      have hint_le0 : (∫ x in Icc (-1 : ℝ) 1, (x - a) * (x - b) * (g x - p x)) ≤ 0 := by
        have h0 := integral_mono_ae hint_quad (integrableOn_zero) hquad_nonpos
        rwa [integral_zero] at h0
      have hexp : (∫ x in Icc (-1 : ℝ) 1, (x - a) * (x - b) * (g x - p x)) =
          (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * g x) - (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * p x) := by
        have hrew : (fun x => (x - a) * (x - b) * (g x - p x)) =
            fun x => ((x ^ 2 * g x - x ^ 2 * p x) - (a + b) * (x * g x - x * p x)) + a * b * (g x - p x) := by
          ext x; ring
        have h1 : IntegrableOn (fun x => x ^ 2 * g x - x ^ 2 * p x) (Icc (-1 : ℝ) 1) volume := hgx2_int.sub hpx2_int
        have h2 : IntegrableOn (fun x => (a + b) * (x * g x - x * p x)) (Icc (-1 : ℝ) 1) volume :=
          (hgx_int.sub hpx_int).const_mul (a + b)
        have h12 : IntegrableOn (fun x => (x ^ 2 * g x - x ^ 2 * p x) - (a + b) * (x * g x - x * p x))
            (Icc (-1 : ℝ) 1) volume := h1.sub h2
        have h3 : IntegrableOn (fun x => a * b * (g x - p x)) (Icc (-1 : ℝ) 1) volume :=
          (hg_int.sub hp_int).const_mul (a * b)
        rw [hrew, integral_add h12 h3, integral_sub h1 h2,
          integral_sub hgx2_int hpx2_int, integral_const_mul, integral_sub hgx_int hpx_int,
          integral_const_mul, integral_sub hg_int hp_int, hgmass, hp_mass, hp_mean]
        change ((∫ x in Icc (-1 : ℝ) 1, x ^ 2 * g x) - (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * p x)) -
            (a + b) * (z - z) + a * b * (1 - 1) = _
        ring
      linarith
    · -- I is empty: g x ≤ p x for all x ∈ [-1, 1], and ∫ g = ∫ p = 1 ⇒ g =ᵃᵉ p!
      have hgp : ∀ x ∈ Icc (-1 : ℝ) 1, g x ≤ p x := fun x hx =>
        not_lt.mp fun hlt => hIne ⟨x, hx, hlt⟩
      exact setIntegral_mono_on hgx2_int hpx2_int measurableSet_Icc fun x hx =>
        mul_le_mul_of_nonneg_left (hgp x hx) (sq_nonneg x)
  -- Finally bound 3 * ∫ x^2 * p - 1 ≤ 2000 * z^2!
  have hscore_p : 3 * (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * p x) - 1 ≤ 10 * t ^ 2 := by
    have hrew : 3 * (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * p x) - 1 =
        (∫ x in Icc (-1 : ℝ) 1, (3 * x ^ 2 - 1) * Real.cosh (t * x)) / Z t := by
      have h1 : (∫ x in Icc (-1 : ℝ) 1, x ^ 2 * p x) = M2 t / Z t := by
        have : (fun x : ℝ => x ^ 2 * p x) = fun x => (x ^ 2 * Real.exp (t * x)) / Z t := by
          ext x; dsimp only [p]; ring
        rw [this, integral_div]
      have hM2_cosh : M2 t = ∫ x in Icc (-1 : ℝ) 1, x ^ 2 * Real.cosh (t * x) := by
        have hneg : (∫ x in Icc (-1 : ℝ) 1, (-x) ^ 2 * Real.exp (t * (-x))) = M2 t := by
          dsimp only [M2]
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          have hcomp := intervalIntegral.integral_comp_neg (fun x => x ^ 2 * Real.exp (t * x)) (a := (-1 : ℝ)) (b := 1)
          simp only [neg_neg] at hcomp
          exact hcomp
        have hadd : (∫ x in Icc (-1 : ℝ) 1, (x ^ 2 * Real.exp (t * x) + (-x) ^ 2 * Real.exp (t * (-x)))) = 2 * M2 t := by
          rw [integral_add
            ((by fun_prop : Continuous fun x : ℝ => x ^ 2 * Real.exp (t * x)).continuousOn.integrableOn_compact isCompact_Icc)
            ((by fun_prop : Continuous fun x : ℝ => (-x) ^ 2 * Real.exp (t * (-x))).continuousOn.integrableOn_compact isCompact_Icc),
            hneg]
          dsimp only [M2]; ring
        have hcosh : (fun x : ℝ => x ^ 2 * Real.cosh (t * x)) =
            fun x => (1 / 2 : ℝ) * (x ^ 2 * Real.exp (t * x) + (-x) ^ 2 * Real.exp (t * (-x))) := by
          ext x; rw [Real.cosh_eq, mul_neg]; ring
        rw [hcosh, integral_const_mul, hadd]; ring
      set A := ∫ x in Icc (-1 : ℝ) 1, x ^ 2 * Real.cosh (t * x) with hA_def
      rw [h1, hM2_cosh,
        show 3 * (A / Z t) - 1 = (3 * A - Z t) / Z t by field_simp [hZt_pos.ne'],
        hA_def, hZ_even t, ← integral_const_mul, ← integral_sub
          ((by fun_prop : Continuous fun x : ℝ => 3 * (x ^ 2 * Real.cosh (t * x))).continuousOn.integrableOn_compact isCompact_Icc)
          ((by fun_prop : Continuous fun x : ℝ => Real.cosh (t * x)).continuousOn.integrableOn_compact isCompact_Icc)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => by ring
    have hzero_sc : (∫ x in Icc (-1 : ℝ) 1, (3 * x ^ 2 - 1 : ℝ)) = 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
      norm_num
    have hnum_le : (∫ x in Icc (-1 : ℝ) 1, (3 * x ^ 2 - 1) * Real.cosh (t * x)) ≤ 20 * t ^ 2 := by
      have hsub : (∫ x in Icc (-1 : ℝ) 1, (3 * x ^ 2 - 1) * Real.cosh (t * x)) =
          ∫ x in Icc (-1 : ℝ) 1, (3 * x ^ 2 - 1) * (Real.cosh (t * x) - 1) := by
        have hfun : (fun x : ℝ => (3 * x ^ 2 - 1) * (Real.cosh (t * x) - 1)) =
            fun x => (3 * x ^ 2 - 1) * Real.cosh (t * x) - (3 * x ^ 2 - 1) := by ext x; ring
        rw [hfun, integral_sub
          ((by fun_prop : Continuous fun x : ℝ => (3 * x ^ 2 - 1) * Real.cosh (t * x)).continuousOn.integrableOn_compact isCompact_Icc)
          ((by fun_prop : Continuous fun x : ℝ => (3 * x ^ 2 - 1 : ℝ)).continuousOn.integrableOn_compact isCompact_Icc),
          hzero_sc, sub_zero]
      rw [hsub]
      calc ∫ x in Icc (-1 : ℝ) 1, (3 * x ^ 2 - 1) * (Real.cosh (t * x) - 1)
          ≤ ∫ _x in Icc (-1 : ℝ) 1, (Real.cosh 2) * t ^ 2 := by
            refine setIntegral_mono_on
              ((by fun_prop : Continuous fun x : ℝ => (3 * x ^ 2 - 1) * (Real.cosh (t * x) - 1)).continuousOn.integrableOn_compact isCompact_Icc)
              (integrableOn_const (hs := by simp)) measurableSet_Icc fun x hx => ?_
            have htx : |t * x| ≤ 2 := by
              rw [abs_mul]; nlinarith [abs_le.mpr ht_Icc, abs_le.mpr hx, abs_nonneg t, abs_nonneg x]
            have hc1 : 0 ≤ Real.cosh (t * x) - 1 := sub_nonneg.mpr (one_le_cosh _)
            have hc2 : Real.cosh (t * x) - 1 ≤ (Real.cosh 2 / 2) * (t * x) ^ 2 := cosh_sub_one_le_on_Icc htx
            have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
            have h3x : 3 * x ^ 2 - 1 ≤ 2 := by linarith
            have htx2 : (t * x) ^ 2 ≤ t ^ 2 := by
              have : (t * x) ^ 2 = t ^ 2 * x ^ 2 := by ring
              rw [this]; nlinarith [sq_nonneg t]
            have hcosh2_pos : 0 ≤ Real.cosh 2 := by linarith [one_le_cosh 2]
            nlinarith
        _ = 2 * Real.cosh 2 * t ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num; ring
        _ ≤ 20 * t ^ 2 := by nlinarith [hcosh2_lt, sq_nonneg t]
    rw [hrew, div_le_iff₀ hZt_pos]
    nlinarith [hZ_ge2 t, hnum_le, sq_nonneg t]
  -- Lower bound |z| = |M1 t| / Z t ≥ (2/3) * |t| / 14 = |t| / 21 => t^2 ≤ 441 * z^2!
  have ht2_le : t ^ 2 ≤ 500 * z ^ 2 := by
    have hZ_ub : Z t < 14 := lt_of_le_of_lt (hZ_le_8 t ht_Icc) (by linarith)
    have htz : (2 / 3 : ℝ) * t ^ 2 ≤ t * (z * Z t) := by
      have h1 : M1 t = z * Z t := by
        have := ht_eq; dsimp only [μ_tilt] at this; exact (div_eq_iff hZt_pos.ne').mp this
      rw [← h1]; exact htM1_ge t
    have habs : (2 / 3 : ℝ) * t ^ 2 ≤ |t| * (|z| * Z t) := by
      calc (2 / 3 : ℝ) * t ^ 2 ≤ t * (z * Z t) := htz
        _ ≤ |t * (z * Z t)| := le_abs_self _
        _ = |t| * (|z| * Z t) := by rw [abs_mul, abs_mul, abs_of_pos hZt_pos]
    have h2 : (2 / 3 : ℝ) * |t| ≤ 14 * |z| := by
      by_cases ht0 : t = 0
      · simp [ht0, abs_nonneg z]
      · have htp : 0 < |t| := abs_pos.mpr ht0
        have hsq : |t| * ((2 / 3 : ℝ) * |t|) ≤ |t| * (14 * |z|) := by
          have : |t| * ((2 / 3 : ℝ) * |t|) = (2 / 3 : ℝ) * t ^ 2 := by rw [← mul_assoc, mul_comm |t|, mul_assoc, ← sq, sq_abs]
          rw [this]
          nlinarith [abs_nonneg z]
        exact le_of_mul_le_mul_left hsq htp
    have hsq2 : ((2 / 3 : ℝ) * |t|) ^ 2 ≤ (14 * |z|) ^ 2 := by nlinarith [abs_nonneg t, abs_nonneg z]
    have ht_sq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have hz_sq : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    rw [ht_sq, hz_sq]; nlinarith
  nlinarith

/-! ### Part 2: nD log-concave trace lower bound on `Q_n` -/

/-- **Lemma 2.1, Part 2 (§2 `lem:scalar` on `Q_n`).** -/
theorem cube_logConcave_trace_lower :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (f : Space n → ℝ),
        (∀ x ∈ cube n, 0 ≤ f x) →
        Measurable f →
        (∀ x ∈ cube n, ∀ y ∈ cube n, ∀ t : ℝ, 0 < t → t < 1 →
          f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
        Integrable f (cubeProb n) →
        0 < (∫ x, f x ∂(cubeProb n)) →
        -C * (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) /
          (∫ x, f x ∂(cubeProb n)) ≤
          -(∫ x, totalScore x * f x ∂(cubeProb n)) := by
  obtain ⟨C, hC0, h1d⟩ := scalar_logConcave_second_moment
  refine ⟨C, hC0, fun n hn f hf0 hfm hflc hfint hfpos => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set I := ∫ x, f x ∂(cubeProb (m + 1)) with hI_def
  -- Step 1: Prove the bound first for bounded nonnegative log-concave functions f ≤ M!
  have hbounded : ∀ (M : ℝ), 0 < M → ∀ (f : Space (m + 1) → ℝ),
      (∀ x ∈ cube (m + 1), 0 ≤ f x ∧ f x ≤ M) →
      Measurable f →
      (∀ x ∈ cube (m + 1), ∀ y ∈ cube (m + 1), ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
      0 < (∫ x, f x ∂(cubeProb (m + 1))) →
      -C * (∑ i : Fin (m + 1), (∫ x, x i * f x ∂(cubeProb (m + 1))) ^ 2) /
        (∫ x, f x ∂(cubeProb (m + 1))) ≤
        -(∫ x, totalScore x * f x ∂(cubeProb (m + 1))) := by
    intro M hM f hfbd hfm hflc hfpos
    set I := ∫ x, f x ∂(cubeProb (m + 1)) with hI_def
    have hcoord : ∀ i : Fin (m + 1),
        (∫ x, coordScore i x * f x ∂(cubeProb (m + 1))) ≤
          C * (∫ x, x i * f x ∂(cubeProb (m + 1))) ^ 2 / I := by
      intro i
      let e : Space (m + 1) ≃ᵐ ℝ × Space m := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
      have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
      let g : ℝ → ℝ := fun t => (∫ y in cube m, f (e.symm (t, y))) / ((2 : ℝ) ^ (m + 1) * I)
      have hden_pos : 0 < (2 : ℝ) ^ (m + 1) * I := by positivity
      have hmem_Q : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ cube m, e.symm (s, y) ∈ cube (m + 1) := by
        intro s hs y hy; rw [Witnesses.cube_eq_pi]; intro k
        by_cases hki : k = i
        · subst hki; simpa [e] using hs
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simpa [e] using (Witnesses.cube_eq_pi m ▸ hy) j (mem_univ j)
      have hgm : Measurable g := by
        have hf_comp : Measurable (Function.uncurry fun t (y : Space m) =>
            (cube m).indicator (fun z => f (e.symm (t, z))) y) := by
          have hrew : (Function.uncurry fun t (y : Space m) =>
              (cube m).indicator (fun z => f (e.symm (t, z))) y) =
              (Set.univ ×ˢ cube m).indicator (fun q : ℝ × Space m => f (e.symm q)) := by
            ext ⟨t, y⟩; by_cases hy : y ∈ cube m <;> simp [hy]
          rw [hrew]
          exact (hfm.comp e.symm.measurable).indicator
            (MeasurableSet.univ.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
        have hint_m : Measurable (fun t : ℝ => ∫ y in cube m, f (e.symm (t, y))) := by
          have heq : (fun t : ℝ => ∫ y in cube m, f (e.symm (t, y))) =
              fun t => ∫ y : Space m, (cube m).indicator (fun y => f (e.symm (t, y))) y := by
            ext t; rw [integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet]
          rw [heq]
          exact hf_comp.stronglyMeasurable.integral_prod_right'.measurable
        exact hint_m.div_const _
      have hg0 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ g t := fun t ht =>
        div_nonneg (setIntegral_nonneg (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
          fun y hy => (hfbd _ (hmem_Q t ht y hy)).1) hden_pos.le
      have hslice_int : ∀ s ∈ Icc (-1 : ℝ) 1, IntegrableOn (fun y : Space m => f (e.symm (s, y))) (cube m) volume := by
        intro s hs
        haveI : IsFiniteMeasure (volume.restrict (cube m)) :=
          ⟨by simpa using (Witnesses.cube_symmBody m).compact.measure_lt_top⟩
        have hm_s : Measurable (fun y : Space m => f (e.symm (s, y))) :=
          hfm.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
        refine Integrable.of_bound hm_s.aestronglyMeasurable M ?_
        filter_upwards [ae_restrict_mem (Witnesses.cube_symmBody m).compact.isClosed.measurableSet] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (hfbd _ (hmem_Q s hs y hy)).1]
        exact (hfbd _ (hmem_Q s hs y hy)).2
      -- Log-concavity of g via Prékopa–Leindler (`PDE.PrekopaLeindlerProof.ennreal_vec`)!
      have hglc : ∀ t₁ ∈ Icc (-1 : ℝ) 1, ∀ t₂ ∈ Icc (-1 : ℝ) 1, ∀ θ : ℝ, 0 < θ → θ < 1 →
          g t₁ ^ (1 - θ) * g t₂ ^ θ ≤ g ((1 - θ) * t₁ + θ * t₂) := by
        intro t₁ ht₁ t₂ ht₂ θ hθ0 hθ1
        have h1θ : 0 < 1 - θ := by linarith
        set t := (1 - θ) * t₁ + θ * t₂ with ht_def
        have htI : t ∈ Icc (-1 : ℝ) 1 := convex_Icc (-1 : ℝ) 1 ht₁ ht₂ h1θ.le hθ0.le (by ring)
        let φ₁ : Space m → ℝ≥0∞ := (cube m).indicator fun y => ENNReal.ofReal (f (e.symm (t₁, y)))
        let φ₂ : Space m → ℝ≥0∞ := (cube m).indicator fun y => ENNReal.ofReal (f (e.symm (t₂, y)))
        let φ₃ : Space m → ℝ≥0∞ := (cube m).indicator fun y => ENNReal.ofReal (f (e.symm (t, y)))
        have hPL := PDE.PrekopaLeindlerProof.ennreal_vec m h1θ (by linarith : 1 - θ < 1)
          (f := φ₁) (g := φ₂) (k := φ₃)
          ((ENNReal.measurable_ofReal.comp (hfm.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))).indicator
            (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
          ((ENNReal.measurable_ofReal.comp (hfm.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))).indicator
            (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
          ((ENNReal.measurable_ofReal.comp (hfm.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))).indicator
            (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
          (fun x y => by
            have h11 : 1 - (1 - θ) = θ := by ring
            rw [h11]
            by_cases hx : x ∈ cube m
            · by_cases hy : y ∈ cube m
              · have hxy : (1 - θ) • x + θ • y ∈ cube m :=
                  (Witnesses.cube_symmBody m).convex hx hy h1θ.le hθ0.le (by ring)
                simp only [φ₁, φ₂, φ₃, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hxy]
                rw [ENNReal.ofReal_rpow_of_nonneg (hfbd _ (hmem_Q t₁ ht₁ x hx)).1 h1θ.le,
                  ENNReal.ofReal_rpow_of_nonneg (hfbd _ (hmem_Q t₂ ht₂ y hy)).1 hθ0.le,
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg (hfbd _ (hmem_Q t₁ ht₁ x hx)).1 _)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hlin : e.symm (t, (1 - θ) • x + θ • y) =
                    (1 - θ) • e.symm (t₁, x) + θ • e.symm (t₂, y) := by
                  ext k; by_cases hki : k = i
                  · subst hki; simp [e, ht_def]
                  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [e]
                rw [hlin]
                exact hflc _ (hmem_Q t₁ ht₁ x hx) _ (hmem_Q t₂ ht₂ y hy) θ hθ0 hθ1
              · simp [φ₂, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hθ0]
            · simp [φ₁, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos h1θ])
        have h11 : 1 - (1 - θ) = θ := by ring
        rw [h11] at hPL
        have hlint_eq : ∀ s ∈ Icc (-1 : ℝ) 1,
            (∫⁻ y : Space m, (cube m).indicator (fun y => ENNReal.ofReal (f (e.symm (s, y)))) y) =
              ENNReal.ofReal (∫ y in cube m, f (e.symm (s, y))) := by
          intro s hs
          rw [lintegral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet,
            ofReal_integral_eq_lintegral_ofReal (hslice_int s hs)
              (ae_restrict_of_forall_mem (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
                fun y hy => (hfbd _ (hmem_Q s hs y hy)).1)]
        rw [show φ₁ = (cube m).indicator fun y => ENNReal.ofReal (f (e.symm (t₁, y))) from rfl,
          show φ₂ = (cube m).indicator fun y => ENNReal.ofReal (f (e.symm (t₂, y))) from rfl,
          show φ₃ = (cube m).indicator fun y => ENNReal.ofReal (f (e.symm (t, y))) from rfl,
          hlint_eq t₁ ht₁, hlint_eq t₂ ht₂, hlint_eq t htI] at hPL
        have hnn : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ ∫ y in cube m, f (e.symm (s, y)) := fun s hs =>
          setIntegral_nonneg (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
            fun y hy => (hfbd _ (hmem_Q s hs y hy)).1
        rw [ENNReal.ofReal_rpow_of_nonneg (hnn t₁ ht₁) h1θ.le,
          ENNReal.ofReal_rpow_of_nonneg (hnn t₂ ht₂) hθ0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn t₁ ht₁) _),
          ENNReal.ofReal_le_ofReal_iff (hnn t htI)] at hPL
        dsimp only [g]
        rw [Real.div_rpow (hnn t₁ ht₁) hden_pos.le, Real.div_rpow (hnn t₂ ht₂) hden_pos.le,
          div_mul_div_comm, ← Real.rpow_add hden_pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
        exact div_le_div_of_nonneg_right hPL hden_pos.le
      -- Fubini relation: for continuous ψ : ℝ → ℝ, ∫_{[-1, 1]} ψ(t) * g(t) dt = (∫ x, ψ(x i) * f x ∂cubeProb) / I!
      have hfub : ∀ (ψ : ℝ → ℝ), Continuous ψ →
          (∫ t in Icc (-1 : ℝ) 1, ψ t * g t) = (∫ x, ψ (x i) * f x ∂(cubeProb (m + 1))) / I := by
        intro ψ hψ
        let S : Set (ℝ × Space m) := Icc (-1 : ℝ) 1 ×ˢ cube m
        have hSm : MeasurableSet S :=
          measurableSet_Icc.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
        have hpre : cube (m + 1) = e ⁻¹' S := by
          ext x; simp only [S, e, mem_preimage, mem_prod, Witnesses.cube_eq_pi, mem_univ_pi,
            MeasurableEquiv.piFinSuccAbove_apply]
          constructor
          · intro hx; exact ⟨hx i, fun j => hx (i.succAbove j)⟩
          · rintro ⟨hi, hrest⟩ k
            by_cases hki : k = i
            · subst hki; exact hi
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; exact hrest j
        have hintS : Integrable (S.indicator fun q : ℝ × Space m => ψ q.1 * f (e.symm q)) (volume.prod volume) := by
          rw [integrable_indicator_iff hSm]
          obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hψ.continuousOn
          have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (by norm_num))
          have hmS : Measurable (fun q : ℝ × Space m => ψ q.1 * f (e.symm q)) :=
            (hψ.measurable.comp measurable_fst).mul (hfm.comp e.symm.measurable)
          have hfinS : (volume.prod volume) S < ⊤ := by
            rw [Measure.prod_prod]
            exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top (Witnesses.cube_symmBody m).compact.measure_lt_top
          haveI : IsFiniteMeasure ((volume.prod volume).restrict S) := ⟨by simpa using hfinS⟩
          refine Integrable.of_bound hmS.aestronglyMeasurable (B * M) ?_
          filter_upwards [ae_restrict_mem hSm] with q hq
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfbd _ (hmem_Q q.1 hq.1 q.2 hq.2)).1]
          have h1 : |ψ q.1| ≤ B := by simpa [Real.norm_eq_abs] using hB q.1 hq.1
          nlinarith [abs_nonneg (ψ q.1), (hfbd _ (hmem_Q q.1 hq.1 q.2 hq.2)).1, (hfbd _ (hmem_Q q.1 hq.1 q.2 hq.2)).2]
        have hFub1 : (∫ q : ℝ × Space m, S.indicator (fun q => ψ q.1 * f (e.symm q)) q ∂(volume.prod volume)) =
            ∫ t in Icc (-1 : ℝ) 1, ψ t * ∫ y in cube m, f (e.symm (t, y)) := by
          rw [integral_prod _ hintS]
          have hinner : ∀ t : ℝ, (∫ y : Space m, S.indicator (fun q => ψ q.1 * f (e.symm q)) (t, y)) =
              (Icc (-1 : ℝ) 1).indicator (fun s => ψ s * ∫ y in cube m, f (e.symm (s, y))) t := by
            intro t
            by_cases ht : t ∈ Icc (-1 : ℝ) 1
            · rw [indicator_of_mem ht]
              have hfun : (fun y : Space m => S.indicator (fun q => ψ q.1 * f (e.symm q)) (t, y)) =
                  (cube m).indicator (fun y => ψ t * f (e.symm (t, y))) := by
                ext y; by_cases hy : y ∈ cube m <;> simp [S, ht, hy]
              rw [hfun, integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet, integral_const_mul]
            · rw [indicator_of_notMem ht]
              have hzero : (fun y : Space m => S.indicator (fun q => ψ q.1 * f (e.symm q)) (t, y)) = 0 := by
                ext y; simp [S, ht]
              simp [hzero]
          simp_rw [hinner]
          rw [integral_indicator measurableSet_Icc]
        have hFub2 : (∫ q : ℝ × Space m, S.indicator (fun q => ψ q.1 * f (e.symm q)) q ∂(volume.prod volume)) =
            ∫ x in cube (m + 1), ψ (x i) * f x := by
          rw [← Measure.volume_eq_prod, ← hmp.integral_comp e.measurableEmbedding
            (S.indicator fun q => ψ q.1 * f (e.symm q))]
          have hrew : (fun x : Space (m + 1) => S.indicator (fun q => ψ q.1 * f (e.symm q)) (e x)) =
              (cube (m + 1)).indicator (fun x => ψ (x i) * f x) := by
            ext x
            have hx : x ∈ cube (m + 1) ↔ e x ∈ S := by rw [hpre]; rfl
            by_cases hmem : x ∈ cube (m + 1)
            · rw [indicator_of_mem hmem, indicator_of_mem (hx.mp hmem), e.symm_apply_apply]; rfl
            · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hx.mpr hmem)]
          rw [hrew, integral_indicator (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet]
        have hrew_g : (fun t => ψ t * g t) = fun t => (ψ t * ∫ y in cube m, f (e.symm (t, y))) / ((2 : ℝ) ^ (m + 1) * I) := by
          ext t; dsimp only [g]; ring
        rw [hrew_g, integral_div, ← hFub1, hFub2]
        unfold cubeProb
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul]
        have h2ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        field_simp [h2ne, hfpos.ne']
      have hgmass : (∫ t in Icc (-1 : ℝ) 1, g t) = 1 := by
        have := hfub (fun _ => (1 : ℝ)) continuous_const
        simp only [one_mul] at this
        rw [this]; exact div_self hfpos.ne'
      have h1 := h1d g hg0 hgm hglc hgmass
      have hz_eq : (∫ t in Icc (-1 : ℝ) 1, t * g t) = (∫ x, x i * f x ∂(cubeProb (m + 1))) / I :=
        hfub id continuous_id
      have hx2_eq : (∫ t in Icc (-1 : ℝ) 1, t ^ 2 * g t) = (∫ x, (x i) ^ 2 * f x ∂(cubeProb (m + 1))) / I :=
        hfub (fun t => t ^ 2) (continuous_pow 2)
      rw [hz_eq, hx2_eq] at h1
      have hscore_eq : (∫ x, coordScore i x * f x ∂(cubeProb (m + 1))) =
          I * (3 * ((∫ x, (x i) ^ 2 * f x ∂(cubeProb (m + 1))) / I) - 1) := by
        have hint_f : Integrable f (cubeProb (m + 1)) := by
          haveI := cubeProb_isProbabilityMeasure (m + 1)
          exact Integrable.of_bound hfm.aestronglyMeasurable M (by
            filter_upwards [ae_cubeProb_mem (m + 1)] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (hfbd x hx).1]; exact (hfbd x hx).2)
        have hint_x2f : Integrable (fun x : Space (m + 1) => (x i) ^ 2 * f x) (cubeProb (m + 1)) := by
          haveI := cubeProb_isProbabilityMeasure (m + 1)
          exact Integrable.of_bound (((continuous_apply i).pow 2).aestronglyMeasurable.mul hfm.aestronglyMeasurable) M (by
            filter_upwards [ae_cubeProb_mem (m + 1)] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hfbd x hx).1]
            have hx1 : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hx) i (mem_univ i))
            have hx2 : (x i) ^ 2 ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
            nlinarith [(hfbd x hx).1, (hfbd x hx).2])
        have hrew : (fun x : Space (m + 1) => coordScore i x * f x) =
            fun x => 3 * ((x i) ^ 2 * f x) - f x := by ext x; simp [coordScore]; ring
        rw [hrew, integral_sub (hint_x2f.const_mul 3) hint_f, integral_const_mul]
        change 3 * (∫ x, x i ^ 2 * f x ∂cubeProb (m + 1)) - I = _
        field_simp [hfpos.ne']
      rw [hscore_eq]
      have hmul := mul_le_mul_of_nonneg_left h1 hfpos.le
      calc I * (3 * ((∫ x, x i ^ 2 * f x ∂cubeProb (m + 1)) / I) - 1)
          ≤ I * (C * ((∫ x, x i * f x ∂cubeProb (m + 1)) / I) ^ 2) := hmul
        _ = C * (∫ x, x i * f x ∂cubeProb (m + 1)) ^ 2 / I := by field_simp [hfpos.ne']
    -- Sum hcoord over i : Fin (m + 1)!
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
    rw [← Finset.sum_div, ← Finset.mul_sum] at hsum
    have htot_eq : (∫ x, totalScore x * f x ∂(cubeProb (m + 1))) =
        ∑ i : Fin (m + 1), ∫ x, coordScore i x * f x ∂(cubeProb (m + 1)) := by
      have hrew : (fun x : Space (m + 1) => totalScore x * f x) =
          fun x => ∑ i : Fin (m + 1), coordScore i x * f x := by
        ext x; simp [totalScore, Finset.sum_mul]
      rw [hrew]
      refine integral_finset_sum_local Finset.univ (fun i x => coordScore i x * f x) fun i _ => ?_
      haveI := cubeProb_isProbabilityMeasure (m + 1)
      refine Integrable.of_bound
        ((by unfold coordScore; fun_prop : Continuous (coordScore i)).aestronglyMeasurable.mul hfm.aestronglyMeasurable)
        (2 * M) ?_
      filter_upwards [ae_cubeProb_mem (m + 1)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfbd x hx).1]
      have hx1 : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hx) i (mem_univ i))
      have hx2 : (x i) ^ 2 ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
      have hcs : |coordScore i x| ≤ 2 := by
        unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i)]
      nlinarith [abs_nonneg (coordScore i x), (hfbd x hx).1, (hfbd x hx).2]
    rw [← htot_eq] at hsum
    have hneg : -(C * (∑ i : Fin (m + 1), (∫ x, x i * f x ∂cubeProb (m + 1)) ^ 2) / I) =
        -C * (∑ i : Fin (m + 1), (∫ x, x i * f x ∂cubeProb (m + 1)) ^ 2) / I := by ring
    linarith
  -- Step 2: General integrable f by truncation fk(x) = min (f x) (k + 1) and dominated convergence!
  let fk : ℕ → Space (m + 1) → ℝ := fun k x => min (f x) ((k : ℝ) + 1)
  have hfk_bd : ∀ k x, x ∈ cube (m + 1) → 0 ≤ fk k x ∧ fk k x ≤ (k : ℝ) + 1 := fun k x hx =>
    ⟨le_min (hf0 x hx) (by positivity), min_le_right _ _⟩
  have hfk_le_f : ∀ k x, x ∈ cube (m + 1) → fk k x ≤ f x := fun k x _ => min_le_left _ _
  have hfk_meas : ∀ k, Measurable (fk k) := fun k => hfm.min measurable_const
  have hfk_lc : ∀ k, ∀ x ∈ cube (m + 1), ∀ y ∈ cube (m + 1), ∀ t : ℝ, 0 < t → t < 1 →
      fk k x ^ (1 - t) * fk k y ^ t ≤ fk k ((1 - t) • x + t • y) := by
    intro k x hx y hy t ht0 ht1
    refine le_min ?_ ?_
    · exact le_trans (mul_le_mul (Real.rpow_le_rpow (hfk_bd k x hx).1 (min_le_left _ _) (by linarith))
        (Real.rpow_le_rpow (hfk_bd k y hy).1 (min_le_left _ _) ht0.le)
        (Real.rpow_nonneg (hfk_bd k y hy).1 _) (Real.rpow_nonneg (hf0 x hx) _)) (hflc x hx y hy t ht0 ht1)
    · calc fk k x ^ (1 - t) * fk k y ^ t
          ≤ ((k : ℝ) + 1) ^ (1 - t) * ((k : ℝ) + 1) ^ t :=
            mul_le_mul (Real.rpow_le_rpow (hfk_bd k x hx).1 (min_le_right _ _) (by linarith))
              (Real.rpow_le_rpow (hfk_bd k y hy).1 (min_le_right _ _) ht0.le)
              (Real.rpow_nonneg (hfk_bd k y hy).1 _) (Real.rpow_nonneg (by positivity) _)
        _ = (k : ℝ) + 1 := by rw [← Real.rpow_add (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; simp
  have hfk_tend_pt : ∀ x, Tendsto (fun k : ℕ => fk k x) atTop (𝓝 (f x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (max (f x) 0))] with k hk
    have hle : f x ≤ (k : ℝ) + 1 := by
      have : max (f x) 0 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk)
      linarith [le_max_left (f x) 0]
    exact (min_eq_left hle).symm
  have hfk_I_tend : Tendsto (fun k : ℕ => ∫ x, fk k x ∂(cubeProb (m + 1))) atTop (𝓝 I) :=
    tendsto_integral_of_dominated_convergence f (fun k => (hfk_meas k).aestronglyMeasurable) hfint
      (fun k => (ae_cubeProb_mem (m + 1)).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfk_bd k x hx).1]; exact hfk_le_f k x hx)
      (Eventually.of_forall hfk_tend_pt)
  have hfk_xi_tend : ∀ i : Fin (m + 1),
      Tendsto (fun k : ℕ => ∫ x, x i * fk k x ∂(cubeProb (m + 1))) atTop
        (𝓝 (∫ x, x i * f x ∂(cubeProb (m + 1)))) := by
    intro i
    refine tendsto_integral_of_dominated_convergence f
      (fun k => (continuous_apply i).aestronglyMeasurable.mul (hfk_meas k).aestronglyMeasurable) hfint
      (fun k => (ae_cubeProb_mem (m + 1)).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfk_bd k x hx).1]
        have hx1 : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hx) i (mem_univ i))
        nlinarith [abs_nonneg (x i), (hfk_bd k x hx).1, hfk_le_f k x hx])
      (Eventually.of_forall fun x => tendsto_const_nhds.mul (hfk_tend_pt x))
  have hfk_tot_tend : Tendsto (fun k : ℕ => ∫ x, totalScore x * fk k x ∂(cubeProb (m + 1))) atTop
      (𝓝 (∫ x, totalScore x * f x ∂(cubeProb (m + 1)))) := by
    have htot_cont : Continuous (totalScore (n := m + 1)) := by unfold totalScore coordScore; fun_prop
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * ((m + 1 : ℕ) : ℝ)) * f x)
      (fun k => htot_cont.aestronglyMeasurable.mul (hfk_meas k).aestronglyMeasurable)
      (hfint.const_mul _)
      (fun k => (ae_cubeProb_mem (m + 1)).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfk_bd k x hx).1]
        have htot_bd : |totalScore x| ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
          unfold totalScore
          calc |∑ i : Fin (m + 1), coordScore i x|
              ≤ ∑ i : Fin (m + 1), |coordScore i x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin (m + 1), (2 : ℝ) := Finset.sum_le_sum fun i _ => by
                have hx1 : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hx) i (mem_univ i))
                have hx2 : (x i) ^ 2 ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
                unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i)]
            _ = 2 * ((m + 1 : ℕ) : ℝ) := by simp [mul_comm]
        nlinarith [abs_nonneg (totalScore x), (hfk_bd k x hx).1, hfk_le_f k x hx])
      (Eventually.of_forall fun x => tendsto_const_nhds.mul (hfk_tend_pt x))
  have hlhs_tend : Tendsto (fun k : ℕ => -C * (∑ i : Fin (m + 1), (∫ x, x i * fk k x ∂(cubeProb (m + 1))) ^ 2) /
      (∫ x, fk k x ∂(cubeProb (m + 1)))) atTop
      (𝓝 (-C * (∑ i : Fin (m + 1), (∫ x, x i * f x ∂(cubeProb (m + 1))) ^ 2) / I)) :=
    ((tendsto_const_nhds.mul (tendsto_finset_sum_local Finset.univ
        (fun i k => (∫ x, x i * fk k x ∂(cubeProb (m + 1))) ^ 2)
        (fun i => (∫ x, x i * f x ∂(cubeProb (m + 1))) ^ 2)
        fun i _ => (hfk_xi_tend i).pow 2)).div
      hfk_I_tend hfpos.ne')
  have hrhs_tend : Tendsto (fun k : ℕ => -(∫ x, totalScore x * fk k x ∂(cubeProb (m + 1)))) atTop
      (𝓝 (-(∫ x, totalScore x * f x ∂(cubeProb (m + 1))))) := hfk_tot_tend.neg
  refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
  filter_upwards [hfk_I_tend.eventually (lt_mem_nhds hfpos)] with k hk_pos
  exact hbounded ((k : ℝ) + 1) (by positivity) (fk k) (hfk_bd k) (hfk_meas k) (hfk_lc k) hk_pos

/-! ### Part 3: Subgaussian first-moment bound on `Q_n` -/

/-- **Lemma 2.1, Part 3 (§2 subgaussian first-moment bound).** -/
theorem cube_bounded_first_moment :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (h : Space n → ℝ),
        Measurable h →
        (∀ x ∈ cube n, 0 ≤ h x ∧ h x ≤ 1) →
        let b : ℝ := ∫ x, h x ∂(cubeProb n)
        0 < b →
        ∑ i : Fin n, (∫ x, x i * h x ∂(cubeProb n)) ^ 2 ≤
          (C * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 := by
  refine ⟨2, by norm_num, fun n hn h hm hbd => ?_⟩
  intro b hb0
  have hb1 : b ≤ 1 := by
    haveI := cubeProb_isProbabilityMeasure n
    have hint : Integrable h (cubeProb n) :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (by
        filter_upwards [ae_cubeProb_mem n] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (hbd x hx).1]; exact (hbd x hx).2)
    calc b = ∫ x, h x ∂(cubeProb n) := rfl
      _ ≤ ∫ _x, (1 : ℝ) ∂(cubeProb n) :=
        integral_mono_ae hint (integrable_const 1)
          ((ae_cubeProb_mem n).mono fun x hx => (hbd x hx).2)
      _ = 1 := by simp
  let w : Fin n → ℝ := fun i => ∫ x, x i * h x ∂(cubeProb n)
  set r : ℝ := Real.sqrt (∑ i : Fin n, (w i) ^ 2) with hr_def
  have hsum_nn : 0 ≤ ∑ i : Fin n, (w i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr_sq : r ^ 2 = ∑ i : Fin n, (w i) ^ 2 := by rw [hr_def, Real.sq_sqrt hsum_nn]
  by_cases hr0 : r = 0
  · have hsum0 : ∑ i : Fin n, (w i) ^ 2 = 0 := by rw [← hr_sq, hr0, zero_pow (by omega : 2 ≠ 0)]
    rw [hsum0]; exact sq_nonneg _
  have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
  let v : Fin n → ℝ := fun i => w i / r
  have hv_norm : ∑ i : Fin n, (v i) ^ 2 = 1 := by
    simp only [v, div_pow, ← Finset.sum_div, hr_sq]
    exact div_self (by rw [← hr_sq]; exact pow_ne_zero 2 hr_pos.ne')
  -- Key step 1: MGF bound E_{cubeProb n}[exp(lam * ∑ v_i x_i)] ≤ exp(lam^2 / 2) for all lam : ℝ!
  have hmgf : ∀ lam : ℝ, (∫ x, Real.exp (lam * ∑ i : Fin n, v i * x i) ∂(cubeProb n)) ≤
      Real.exp (lam ^ 2 / 2) := by
    intro lam
    unfold cubeProb
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul,
      ← integral_indicator (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
    have hprod_fun : (cube n).indicator (fun x : Space n => Real.exp (lam * ∑ i : Fin n, v i * x i)) =
        fun x => ∏ i : Fin n, (Icc (-1 : ℝ) 1).indicator (fun t => Real.exp (lam * v i * t)) (x i) := by
      ext x
      by_cases hx : x ∈ cube n
      · rw [indicator_of_mem hx, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hxi : x i ∈ Icc (-1 : ℝ) 1 := (Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i)
        rw [indicator_of_mem hxi]; congr 1; ring
      · rw [indicator_of_notMem hx]
        have hex : ∃ i : Fin n, x i ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; push_neg at hall
          exact hx (Witnesses.cube_eq_pi n ▸ fun i _ => hall i)
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    rw [hprod_fun, show (volume : Measure (Space n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))]
    -- Each 1D factor satisfies ∫_{[-1, 1]} exp(s * t) dt ≤ 2 * exp(s^2 / 2)!
    have h1d_mgf : ∀ s : ℝ, (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (s * u)) t) ≤
        2 * Real.exp (s ^ 2 / 2) := by
      intro s
      rw [integral_indicator measurableSet_Icc]
      have hneg : (∫ t in Icc (-1 : ℝ) 1, Real.exp (s * (-t))) = ∫ t in Icc (-1 : ℝ) 1, Real.exp (s * t) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        simpa [mul_neg] using intervalIntegral.integral_comp_neg (fun t => Real.exp (s * t)) (a := (-1 : ℝ)) (b := 1)
      have hcosh_eq : (∫ t in Icc (-1 : ℝ) 1, Real.exp (s * t)) =
          ∫ t in Icc (-1 : ℝ) 1, Real.cosh (s * t) := by
        have hadd : (∫ t in Icc (-1 : ℝ) 1, (Real.exp (s * t) + Real.exp (s * (-t)))) =
            2 * ∫ t in Icc (-1 : ℝ) 1, Real.exp (s * t) := by
          rw [integral_add
            ((by fun_prop : Continuous fun t : ℝ => Real.exp (s * t)).continuousOn.integrableOn_compact isCompact_Icc)
            ((by fun_prop : Continuous fun t : ℝ => Real.exp (s * (-t))).continuousOn.integrableOn_compact isCompact_Icc),
            hneg]; ring
        have hfun : (fun t : ℝ => Real.cosh (s * t)) =
            fun t => (1 / 2 : ℝ) * (Real.exp (s * t) + Real.exp (s * (-t))) := by
          ext t; rw [Real.cosh_eq, mul_neg]; ring
        rw [hfun, integral_const_mul, hadd]; ring
      rw [hcosh_eq]
      calc ∫ t in Icc (-1 : ℝ) 1, Real.cosh (s * t)
          ≤ ∫ _t in Icc (-1 : ℝ) 1, Real.exp (s ^ 2 / 2) := by
            refine setIntegral_mono_on
              ((by fun_prop : Continuous fun t : ℝ => Real.cosh (s * t)).continuousOn.integrableOn_compact isCompact_Icc)
              (integrableOn_const (hs := by simp)) measurableSet_Icc fun t ht => ?_
            calc Real.cosh (s * t) ≤ Real.exp ((s * t) ^ 2 / 2) := cosh_le_exp_half_sq (s * t)
              _ ≤ Real.exp (s ^ 2 / 2) := Real.exp_le_exp.mpr (by
                have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
                have : (s * t) ^ 2 = s ^ 2 * t ^ 2 := by ring
                rw [this]; nlinarith [sq_nonneg s])
        _ = 2 * Real.exp (s ^ 2 / 2) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num
    have hprod_le : (∏ i : Fin n, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (lam * v i * u)) t) ≤
        ∏ i : Fin n, (2 * Real.exp ((lam * v i) ^ 2 / 2)) := by
      have hind : ∀ s : Finset (Fin n),
          (∏ i ∈ s, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (lam * v i * u)) t) ≤
            ∏ i ∈ s, (2 * Real.exp ((lam * v i) ^ 2 / 2)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul (h1d_mgf (lam * v a)) ih ?_ (by positivity)
          exact Finset.prod_nonneg fun i _ => by
            rw [integral_indicator measurableSet_Icc]
            exact setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
      exact hind Finset.univ
    have hrhs_eq : (∏ i : Fin n, (2 * Real.exp ((lam * v i) ^ 2 / 2))) =
        (2 : ℝ) ^ n * Real.exp (lam ^ 2 / 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
      congr 2
      calc ∑ i : Fin n, (lam * v i) ^ 2 / 2
          = (lam ^ 2 / 2) * ∑ i : Fin n, (v i) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = lam ^ 2 / 2 := by rw [hv_norm, mul_one]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc ((2 : ℝ) ^ n)⁻¹ * (∏ i : Fin n, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (lam * v i * u)) t)
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * Real.exp (lam ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans_eq hrhs_eq) (inv_nonneg.mpr h2pos.le)
      _ = Real.exp (lam ^ 2 / 2) := by rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
  -- Key step 2: Young-type pointwise inequality h * (u + log b) ≤ b * exp(u) for h ∈ [0, 1], b > 0!
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / b) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hb0.ne', Real.log_exp]
    linarith [Real.log_nonpos hb0.le hb1]
  set lam : ℝ := Real.sqrt (2 * Real.log (Real.exp 1 / b)) with hlam_def
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
  have hlam_sq : lam ^ 2 = 2 * Real.log (Real.exp 1 / b) := Real.sq_sqrt (by linarith)
  let Z : Space n → ℝ := fun x => ∑ i : Fin n, v i * x i
  have hr_eq : r = ∫ x, Z x * h x ∂(cubeProb n) := by
    have h1 : (∫ x, Z x * h x ∂(cubeProb n)) = ∑ i : Fin n, v i * w i := by
      have hfun : (fun x : Space n => Z x * h x) = fun x => ∑ i : Fin n, v i * (x i * h x) := by
        ext x; simp only [Z, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfun, integral_finset_sum_local Finset.univ (fun i x => v i * (x i * h x))]
      · refine Finset.sum_congr rfl fun i _ => integral_const_mul (v i) _
      · intro i _
        haveI := cubeProb_isProbabilityMeasure n
        have hm' : AEStronglyMeasurable (fun x : Space n => v i * (x i * h x)) (cubeProb n) :=
          ((by fun_prop : Continuous fun x : Space n => v i * x i).aestronglyMeasurable.mul
            hm.aestronglyMeasurable).congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
        refine Integrable.of_bound hm' |v i| ?_
        filter_upwards [ae_cubeProb_mem n] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hbd x hx).1]
        have hx1 : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
        have hxh : |x i| * h x ≤ 1 := by nlinarith [abs_nonneg (x i), (hbd x hx).1, (hbd x hx).2]
        nlinarith [abs_nonneg (v i)]
    rw [h1]
    simp only [v, div_mul_eq_mul_div, ← sq, ← Finset.sum_div, ← hr_sq]
    field_simp [hr_pos.ne']
  have hpt_young : ∀ x ∈ cube n,
      h x * (lam * Z x - lam ^ 2 / 2 + Real.log b) ≤ b * Real.exp (lam * Z x - lam ^ 2 / 2) := by
    intro x hx
    set u := lam * Z x - lam ^ 2 / 2
    have heq : b * Real.exp u = Real.exp (u + Real.log b) := by
      rw [Real.exp_add, Real.exp_log hb0, mul_comm]
    rw [heq]
    rcases le_total (u + Real.log b) 0 with hneg | hpos
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hbd x hx).1 hneg) (Real.exp_pos _).le
    · calc h x * (u + Real.log b) ≤ 1 * (u + Real.log b) :=
            mul_le_mul_of_nonneg_right (hbd x hx).2 hpos
        _ ≤ Real.exp (u + Real.log b) := by linarith [Real.add_one_le_exp (u + Real.log b)]
  -- Integrate hpt_young under cubeProb n!
  haveI := cubeProb_isProbabilityMeasure n
  have hint_h : Integrable h (cubeProb n) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (by
      filter_upwards [ae_cubeProb_mem n] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hbd x hx).1]; exact (hbd x hx).2)
  have hint_Zh : Integrable (fun x => Z x * h x) (cubeProb n) := by
    have hZ_cont : Continuous Z := by unfold Z; fun_prop
    refine Integrable.of_bound (hZ_cont.aestronglyMeasurable.mul hm.aestronglyMeasurable) (∑ i : Fin n, |v i|) ?_
    filter_upwards [ae_cubeProb_mem n] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbd x hx).1]
    have hZ_bd : |Z x| ≤ ∑ i : Fin n, |v i| := by
      calc |∑ i : Fin n, v i * x i| ≤ ∑ i : Fin n, |v i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, |v i| := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; have := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i)); nlinarith [abs_nonneg (v i)]
    nlinarith [(hbd x hx).1, (hbd x hx).2, abs_nonneg (Z x)]
  have hint_lhs : Integrable (fun x => h x * (lam * Z x - lam ^ 2 / 2 + Real.log b)) (cubeProb n) := by
    have hrew : (fun x => h x * (lam * Z x - lam ^ 2 / 2 + Real.log b)) =
        fun x => lam * (Z x * h x) + (-lam ^ 2 / 2 + Real.log b) * h x := by ext x; ring
    rw [hrew]
    exact (hint_Zh.const_mul lam).add (hint_h.const_mul _)
  have hint_rhs : Integrable (fun x => b * Real.exp (lam * Z x - lam ^ 2 / 2)) (cubeProb n) := by
    have hcont : Continuous (fun x => b * Real.exp (lam * Z x - lam ^ 2 / 2)) := by unfold Z; fun_prop
    unfold cubeProb
    exact (hcont.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure
      (by simp)
  have hint_ineq := integral_mono_ae hint_lhs hint_rhs ((ae_cubeProb_mem n).mono hpt_young)
  have hlhs_val : (∫ x, h x * (lam * Z x - lam ^ 2 / 2 + Real.log b) ∂(cubeProb n)) =
      lam * r + (-lam ^ 2 / 2 + Real.log b) * b := by
    have hrew : (fun x => h x * (lam * Z x - lam ^ 2 / 2 + Real.log b)) =
        fun x => lam * (Z x * h x) + (-lam ^ 2 / 2 + Real.log b) * h x := by ext x; ring
    rw [hrew, integral_add (hint_Zh.const_mul lam) (hint_h.const_mul _),
      integral_const_mul, integral_const_mul, ← hr_eq]
  have hrhs_le : (∫ x, b * Real.exp (lam * Z x - lam ^ 2 / 2) ∂(cubeProb n)) ≤ b := by
    have hrew : (fun x => b * Real.exp (lam * Z x - lam ^ 2 / 2)) =
        fun x => (b * Real.exp (-(lam ^ 2 / 2))) * Real.exp (lam * Z x) := by
      ext x; rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [hrew, integral_const_mul]
    calc (b * Real.exp (-(lam ^ 2 / 2))) * (∫ x, Real.exp (lam * Z x) ∂(cubeProb n))
        ≤ (b * Real.exp (-(lam ^ 2 / 2))) * Real.exp (lam ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hmgf lam) (mul_nonneg hb0.le (Real.exp_pos _).le)
      _ = b := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hlhs_val] at hint_ineq
  have hlog_eq : 1 - Real.log b = Real.log (Real.exp 1 / b) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hb0.ne', Real.log_exp]
  have hlam_r : lam * r ≤ b * lam ^ 2 := by
    have : lam * r ≤ b * (1 - Real.log b + lam ^ 2 / 2) := by nlinarith
    rw [hlog_eq] at this
    nlinarith [hlam_sq]
  have hr_le : r ≤ b * lam := by
    have : lam * r ≤ lam * (b * lam) := by nlinarith
    exact le_of_mul_le_mul_left this hlam_pos
  have hr_le2 : r ≤ 2 * b * Real.sqrt (Real.log (Real.exp 1 / b)) := by
    rw [hlam_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr_le
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul : b * (Real.sqrt 2 * Real.sqrt (Real.log (Real.exp 1 / b))) ≤
        b * (2 * Real.sqrt (Real.log (Real.exp 1 / b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)) hb0.le
    linarith
  have hsq : r ^ 2 ≤ (2 * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 := by
    nlinarith [hr_pos, hr_le2]
  rwa [hr_sq] at hsq

end CubeTV.Proofs.ScalarMarginals
