-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.CentroidMoveAux5

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeTV.Proofs.FaceStrips
open scoped ENNReal Topology
namespace CubeTV.Proofs.CentroidMove

/-! #### 2-Coordinate Fubini, Determinant Bound, and Regression Bound on `E[h_i k_k]` -/

private def kInd (t : ℝ) : ℝ := if |t| ≤ 1 / 2 then 1 else 0

private lemma measurable_kInd : Measurable kInd :=
  measurable_const.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

private lemma integral_law_unif_pair {d : ℕ} {K : Set (Space (d + 2))} (hKcl : IsClosed K)
    (hsub : K ⊆ cube (d + 2)) (hp_pos : 0 < volFrac K) (i : Fin (d + 2)) (j : Fin (d + 1))
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hM₁ : ∃ M₁ : ℝ, ∀ t, |g₁ t| ≤ M₁) (hM₂ : ∃ M₂ : ℝ, ∀ t, |g₂ t| ≤ M₂) :
    (∫ y, g₁ (y i) * g₂ (y (i.succAbove j)) ∂(law (unif K))) =
      (4 * volFrac K)⁻¹ * ∫ x in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1, g₁ x * g₂ z * pairRetained K i j x z := by
  have hKm : MeasurableSet K := hKcl.measurableSet
  have := unifInterval_isProbabilityMeasure
  obtain ⟨M₁, hM₁⟩ := hM₁; obtain ⟨M₂, hM₂⟩ := hM₂
  have hM₁_nn : 0 ≤ max M₁ 0 := le_max_right _ _
  have hM₂_nn : 0 ≤ max M₂ 0 := le_max_right _ _
  rw [integral_law_unif_eq_cubeProb hKm hsub hp_pos (fun z => g₁ (z i) * g₂ (z (i.succAbove j)))]
  have hI_all : Integrable (K.indicator (fun z : Space (d + 2) => g₁ (z i) * g₂ (z (i.succAbove j)))) (cubeProb (d + 2)) := by
    have := cubeProb_isProbabilityMeasure (d + 2)
    exact Integrable.of_bound
      (((hg₁.comp (measurable_pi_apply i)).mul (hg₂.comp (measurable_pi_apply (i.succAbove j)))).indicator hKm).aestronglyMeasurable
      (max M₁ 0 * max M₂ 0) (Eventually.of_forall fun z => by
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hM₁ _).trans (le_max_left _ _)) ((hM₂ _).trans (le_max_left _ _)) (abs_nonneg _) hM₁_nn
        · simp [hz]; positivity)
  rw [cubeProb_fubini_slice i _ hI_all]
  have hstep1 : ∀ x : ℝ,
      (∫ w, K.indicator (fun z : Space (d + 2) => g₁ (z i) * g₂ (z (i.succAbove j)))
        (Fin.insertNth (α := fun _ => ℝ) i x w) ∂(cubeProb (d + 1))) =
      ∫ z, g₁ x * g₂ z * pairRetained K i j x z ∂Inputs.unifInterval := by
    intro x
    have hfun : (fun w : Space (d + 1) => K.indicator (fun z : Space (d + 2) => g₁ (z i) * g₂ (z (i.succAbove j)))
        (Fin.insertNth (α := fun _ => ℝ) i x w)) =
        (sliceInCube K i x).indicator (fun w => g₁ x * g₂ (w j)) := by
      ext w; by_cases hw : w ∈ sliceInCube K i x
      · have hw' : Fin.insertNth (α := fun _ => ℝ) i x w ∈ K := hw
        rw [indicator_of_mem hw', indicator_of_mem hw, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      · have hw' : Fin.insertNth (α := fun _ => ℝ) i x w ∉ K := hw
        rw [indicator_of_notMem hw', indicator_of_notMem hw]
    rw [hfun]
    have hSm : MeasurableSet (sliceInCube K i x) := (sliceInCube_isClosed hKcl i x).measurableSet
    have hI2 : Integrable ((sliceInCube K i x).indicator (fun w : Space (d + 1) => g₁ x * g₂ (w j))) (cubeProb (d + 1)) := by
      have := cubeProb_isProbabilityMeasure (d + 1)
      exact Integrable.of_bound ((measurable_const.mul (hg₂.comp (measurable_pi_apply j))).indicator hSm).aestronglyMeasurable
        (max M₁ 0 * max M₂ 0) (Eventually.of_forall fun w => by
          by_cases hw : w ∈ sliceInCube K i x
          · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((hM₁ _).trans (le_max_left _ _)) ((hM₂ _).trans (le_max_left _ _)) (abs_nonneg _) hM₁_nn
          · simp [hw]; positivity)
    rw [cubeProb_fubini_slice j _ hI2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hfun2 : (fun u : Space d => (sliceInCube K i x).indicator (fun w : Space (d + 1) => g₁ x * g₂ (w j))
        (Fin.insertNth (α := fun _ => ℝ) j z u)) =
        (slice2 K i j x z).indicator (fun _ => g₁ x * g₂ z) := by
      ext u; by_cases hu : u ∈ slice2 K i j x z
      · have hu' : Fin.insertNth (α := fun _ => ℝ) j z u ∈ sliceInCube K i x := hu
        rw [indicator_of_mem hu', indicator_of_mem hu, Fin.insertNth_apply_same]
      · have hu' : Fin.insertNth (α := fun _ => ℝ) j z u ∉ sliceInCube K i x := hu
        rw [indicator_of_notMem hu', indicator_of_notMem hu]
    change (∫ u, (sliceInCube K i x).indicator (fun w : Space (d + 1) => g₁ x * g₂ (w j)) (Fin.insertNth (α := fun _ => ℝ) j z u) ∂cubeProb d) = _
    rw [hfun2]
    have hsm2 : MeasurableSet (slice2 K i j x z) := (sliceInCube_isClosed (sliceInCube_isClosed hKcl i x) j z).measurableSet
    rw [integral_indicator hsm2, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1; unfold Measure.real cubeProb pairRetained volFrac vol; dsimp only [slice2]
    rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody d).compact.isClosed.measurableSet,
      inter_eq_left.mpr (sliceInCube_subset_cube (sliceInCube_subset_cube hsub i x) j z), smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl
  simp_rw [hstep1, integral_unifInterval_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_div]; field_simp [hp_pos.ne']; ring

set_option maxHeartbeats 1800000 in
private lemma covHH_pair_and_ehk_bounds (hG : Inputs.Goel278G) {d : ℕ}
    {K : Set (Space (d + 2))} (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hsub : K ⊆ cube (d + 2))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t))
    (i : Fin (d + 2)) (j : Fin (d + 1)) :
    let k := i.succAbove j
    let Δ : Fin (d + 2) → ℝ := fun a => ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K a t))) ∂Inputs.unifInterval
    let Ehk : Fin (d + 2) → Fin (d + 2) → ℝ := fun a b => ∫ y, testH (y a) * kInd (y b) ∂(law (unif K))
    let R_h : Fin (d + 2) → ℝ → Space (d + 1) := fun a t b =>
      sliceTestVec testH (sliceInCube K a t) b - meanH K (a.succAbove b) -
        (t - meanY K a) * (covHY K (a.succAbove b) a / varY K a)
    |covHH K i k| ≤ 8 * |Ehk i k| * |Ehk k i| + |meanH K i| * |meanH K k| +
        800 * (10 ^ 9 : ℝ) * Real.sqrt ((Δ i + τ * (covY K i k) ^ 2) * (Δ k + τ * (covY K i k) ^ 2)) ∧
    |Ehk k i| ≤ 40 * Real.sqrt τ ∧
    |Ehk k i| ≤ |meanH K k| + 16 * τ * |covHY K k i| + Real.sqrt (∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))) := by
  dsimp only
  have hKm : MeasurableSet K := hKcl.measurableSet
  have := unifInterval_isProbabilityMeasure
  have hmarg := marginal_law_unif_estimates hKcl hsub hτ0 hτ1 hge
  set p := volFrac K
  have hp_ge : 1 - τ ≤ p := hmarg.1
  have hp_le1 : p ≤ 1 := hmarg.2.1
  have hp_pos : 0 < p := by linarith
  have := law_unif_isProbabilityMeasure hKm hsub hp_pos
  let k := i.succAbove j
  let f : ℝ → ℝ → ℝ := pairRetained K i j
  let Δ : Fin (d + 2) → ℝ := fun a => ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K a t))) ∂Inputs.unifInterval
  let Ehk : Fin (d + 2) → Fin (d + 2) → ℝ := fun a b => ∫ y, testH (y a) * kInd (y b) ∂(law (unif K))
  let R_h : Fin (d + 2) → ℝ → Space (d + 1) := fun a t b =>
    sliceTestVec testH (sliceInCube K a t) b - meanH K (a.succAbove b) -
      (t - meanY K a) * (covHY K (a.succAbove b) a / varY K a)
  have hk_bd : ∀ t, |kInd t| ≤ 1 := fun t => by unfold kInd; split_ifs <;> norm_num
  have hΔ_nn : ∀ a : Fin (d + 2), 0 ≤ Δ a := fun a =>
    (convexOn_hinge_bounds (M := 2 * τ) (by linarith)
      (negLogSlice_convexOn hKm hKcv hsub a (by linarith) (hge a))
      (fun t ht => ⟨neg_nonneg.mpr (Real.log_nonpos (lt_of_lt_of_le (by linarith) (hge a t ht)).le (volFrac_le_one (sliceInCube_subset_cube hsub a t))),
        (neg_log_one_sub_le hτ0.le (by linarith)).trans' (neg_le_neg (Real.log_le_log (by linarith) (hge a t ht)))⟩)).2.2.1
  -- Restrict `∫_{-1}^1` to `∫_{-1/2}^{1/2}` for functions supported on `[-1/2, 1/2]`:
  have hrestrict : ∀ (G : ℝ → ℝ), (∀ t, 1 / 2 < |t| → G t = 0) →
      (∫ t in (-1 : ℝ)..1, G t) = ∫ t in (-(1 / 2 : ℝ))..(1 / 2), G t := fun G hG0 => by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    congr 1; ext t; by_cases h1 : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
    · have h2 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [indicator_of_mem h2, indicator_of_mem h1]
    · have hgt : 1 / 2 < |t| := by
        by_contra hle; push Not at hle; exact h1 (abs_le.mp hle)
      by_cases h2 : t ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem h2, indicator_of_notMem h1, hG0 t hgt]
      · rw [indicator_of_notMem h2, indicator_of_notMem h1]
  have hhh_eq : (∫ y, testH (y i) * testH (y k) ∂(law (unif K))) =
      (4 * p)⁻¹ * ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ∫ z in (-(1 / 2 : ℝ))..(1 / 2), testH x * testH z * f x z := by
    rw [integral_law_unif_pair hKcl hsub hp_pos i j testH_continuous.measurable testH_continuous.measurable ⟨20, testH_abs_le⟩ ⟨20, testH_abs_le⟩]
    congr 1
    rw [hrestrict _ fun x hx => by
      have h0 : testH x = 0 := testH_zero_of_ge hx.le
      simp [h0]]
    refine intervalIntegral.integral_congr fun x _ => hrestrict _ fun z hz => by
      have h0 : testH z = 0 := testH_zero_of_ge hz.le
      simp [h0]
  have hkk_eq : (∫ y, kInd (y i) * kInd (y k) ∂(law (unif K))) =
      (4 * p)⁻¹ * ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ∫ z in (-(1 / 2 : ℝ))..(1 / 2), f x z := by
    rw [integral_law_unif_pair hKcl hsub hp_pos i j measurable_kInd measurable_kInd ⟨1, hk_bd⟩ ⟨1, hk_bd⟩]
    congr 1
    rw [hrestrict _ fun x hx => by
      have h0 : kInd x = 0 := by unfold kInd; exact if_neg (not_le.mpr hx)
      simp [h0]]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have hkx : kInd x = 1 := by unfold kInd; exact if_pos (abs_le.mpr hx)
    rw [hrestrict _ fun z hz => by
      have h0 : kInd z = 0 := by unfold kInd; exact if_neg (not_le.mpr hz)
      simp [h0]]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by norm_num)] at hz
    have hkz : kInd z = 1 := by unfold kInd; exact if_pos (abs_le.mpr hz)
    simp [hkx, hkz]; rfl
  have hhk_eq : Ehk i k = (4 * p)⁻¹ * ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ∫ z in (-(1 / 2 : ℝ))..(1 / 2), testH x * f x z := by
    dsimp only [Ehk]
    rw [integral_law_unif_pair hKcl hsub hp_pos i j testH_continuous.measurable measurable_kInd ⟨20, testH_abs_le⟩ ⟨1, hk_bd⟩]
    congr 1
    rw [hrestrict _ fun x hx => by simp [testH_zero_of_ge hx.le]]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hrestrict _ fun z hz => by
      have h0 : kInd z = 0 := if_neg (not_le.mpr hz)
      simp [h0]]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by norm_num)] at hz
    have hkz : kInd z = 1 := by unfold kInd; exact if_pos (abs_le.mpr hz)
    simp [hkz, f]
  have hkh_eq : Ehk k i = (4 * p)⁻¹ * ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ∫ z in (-(1 / 2 : ℝ))..(1 / 2), testH z * f x z := by
    dsimp only [Ehk]
    have hcomm : (∫ y, testH (y k) * kInd (y i) ∂(law (unif K))) = ∫ y, kInd (y i) * testH (y k) ∂(law (unif K)) :=
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    rw [hcomm, integral_law_unif_pair hKcl hsub hp_pos i j measurable_kInd testH_continuous.measurable ⟨1, hk_bd⟩ ⟨20, testH_abs_le⟩]
    congr 1
    rw [hrestrict _ fun x hx => by
      have h0 : kInd x = 0 := if_neg (not_le.mpr hx)
      simp [h0]]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have hkx : kInd x = 1 := by unfold kInd; exact if_pos (abs_le.mpr hx)
    rw [hrestrict _ fun z hz => by simp [testH_zero_of_ge hz.le]]
    refine intervalIntegral.integral_congr fun z _ => by simp [hkx, f]
  -- Lower bound `E[k_i k_k] ≥ 1 / 8`:
  have hf_meas : Measurable (fun q : ℝ × ℝ => f q.1 q.2) := measurable_pairRetained hKm hsub i j
  have hkk_ge : (1 / 8 : ℝ) ≤ ∫ y, kInd (y i) * kInd (y k) ∂(law (unif K)) := by
    rw [hkk_eq]
    have hinner : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), (1 / 2 : ℝ) ≤ ∫ z in (-(1 / 2 : ℝ))..(1 / 2), f x z := fun x hx => by
      have hI : IntervalIntegrable (f x) volume (-(1 / 2 : ℝ)) (1 / 2) := by
        have hfin : IsFiniteMeasure (volume.restrict (uIcc (-(1 / 2 : ℝ)) (1 / 2))) := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
        exact IntegrableOn.intervalIntegrable (Integrable.of_bound (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (pairRetained_bounds hsub i j x z).1]; exact (pairRetained_bounds hsub i j x z).2))
      calc (1 / 2 : ℝ) = ∫ _z in (-(1 / 2 : ℝ))..(1 / 2), (1 / 2 : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
        _ ≤ ∫ z in (-(1 / 2 : ℝ))..(1 / 2), f x z := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hI fun z hz => by
            linarith [pairRetained_interior_ge hKm hKcv hsub hτ0 hτ1 hge i j (x := x) (y := z) ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    have houter_I : IntervalIntegrable (fun x => ∫ z in (-(1 / 2 : ℝ))..(1 / 2), f x z) volume (-(1 / 2 : ℝ)) (1 / 2) := by
      have hrew : (fun x => ∫ z in (-(1 / 2 : ℝ))..(1 / 2), f x z) = fun x => ∫ z in Icc (-(1 / 2 : ℝ)) (1 / 2), f x z := by
        ext x; rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      rw [hrew]
      have hfin : IsFiniteMeasure (volume.restrict (uIcc (-(1 / 2 : ℝ)) (1 / 2))) := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
      refine IntegrableOn.intervalIntegrable (Integrable.of_bound (hf_meas.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun x => ?_))
      rw [Real.norm_eq_abs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
      have hI : IntervalIntegrable (f x) volume (-(1 / 2 : ℝ)) (1 / 2) :=
        IntegrableOn.intervalIntegrable (Integrable.of_bound (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (pairRetained_bounds hsub i j x z).1]; exact (pairRetained_bounds hsub i j x z).2))
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun z _ => (pairRetained_bounds hsub i j x z).1)]
      calc (∫ z in (-(1 / 2 : ℝ))..(1 / 2), f x z) ≤ ∫ _z in (-(1 / 2 : ℝ))..(1 / 2), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) hI intervalIntegrable_const fun z _ => (pairRetained_bounds hsub i j x z).2
        _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    have hge12 : (1 / 2 : ℝ) ≤ ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ∫ z in (-(1 / 2 : ℝ))..(1 / 2), f x z := by
      calc (1 / 2 : ℝ) = ∫ _x in (-(1 / 2 : ℝ))..(1 / 2), (1 / 2 : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
        _ ≤ ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ∫ z in (-(1 / 2 : ℝ))..(1 / 2), f x z :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const houter_I hinner
    have h4p : (1 / 4 : ℝ) ≤ (4 * p)⁻¹ := by rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
    nlinarith
  -- 4-fold integral determinant bound:
  set M_mix := (10 ^ 9 : ℝ) * Real.sqrt ((Δ i + τ * (covY K i k) ^ 2) * (Δ k + τ * (covY K i k) ^ 2))
  have hM_nn : 0 ≤ M_mix := by dsimp only [M_mix]; positivity
  have hdet : |(∫ y, testH (y i) * testH (y k) ∂(law (unif K))) * (∫ y, kInd (y i) * kInd (y k) ∂(law (unif K))) -
      Ehk i k * Ehk k i| ≤ 100 * M_mix := by
    rw [hhh_eq, hkk_eq, hhk_eq, hkh_eq]
    set I_hh := ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ∫ y in (-(1 / 2 : ℝ))..(1 / 2), testH x * testH y * f x y
    set I_kk := ∫ x' in (-(1 / 2 : ℝ))..(1 / 2), ∫ y' in (-(1 / 2 : ℝ))..(1 / 2), f x' y'
    set I_hk := ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ∫ y' in (-(1 / 2 : ℝ))..(1 / 2), testH x * f x y'
    set I_kh := ∫ x' in (-(1 / 2 : ℝ))..(1 / 2), ∫ y in (-(1 / 2 : ℝ))..(1 / 2), testH y * f x' y
    have hfac : (4 * p)⁻¹ * I_hh * ((4 * p)⁻¹ * I_kk) - (4 * p)⁻¹ * I_hk * ((4 * p)⁻¹ * I_kh) =
        (4 * p)⁻¹ ^ 2 * (I_hh * I_kk - I_hk * I_kh) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h4p2 : (4 * p)⁻¹ ^ 2 ≤ 1 / 4 := by
      have h1 : (4 * p)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * p)]
    -- Write `I_hh * I_kk - I_hk * I_kh` as 4D integral on `S4 = [-1/2, 1/2]^4`:
    let S : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)
    let μ : Measure ℝ := volume.restrict S
    have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, S, Real.volume_Icc]; norm_num⟩
    have hInt2 : ∀ (G : ℝ → ℝ → ℝ), Measurable (fun q : ℝ × ℝ => G q.1 q.2) → (∃ C, ∀ a b, |G a b| ≤ C) →
        (∫ a in (-(1 / 2 : ℝ))..(1 / 2), ∫ b in (-(1 / 2 : ℝ))..(1 / 2), G a b) =
        ∫ q : ℝ × ℝ, G q.1 q.2 ∂(μ.prod μ) := fun G hGm ⟨C, hC⟩ => by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2), ← integral_Icc_eq_integral_Ioc]
      exact (MeasureTheory.integral_prod (fun q : ℝ × ℝ => G q.1 q.2)
        (Integrable.of_bound hGm.aestronglyMeasurable (max C 0) (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs]; exact (hC q.1 q.2).trans (le_max_left _ _)))).symm
    have hI_hh' : I_hh = ∫ q : ℝ × ℝ, testH q.1 * testH q.2 * f q.1 q.2 ∂(μ.prod μ) :=
      hInt2 _ (((testH_continuous.measurable.comp measurable_fst).mul (testH_continuous.measurable.comp measurable_snd)).mul hf_meas)
        ⟨400, fun a b => by
          rw [abs_mul, abs_mul, abs_of_nonneg (pairRetained_bounds hsub i j a b).1]
          have h12 : |testH a| * |testH b| ≤ 400 := (mul_le_mul (testH_abs_le a) (testH_abs_le b) (abs_nonneg _) (by norm_num)).trans (by norm_num)
          have h3 := (pairRetained_bounds hsub i j a b).2
          nlinarith [mul_nonneg (abs_nonneg (testH a)) (abs_nonneg (testH b)), (pairRetained_bounds hsub i j a b).1]⟩
    have hI_kk' : I_kk = ∫ q : ℝ × ℝ, f q.1 q.2 ∂(μ.prod μ) :=
      hInt2 _ hf_meas ⟨1, fun a b => by rw [abs_of_nonneg (pairRetained_bounds hsub i j a b).1]; exact (pairRetained_bounds hsub i j a b).2⟩
    have hI_hk' : I_hk = ∫ q : ℝ × ℝ, testH q.1 * f q.1 q.2 ∂(μ.prod μ) :=
      hInt2 _ ((testH_continuous.measurable.comp measurable_fst).mul hf_meas)
        ⟨20, fun a b => by
          rw [abs_mul, abs_of_nonneg (pairRetained_bounds hsub i j a b).1]
          nlinarith [testH_abs_le a, (pairRetained_bounds hsub i j a b).1, (pairRetained_bounds hsub i j a b).2, abs_nonneg (testH a)]⟩
    have hI_kh' : I_kh = ∫ q : ℝ × ℝ, testH q.2 * f q.1 q.2 ∂(μ.prod μ) :=
      hInt2 _ ((testH_continuous.measurable.comp measurable_snd).mul hf_meas)
        ⟨20, fun a b => by
          rw [abs_mul, abs_of_nonneg (pairRetained_bounds hsub i j a b).1]
          nlinarith [testH_abs_le b, (pairRetained_bounds hsub i j a b).1, (pairRetained_bounds hsub i j a b).2, abs_nonneg (testH b)]⟩
    let ν : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (μ.prod μ).prod (μ.prod μ)
    have hν_prob : IsProbabilityMeasure ν := inferInstance
    have hprod1 : I_hh * I_kk = ∫ r : (ℝ × ℝ) × (ℝ × ℝ), (testH r.1.1 * testH r.1.2) * (f r.1.1 r.1.2 * f r.2.1 r.2.2) ∂ν := by
      rw [hI_hh', hI_kk', ← MeasureTheory.integral_prod_mul]
      refine integral_congr_ae (Eventually.of_forall fun r => by ring)
    have hI2 : Integrable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => (testH r.1.1 * testH r.1.2) * (f r.1.1 r.2.2 * f r.2.1 r.1.2)) ν :=
      Integrable.of_bound
        ((((testH_continuous.measurable.comp (measurable_fst.comp measurable_fst)).mul
          (testH_continuous.measurable.comp (measurable_snd.comp measurable_fst))).mul
          ((hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))).mul
            (hf_meas.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))))).aestronglyMeasurable 400
        (Eventually.of_forall fun r => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pairRetained_bounds hsub i j _ _).1,
            abs_of_nonneg (pairRetained_bounds hsub i j _ _).1]
          have h12 : |testH r.1.1| * |testH r.1.2| ≤ 400 := (mul_le_mul (testH_abs_le _) (testH_abs_le _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
          have h34 : f r.1.1 r.2.2 * f r.2.1 r.1.2 ≤ 1 := mul_le_one₀ (pairRetained_bounds hsub i j _ _).2 (pairRetained_bounds hsub i j _ _).1 (pairRetained_bounds hsub i j _ _).2
          nlinarith [mul_nonneg (abs_nonneg (testH r.1.1)) (abs_nonneg (testH r.1.2)), mul_nonneg (pairRetained_bounds hsub i j r.1.1 r.2.2).1 (pairRetained_bounds hsub i j r.2.1 r.1.2).1])
    have hprod2 : I_hk * I_kh = ∫ r : (ℝ × ℝ) × (ℝ × ℝ), (testH r.1.1 * testH r.1.2) * (f r.1.1 r.2.2 * f r.2.1 r.1.2) ∂ν := by
      rw [MeasureTheory.integral_prod _ hI2]
      have hinner_eval : ∀ q1 : ℝ × ℝ,
          (∫ q2 : ℝ × ℝ, (testH q1.1 * testH q1.2) * (f q1.1 q2.2 * f q2.1 q1.2) ∂(μ.prod μ)) =
          (∫ y' : ℝ, testH q1.1 * f q1.1 y' ∂μ) * (∫ x' : ℝ, testH q1.2 * f x' q1.2 ∂μ) := fun q1 => by
        have hrew : (fun q2 : ℝ × ℝ => (testH q1.1 * testH q1.2) * (f q1.1 q2.2 * f q2.1 q1.2)) =
            fun q2 => (testH q1.2 * f q2.1 q1.2) * (testH q1.1 * f q1.1 q2.2) := by ext q2; ring
        rw [hrew, MeasureTheory.integral_prod_mul (fun x' => testH q1.2 * f x' q1.2)
          (fun y' => testH q1.1 * f q1.1 y'), mul_comm]
      simp_rw [hinner_eval]
      rw [MeasureTheory.integral_prod_mul (fun x => ∫ y' : ℝ, testH x * f x y' ∂μ)
        (fun y => ∫ x' : ℝ, testH y * f x' y ∂μ)]
      have h1 : (∫ x : ℝ, ∫ y' : ℝ, testH x * f x y' ∂μ ∂μ) = I_hk := by
        rw [hI_hk', MeasureTheory.integral_prod]
        exact Integrable.of_bound ((testH_continuous.measurable.comp measurable_fst).mul hf_meas).aestronglyMeasurable 20
          (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pairRetained_bounds hsub i j _ _).1]; nlinarith [testH_abs_le q.1, (pairRetained_bounds hsub i j q.1 q.2).1, (pairRetained_bounds hsub i j q.1 q.2).2, abs_nonneg (testH q.1)])
      have h2 : (∫ y : ℝ, ∫ x' : ℝ, testH y * f x' y ∂μ ∂μ) = I_kh := by
        rw [hI_kh', MeasureTheory.integral_prod_symm]
        exact Integrable.of_bound ((testH_continuous.measurable.comp measurable_snd).mul hf_meas).aestronglyMeasurable 20
          (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pairRetained_bounds hsub i j _ _).1]; nlinarith [testH_abs_le q.2, (pairRetained_bounds hsub i j q.1 q.2).1, (pairRetained_bounds hsub i j q.1 q.2).2, abs_nonneg (testH q.2)])
      rw [h1, h2]
    have hI1 : Integrable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => (testH r.1.1 * testH r.1.2) * (f r.1.1 r.1.2 * f r.2.1 r.2.2)) ν :=
      Integrable.of_bound
        ((((testH_continuous.measurable.comp (measurable_fst.comp measurable_fst)).mul
          (testH_continuous.measurable.comp (measurable_snd.comp measurable_fst))).mul
          ((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)))).aestronglyMeasurable 400
        (Eventually.of_forall fun r => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pairRetained_bounds hsub i j _ _).1,
            abs_of_nonneg (pairRetained_bounds hsub i j _ _).1]
          have h12 : |testH r.1.1| * |testH r.1.2| ≤ 400 := (mul_le_mul (testH_abs_le _) (testH_abs_le _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
          have h34 : f r.1.1 r.1.2 * f r.2.1 r.2.2 ≤ 1 := mul_le_one₀ (pairRetained_bounds hsub i j _ _).2 (pairRetained_bounds hsub i j _ _).1 (pairRetained_bounds hsub i j _ _).2
          nlinarith [mul_nonneg (abs_nonneg (testH r.1.1)) (abs_nonneg (testH r.1.2)), mul_nonneg (pairRetained_bounds hsub i j r.1.1 r.1.2).1 (pairRetained_bounds hsub i j r.2.1 r.2.2).1])
    have hdiff_I : |I_hh * I_kk - I_hk * I_kh| ≤ 400 * M_mix := by
      rw [hprod1, hprod2, ← integral_sub hI1 hI2]
      have hae_S : ∀ᵐ r : (ℝ × ℝ) × (ℝ × ℝ) ∂ν, r.1.1 ∈ S ∧ r.1.2 ∈ S ∧ r.2.1 ∈ S ∧ r.2.2 ∈ S := by
        have h2 : ∀ᵐ r : (ℝ × ℝ) × (ℝ × ℝ) ∂ν, r.1 ∈ S ×ˢ S ∧ r.2 ∈ S ×ˢ S := by
          dsimp only [ν, μ]; rw [Measure.prod_restrict, Measure.prod_restrict]
          exact ae_restrict_mem ((measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc))
        exact h2.mono fun r hr => ⟨hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩
      calc |∫ r, ((testH r.1.1 * testH r.1.2) * (f r.1.1 r.1.2 * f r.2.1 r.2.2) -
              (testH r.1.1 * testH r.1.2) * (f r.1.1 r.2.2 * f r.2.1 r.1.2)) ∂ν|
          ≤ ∫ r, |(testH r.1.1 * testH r.1.2) * (f r.1.1 r.1.2 * f r.2.1 r.2.2) -
              (testH r.1.1 * testH r.1.2) * (f r.1.1 r.2.2 * f r.2.1 r.1.2)| ∂ν := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) (fun r => (testH r.1.1 * testH r.1.2) * (f r.1.1 r.1.2 * f r.2.1 r.2.2) - (testH r.1.1 * testH r.1.2) * (f r.1.1 r.2.2 * f r.2.1 r.1.2))
        _ ≤ ∫ _r, 400 * M_mix ∂ν := integral_mono_ae (hI1.sub hI2).abs (integrable_const _) (hae_S.mono fun r hr => by
            dsimp only; rw [← mul_sub, abs_mul, abs_mul]
            have h1 := testH_abs_le r.1.1; have h2 := testH_abs_le r.1.2
            have h3 := pairRetained_mixed_diff_bound hG hKcl hKcv hsub hτ0 hτ1 hge i j r.1.1 hr.1 r.1.2 hr.2.1 r.2.1 hr.2.2.1 r.2.2 hr.2.2.2
            have h12 : |testH r.1.1| * |testH r.1.2| ≤ 400 := (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
            exact mul_le_mul h12 h3 (abs_nonneg _) (by norm_num))
        _ = 400 * M_mix := by simp
    nlinarith [abs_nonneg (I_hh * I_kk - I_hk * I_kh)]
  -- Deduce `|covHH K i k|`:
  have hcovHH_eq : covHH K i k = (∫ y, testH (y i) * testH (y k) ∂(law (unif K))) - meanH K i * meanH K k := by
    unfold covHH
    have hint_h : ∀ a : Fin (d + 2), Integrable (fun y : Space (d + 2) => testH (y a)) (law (unif K)) := fun a =>
      Integrable.of_bound (testH_continuous.comp (continuous_apply a)).aestronglyMeasurable 20
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact testH_abs_le _)
    have hint_hh : Integrable (fun y : Space (d + 2) => testH (y i) * testH (y k)) (law (unif K)) :=
      Integrable.of_bound ((testH_continuous.comp (continuous_apply i)).mul (testH_continuous.comp (continuous_apply k))).aestronglyMeasurable 400
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (testH_abs_le _) (testH_abs_le _) (abs_nonneg _) (by norm_num)).trans (by norm_num))
    have hrew : (fun y : Space (d + 2) => (testH (y i) - meanH K i) * (testH (y k) - meanH K k)) =
        fun y => ((testH (y i) * testH (y k) - meanH K k * testH (y i)) - meanH K i * testH (y k)) + meanH K i * meanH K k := by
      ext y; ring
    have h12 : Integrable (fun y : Space (d + 2) => testH (y i) * testH (y k) - meanH K k * testH (y i)) (law (unif K)) := hint_hh.sub ((hint_h i).const_mul _)
    have h123 : Integrable (fun y : Space (d + 2) => (testH (y i) * testH (y k) - meanH K k * testH (y i)) - meanH K i * testH (y k)) (law (unif K)) := h12.sub ((hint_h k).const_mul _)
    rw [hrew, integral_add h123 (integrable_const _), integral_sub h12 ((hint_h k).const_mul _), integral_sub hint_hh ((hint_h i).const_mul _), integral_const_mul, integral_const_mul]
    -- done

    simp only [integral_const, smul_eq_mul]
    have huniv : (law (unif K)).real Set.univ = 1 := by simp [Measure.real]
    rw [huniv, one_mul]; change _ = (∫ y, testH (y i) * testH (y k) ∂(law (unif K))) - meanH K i * meanH K k
    dsimp only [meanH]; ring
  have hcovHH_bd : |covHH K i k| ≤ 8 * |Ehk i k| * |Ehk k i| + |meanH K i| * |meanH K k| + 800 * M_mix := by
    have hEhh_bd : |∫ y, testH (y i) * testH (y k) ∂(law (unif K))| ≤ 8 * |Ehk i k| * |Ehk k i| + 800 * M_mix := by
      have h1 : |∫ y, testH (y i) * testH (y k) ∂(law (unif K))| * (∫ y, kInd (y i) * kInd (y k) ∂(law (unif K))) ≤
          |Ehk i k| * |Ehk k i| + 100 * M_mix := by
        rw [← abs_of_pos (by linarith : 0 < ∫ y, kInd (y i) * kInd (y k) ∂(law (unif K))), ← abs_mul, ← abs_mul (Ehk i k)]
        have htri := abs_sub_abs_le_abs_sub ((∫ y, testH (y i) * testH (y k) ∂(law (unif K))) * (∫ y, kInd (y i) * kInd (y k) ∂(law (unif K)))) (Ehk i k * Ehk k i)
        linarith
      nlinarith [abs_nonneg (∫ y, testH (y i) * testH (y k) ∂(law (unif K)))]
    rw [hcovHH_eq]
    calc |(∫ y, testH (y i) * testH (y k) ∂(law (unif K))) - meanH K i * meanH K k|
        ≤ |∫ y, testH (y i) * testH (y k) ∂(law (unif K))| + |meanH K i * meanH K k| := abs_sub _ _
      _ = |∫ y, testH (y i) * testH (y k) ∂(law (unif K))| + |meanH K i| * |meanH K k| := by rw [abs_mul]
      _ ≤ 8 * |Ehk i k| * |Ehk k i| + |meanH K i| * |meanH K k| + 800 * M_mix := by linarith
  -- Express `Ehk k i = ∫ y, sliceTestVec testH (sliceInCube K i (y i)) j * kInd (y i) ∂(law (unif K))`!
  have hEhk_tower : Ehk k i = ∫ y, sliceTestVec testH (sliceInCube K i (y i)) j * kInd (y i) ∂(law (unif K)) := by
    have hsm : Measurable (fun t : ℝ => sliceTestVec testH (sliceInCube K i t) j * kInd t) :=
      ((measurable_pi_apply j).comp (measurable_sliceTestVec hKm hsub i testH_continuous)).mul measurable_kInd
    have hbd : ∀ t ∈ Icc (-1 : ℝ) 1, |sliceTestVec testH (sliceInCube K i t) j * kInd t| ≤ 20 := fun t _ => by
      rw [abs_mul]
      exact (mul_le_mul (sliceTestVec_coord_abs_le (sliceInCube_isClosed hKcl i t).measurableSet
        (sliceInCube_subset_cube hsub i t) (by norm_num) testH_continuous (fun r _ => testH_abs_le r) j)
        (hk_bd t) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht)) _ hsm ⟨20, hbd⟩]
    dsimp only [Ehk]
    rw [integral_law_unif_eq_cubeProb hKm hsub hp_pos (fun y => testH (y k) * kInd (y i))]
    have hI_all : Integrable (K.indicator (fun y : Space (d + 2) => testH (y k) * kInd (y i))) (cubeProb (d + 2)) := by
      have := cubeProb_isProbabilityMeasure (d + 2)
      exact Integrable.of_bound (((testH_continuous.measurable.comp (measurable_pi_apply k)).mul
        (measurable_kInd.comp (measurable_pi_apply i))).indicator hKm).aestronglyMeasurable 20 (Eventually.of_forall fun y => by
          by_cases hy : y ∈ K
          · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (testH_abs_le _) (hk_bd _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
          · simp [hy])
    rw [cubeProb_fubini_slice i _ hI_all]
    congr 1; refine integral_congr_ae (ae_unifInterval_mem.mono fun t ht => ?_)
    have hqt_pos : 0 < volFrac (sliceInCube K i t) := lt_of_lt_of_le (by linarith) (hge i t ht)
    have hfun : (fun w : Space (d + 1) => K.indicator (fun z : Space (d + 2) => testH (z k) * kInd (z i))
        (Fin.insertNth (α := fun _ => ℝ) i t w)) =
        fun w => kInd t * (sliceInCube K i t).indicator (fun w => testH (w j)) w := by
      ext w; by_cases hw : w ∈ sliceInCube K i t
      · have hw' : Fin.insertNth (α := fun _ => ℝ) i t w ∈ K := hw
        rw [indicator_of_mem hw', indicator_of_mem hw, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_comm]
      · have hw' : Fin.insertNth (α := fun _ => ℝ) i t w ∉ K := hw
        rw [indicator_of_notMem hw', indicator_of_notMem hw, mul_zero]
    change (∫ w, K.indicator (fun z : Space (d + 2) => testH (z k) * kInd (z i)) (Fin.insertNth (α := fun _ => ℝ) i t w) ∂cubeProb (d + 1)) =
      volFrac (sliceInCube K i t) * (sliceTestVec testH (sliceInCube K i t) j * kInd t)
    rw [hfun, integral_const_mul, sliceTestVec_eq_cubeProb (sliceInCube_isClosed hKcl i t).measurableSet
      (sliceInCube_subset_cube hsub i t) testH j]
    field_simp [hqt_pos.ne']
  -- Uniform bound `|Ehk k i| ≤ 40 * √τ` via `sliceTestVec_sqNorm_le`:
  have hEhk_unif : |Ehk k i| ≤ 40 * Real.sqrt τ := by
    rw [hEhk_tower]
    have hsm : Measurable (fun y : Space (d + 2) => sliceTestVec testH (sliceInCube K i (y i)) j * kInd (y i)) :=
      (((measurable_pi_apply j).comp (measurable_sliceTestVec hKm hsub i testH_continuous)).comp (measurable_pi_apply i)).mul
        (measurable_kInd.comp (measurable_pi_apply i))
    have hI : Integrable (fun y : Space (d + 2) => sliceTestVec testH (sliceInCube K i (y i)) j * kInd (y i)) (law (unif K)) :=
      Integrable.of_bound hsm.aestronglyMeasurable 20 (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (sliceTestVec_coord_abs_le (sliceInCube_isClosed hKcl i (y i)).measurableSet
          (sliceInCube_subset_cube hsub i (y i)) (by norm_num) testH_continuous (fun r _ => testH_abs_le r) j)
          (hk_bd _) (abs_nonneg _) (by norm_num)).trans (by norm_num))
    have hae_i : ∀ᵐ y ∂(law (unif K)), y i ∈ Ioo (-1 : ℝ) 1 := by
      have h1 := integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht))
        ((Ioo (-1 : ℝ) 1)ᶜ.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator measurableSet_Ioo.compl)
        ⟨1, fun t _ => by by_cases h : t ∈ (Ioo (-1 : ℝ) 1)ᶜ <;> simp [h]⟩
      have h0 : (∫ t, volFrac (sliceInCube K i t) * (Ioo (-1 : ℝ) 1)ᶜ.indicator (fun _ => (1 : ℝ)) t ∂Inputs.unifInterval) = 0 :=
        integral_eq_zero_of_ae (ae_unifInterval_mem.mono fun t ht => by simp [ht])
      rw [h0, mul_zero] at h1
      have hset : (law (unif K)) {y : Space (d + 2) | y i ∉ Ioo (-1 : ℝ) 1} = 0 := by
        have hm_set : MeasurableSet {y : Space (d + 2) | y i ∉ Ioo (-1 : ℝ) 1} :=
          (measurable_pi_apply i) measurableSet_Ioo.compl
        have hind : (fun y : Space (d + 2) => (Ioo (-1 : ℝ) 1)ᶜ.indicator (fun _ => (1 : ℝ)) (y i)) =
            {y : Space (d + 2) | y i ∉ Ioo (-1 : ℝ) 1}.indicator (fun _ => (1 : ℝ)) := by
          funext y
          simp only [Set.indicator, Set.mem_compl_iff, Set.mem_setOf_eq]
        rw [hind, integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one] at h1
        exact (ENNReal.toReal_eq_zero_iff _).mp h1 |>.resolve_right (measure_ne_top _ _)
      exact ae_iff.mpr (by simpa using hset)
    calc |∫ y, sliceTestVec testH (sliceInCube K i (y i)) j * kInd (y i) ∂(law (unif K))|
        ≤ ∫ y, |sliceTestVec testH (sliceInCube K i (y i)) j * kInd (y i)| ∂(law (unif K)) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := law (unif K)) (fun y => sliceTestVec testH (sliceInCube K i (y i)) j * kInd (y i))
      _ ≤ ∫ _y, 40 * Real.sqrt τ ∂(law (unif K)) := integral_mono_ae hI.abs (integrable_const _) (hae_i.mono fun y hy => by
          dsimp only; rw [abs_mul]
          have hsq := sliceTestVec_sqNorm_le (sliceInCube_isClosed hKcl i (y i)).measurableSet
            (sliceInCube_subset_cube hsub i (y i)) hτ0 (by linarith) (by norm_num : (0 : ℝ) < 20)
            (hge i (y i) hy) testH_continuous testH_odd (fun t _ => testH_abs_le t)
          have hj_le : (sliceTestVec testH (sliceInCube K i (y i)) j) ^ 2 ≤ 1600 * τ := by
            have hle : (sliceTestVec testH (sliceInCube K i (y i)) j) ^ 2 ≤ sqNorm (sliceTestVec testH (sliceInCube K i (y i))) :=
              Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ j)
            linarith
          have habs_j : |sliceTestVec testH (sliceInCube K i (y i)) j| ≤ 40 * Real.sqrt τ := by
            have hsq2 : (sliceTestVec testH (sliceInCube K i (y i)) j) ^ 2 ≤ (40 * Real.sqrt τ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hτ0.le]; linarith
            rw [← sq_abs] at hsq2; exact le_of_sq_le_sq hsq2 (by positivity)
          exact (mul_le_mul habs_j (hk_bd _) (abs_nonneg _) (by positivity)).trans (by ring_nf; rfl))
      _ = 40 * Real.sqrt τ := by simp
  -- Regression decomposition bound on `|Ehk k i|`:
  have hEhk_reg : |Ehk k i| ≤ |meanH K k| + 16 * τ * |covHY K k i| + Real.sqrt (∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))) := by
    rw [hEhk_tower]
    have hsplit : (fun y : Space (d + 2) => sliceTestVec testH (sliceInCube K i (y i)) j * kInd (y i)) =
        fun y => (meanH K k * kInd (y i) + (covHY K k i / varY K i) * ((y i - meanY K i) * kInd (y i))) + R_h i (y i) j * kInd (y i) := by
      ext y; dsimp only [R_h, k]; ring
    have hae_Q : ∀ᵐ y ∂(law (unif K)), y ∈ cube (d + 2) := (ae_law_unif_mem hKm).mono fun y hy => hsub hy
    have hIk : Integrable (fun y : Space (d + 2) => kInd (y i)) (law (unif K)) :=
      Integrable.of_bound (measurable_kInd.comp (measurable_pi_apply i)).aestronglyMeasurable 1 (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hk_bd _)
    have hIyk : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * kInd (y i)) (law (unif K)) :=
      Integrable.of_bound (((measurable_pi_apply i).sub measurable_const).mul (measurable_kInd.comp (measurable_pi_apply i))).aestronglyMeasurable
        (1 + |meanY K i|) (hae_Q.mono fun y hy => by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |y i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i))
          have h1m : |y i - meanY K i| ≤ 1 + |meanY K i| := (abs_sub _ _).trans (by linarith)
          exact (mul_le_mul h1m (hk_bd _) (abs_nonneg _) (by positivity)).trans (by rw [mul_one]))
    have hIRm : Measurable (fun y : Space (d + 2) => R_h i (y i) j) :=
      (((measurable_pi_apply j).comp (measurable_sliceTestVec hKm hsub i testH_continuous)).comp (measurable_pi_apply i)).sub measurable_const |>.sub
        (((measurable_pi_apply i).sub measurable_const).mul measurable_const)
    have hIR_bd : ∀ᵐ y ∂(law (unif K)), |R_h i (y i) j| ≤ 20 + |meanH K k| + (1 + |meanY K i|) * |covHY K k i / varY K i| :=
      hae_Q.mono fun y hy => by
        dsimp only [R_h, k]
        have h1 := sliceTestVec_coord_abs_le (sliceInCube_isClosed hKcl i (y i)).measurableSet
          (sliceInCube_subset_cube hsub i (y i)) (by norm_num) testH_continuous (fun r _ => testH_abs_le r) j
        have h2 : |y i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i))
        calc |sliceTestVec testH (sliceInCube K i (y i)) j - meanH K (i.succAbove j) - (y i - meanY K i) * (covHY K (i.succAbove j) i / varY K i)|
            ≤ |sliceTestVec testH (sliceInCube K i (y i)) j - meanH K (i.succAbove j)| + |(y i - meanY K i) * (covHY K (i.succAbove j) i / varY K i)| := abs_sub _ _
          _ ≤ (|sliceTestVec testH (sliceInCube K i (y i)) j| + |meanH K (i.succAbove j)|) + |y i - meanY K i| * |covHY K (i.succAbove j) i / varY K i| := by
              rw [abs_mul]; linarith [abs_sub (sliceTestVec testH (sliceInCube K i (y i)) j) (meanH K (i.succAbove j))]
          _ ≤ 20 + |meanH K (i.succAbove j)| + (1 + |meanY K i|) * |covHY K (i.succAbove j) i / varY K i| := by
              have h3 : |y i - meanY K i| ≤ 1 + |meanY K i| := (abs_sub _ _).trans (by linarith)
              nlinarith [abs_nonneg (covHY K (i.succAbove j) i / varY K i)]
    have hIR : Integrable (fun y : Space (d + 2) => R_h i (y i) j) (law (unif K)) :=
      Integrable.of_bound hIRm.aestronglyMeasurable _ (hIR_bd.mono fun y hy => by rwa [Real.norm_eq_abs])
    have hIR2 : Integrable (fun y : Space (d + 2) => (R_h i (y i) j) ^ 2) (law (unif K)) :=
      Integrable.of_bound (hIRm.pow_const 2).aestronglyMeasurable ((20 + |meanH K k| + (1 + |meanY K i|) * |covHY K k i / varY K i|) ^ 2)
        (hIR_bd.mono fun y hy => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
    have hIRk : Integrable (fun y : Space (d + 2) => R_h i (y i) j * kInd (y i)) (law (unif K)) :=
      Integrable.of_bound (hIRm.mul (measurable_kInd.comp (measurable_pi_apply i))).aestronglyMeasurable _
        (hIR_bd.mono fun y hy => by rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul hy (hk_bd _) (abs_nonneg _) (by positivity)).trans (by rw [mul_one]))
    have hI_sum : Integrable (fun y : Space (d + 2) =>
        meanH K k * kInd (y i) + (covHY K k i / varY K i) * ((y i - meanY K i) * kInd (y i)))
        (law (unif K)) := (hIk.const_mul _).add (hIyk.const_mul _)
    rw [hsplit, integral_add hI_sum hIRk,
      integral_add (hIk.const_mul (meanH K k)) (hIyk.const_mul (covHY K k i / varY K i)),
      integral_const_mul, integral_const_mul]
    have hT1 : |meanH K k * ∫ y, kInd (y i) ∂(law (unif K))| ≤ |meanH K k| := by
      rw [abs_mul]
      have hk1 : |∫ y, kInd (y i) ∂(law (unif K))| ≤ 1 := by
        calc |∫ y, kInd (y i) ∂(law (unif K))| ≤ ∫ y, |kInd (y i)| ∂(law (unif K)) := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := law (unif K)) (fun y => kInd (y i))
          _ ≤ ∫ _y, (1 : ℝ) ∂(law (unif K)) := integral_mono hIk.abs (integrable_const _) fun y => hk_bd _
          _ = 1 := by simp
      exact (mul_le_mul_of_nonneg_left hk1 (abs_nonneg _)).trans (by linarith)
    have hT2 : |(covHY K k i / varY K i) * ∫ y, (y i - meanY K i) * kInd (y i) ∂(law (unif K))| ≤ 16 * τ * |covHY K k i| := by
      rw [abs_mul, abs_div, abs_of_pos (by linarith [(hmarg.2.2.2.2.2.2.1 i).1] : 0 < varY K i)]
      have hdiv : |covHY K k i| / varY K i ≤ 4 * |covHY K k i| := by
        rw [div_le_iff₀ (by linarith [(hmarg.2.2.2.2.2.2.1 i).1])]; nlinarith [(hmarg.2.2.2.2.2.2.1 i).1, abs_nonneg (covHY K k i)]
      have hodd_k : (∫ t, t * kInd t ∂Inputs.unifInterval) = 0 := by
        rw [integral_unifInterval_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have hneg := intervalIntegral.integral_comp_neg (fun t => t * kInd t) (a := (-1 : ℝ)) (b := 1)
        have hfun : (fun t : ℝ => -t * kInd (-t)) = fun t => -(t * kInd t) := by ext t; unfold kInd; simp only [abs_neg, neg_mul]
        simp only [hfun, neg_neg, intervalIntegral.integral_neg] at hneg; linarith
      have hyk_le : |∫ y, y i * kInd (y i) ∂(law (unif K))| ≤ 2 * τ := by
        have h := hmarg.2.2.2.1 i (fun t => t * kInd t) 1 (by norm_num) (measurable_id.mul measurable_kInd)
          (fun t ht => by rw [abs_mul]; exact (mul_le_mul (abs_le.mpr ht) (hk_bd t) (abs_nonneg _) (by norm_num)).trans (by norm_num))
        rw [hodd_k, sub_zero] at h; linarith
      have hsub_yk : |∫ y, (y i - meanY K i) * kInd (y i) ∂(law (unif K))| ≤ 4 * τ := by
        have hrew : (fun y : Space (d + 2) => (y i - meanY K i) * kInd (y i)) = fun y => y i * kInd (y i) - meanY K i * kInd (y i) := by ext y; ring
        have hIyk1 : Integrable (fun y : Space (d + 2) => y i * kInd (y i)) (law (unif K)) :=
          Integrable.of_bound ((measurable_pi_apply i).mul (measurable_kInd.comp (measurable_pi_apply i))).aestronglyMeasurable 1
            (hae_Q.mono fun y hy => by
              rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (abs_le.mpr ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i))) (hk_bd _) (abs_nonneg _) (by norm_num)).trans (by norm_num))
        rw [hrew, integral_sub hIyk1 (hIk.const_mul _), integral_const_mul]
        have hk1 : |∫ y, kInd (y i) ∂(law (unif K))| ≤ 1 := by
          calc |∫ y, kInd (y i) ∂(law (unif K))| ≤ ∫ y, |kInd (y i)| ∂(law (unif K)) := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := law (unif K)) (fun y => kInd (y i))
            _ ≤ ∫ _y, (1 : ℝ) ∂(law (unif K)) := integral_mono hIk.abs (integrable_const _) fun y => hk_bd _
            _ = 1 := by simp
        calc |(∫ y, y i * kInd (y i) ∂(law (unif K))) - meanY K i * ∫ y, kInd (y i) ∂(law (unif K))|
            ≤ |∫ y, y i * kInd (y i) ∂(law (unif K))| + |meanY K i| * |∫ y, kInd (y i) ∂(law (unif K))| := by rw [← abs_mul]; exact abs_sub _ _
          _ ≤ 2 * τ + (2 * τ) * 1 := by linarith [hmarg.2.2.2.2.1 i, mul_le_mul_of_nonneg_left hk1 (abs_nonneg (meanY K i))]
          _ = 4 * τ := by ring
      calc |covHY K k i| / varY K i * |∫ y, (y i - meanY K i) * kInd (y i) ∂(law (unif K))|
          ≤ (4 * |covHY K k i|) * (4 * τ) := mul_le_mul hdiv hsub_yk (abs_nonneg _) (by positivity)
        _ = 16 * τ * |covHY K k i| := by ring
    have hT3 : |∫ y, R_h i (y i) j * kInd (y i) ∂(law (unif K))| ≤ Real.sqrt (∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))) := by
      have h1 : |∫ y, R_h i (y i) j * kInd (y i) ∂(law (unif K))| ≤ ∫ y, |R_h i (y i) j| ∂(law (unif K)) := by
        refine le_trans ?_ (integral_mono hIRk.abs hIR.abs fun y => by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hk_bd _) (abs_nonneg _)).trans (by rw [mul_one]))
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := law (unif K))
          (fun y => R_h i (y i) j * kInd (y i))
      refine h1.trans ?_
      set m := ∫ y, |R_h i (y i) j| ∂(law (unif K))
      have hle : (∫ y, 2 * m * |R_h i (y i) j| ∂(law (unif K))) ≤
          ∫ y, m ^ 2 + (R_h i (y i) j) ^ 2 ∂(law (unif K)) := by
        refine integral_mono (hIR.abs.const_mul (2 * m)) ((integrable_const (m ^ 2)).add hIR2) ?_
        intro y
        dsimp only
        rw [← sq_abs (R_h i (y i) j)]
        linarith only [sq_nonneg (m - |R_h i (y i) j|)]
      rw [integral_const_mul, integral_add (integrable_const _) hIR2, integral_const,
        probReal_univ, one_smul] at hle
      apply Real.le_sqrt_of_sq_le
      linarith only [hle]
    calc |meanH K k * (∫ y, kInd (y i) ∂(law (unif K))) +
            covHY K k i / varY K i * (∫ y, (y i - meanY K i) * kInd (y i) ∂(law (unif K))) +
            ∫ y, R_h i (y i) j * kInd (y i) ∂(law (unif K))|
        ≤ |meanH K k * (∫ y, kInd (y i) ∂(law (unif K))) +
            covHY K k i / varY K i * (∫ y, (y i - meanY K i) * kInd (y i) ∂(law (unif K)))| +
          |∫ y, R_h i (y i) j * kInd (y i) ∂(law (unif K))| := abs_add_le _ _
      _ ≤ |meanH K k * (∫ y, kInd (y i) ∂(law (unif K)))| +
          |covHY K k i / varY K i * (∫ y, (y i - meanY K i) * kInd (y i) ∂(law (unif K)))| +
          |∫ y, R_h i (y i) j * kInd (y i) ∂(law (unif K))| := by linarith [abs_add_le (meanH K k * (∫ y, kInd (y i) ∂(law (unif K)))) (covHY K k i / varY K i * (∫ y, (y i - meanY K i) * kInd (y i) ∂(law (unif K))))]
      _ ≤ |meanH K k| + 16 * τ * |covHY K k i| + Real.sqrt (∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))) := by linarith
  refine ⟨?_, hEhk_unif, hEhk_reg⟩
  rw [mul_assoc 800]
  exact hcovHH_bd

/-! ### Final Assembly: `centroidMixedEstimate` and `lem_centroid` -/

private def centroidOffSq {d : ℕ} (K : Set (Space (d + 2))) : ℝ :=
  ∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
    (covY K i (i.succAbove j)) ^ 2

private def centroidTestOffSq {d : ℕ} (K : Set (Space (d + 2))) : ℝ :=
  ∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
    (covHH K i (i.succAbove j)) ^ 2

private def centroidCost {d : ℕ} (K : Set (Space (d + 2))) : ℝ :=
  ∑ i : Fin (d + 2), ∫ t, volFrac (sliceInCube K i t) *
    sqNorm (fun j : Fin (d + 1) =>
      retainedCentroid (sliceInCube K i t) j -
        retainedCentroid K (i.succAbove j)) ∂Inputs.unifInterval

private def centroidMixedEstimate : Prop :=
  ∃ D : ℝ, 0 < D ∧
    ∀ {d : ℕ} {K : Set (Space (d + 2))},
      IsClosed K → Convex ℝ K → K ⊆ cube (d + 2) →
      ∀ {τ B : ℝ}, 0 < τ → τ ≤ 1 / 10000 → 200 ≤ B →
      (∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1,
        1 - τ ≤ volFrac (sliceInCube K i t)) →
      correctedTrace B K ≤ Real.sqrt τ →
      centroidTestOffSq K ≤
        D * Real.sqrt τ * (correctedTrace B K + centroidOffSq K)

set_option maxHeartbeats 2800000 in
private lemma centroidMixedEstimate_proved (hG : Inputs.Goel278G) : centroidMixedEstimate := by
  obtain ⟨C_aff, hC_aff_pos, haff⟩ := affine_regression_and_replacement hG
  let D : ℝ := 10 ^ 26 * (C_aff + 1)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD_pos, ?_⟩
  intro d K hKcl hKcv hsub τ B hτ0 hτ1 hB hge hH_le
  have hKm : MeasurableSet K := hKcl.measurableSet
  have hcurv := marginal_curvature_estimates hKcl hKcv hsub hτ0 hτ1 hB hge
  have hlaw := marginal_law_unif_estimates hKcl hsub hτ0 hτ1 hge
  have hr := haff hKcl hKcv hsub hτ0 hτ1 hB hge
  have hp_pos : 0 < volFrac K := by linarith only [hlaw.1, hτ1]
  have := law_unif_isProbabilityMeasure hKm hsub hp_pos
  have hae_Q : ∀ᵐ y ∂(law (unif K)), y ∈ cube (d + 2) :=
    (ae_law_unif_mem hKm).mono fun _ hy => hsub hy
  have hcentered : ∀ y ∈ cube (d + 2), ∀ i : Fin (d + 2), |y i - meanY K i| ≤ 2 := by
    intro y hy i
    rw [Witnesses.cube_eq_pi] at hy
    have hyi : |y i| ≤ 1 := abs_le.mpr (hy i (mem_univ i))
    exact (abs_sub _ _).trans (by linarith only [hyi, hlaw.2.2.2.2.1 i, hτ1])
  have hτle : τ ≤ 1 := by linarith only [hτ1]
  have hτsq : τ ^ 2 ≤ τ := by rw [sq]; exact mul_le_of_le_one_right hτ0.le hτle
  have hτsqrt := Real.le_sqrt_of_sq_le hτsq
  have hsqrt1 := Real.sqrt_le_one.mpr hτle
  let Δ : Fin (d + 2) → ℝ := fun a =>
    ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K a t))) ∂Inputs.unifInterval
  let Ehk : Fin (d + 2) → Fin (d + 2) → ℝ := fun a b =>
    ∫ y, testH (y a) * kInd (y b) ∂(law (unif K))
  let R_h : Fin (d + 2) → ℝ → Space (d + 1) := fun a t b =>
    sliceTestVec testH (sliceInCube K a t) b - meanH K (a.succAbove b) -
      (t - meanY K a) * (covHY K (a.succAbove b) a / varY K a)
  set H := correctedTrace B K
  set offSq := centroidOffSq K
  have hΔ_nn : ∀ a : Fin (d + 2), 0 ≤ Δ a := fun a => (hcurv.2.2.1 a).1
  have hΔ_le : ∀ a : Fin (d + 2), Δ a ≤ 4 * τ := fun a => (hcurv.2.2.1 a).2
  have hcurv_sum : (∑ i : Fin (d + 2), (Δ i + (retainedCentroid K i) ^ 2)) ≤ 2 * H :=
    hcurv.2.2.2.2.2.2.1
  have hsum_Δ : (∑ i : Fin (d + 2), Δ i) ≤ 2 * H :=
    le_trans (Finset.sum_le_sum fun i _ =>
      le_add_of_nonneg_right (sq_nonneg (retainedCentroid K i))) hcurv_sum
  have hH_nn : 0 ≤ H := by
    have hn := Finset.sum_nonneg (s := Finset.univ) fun i _ => hΔ_nn i
    linarith only [hn, hsum_Δ]
  have hoff_nn : 0 ≤ offSq :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHsq : H ^ 2 ≤ Real.sqrt τ * H := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hH_le hH_nn
  have htotal : 0 ≤ H + offSq := add_nonneg hH_nn hoff_nn
  have htotal_sqrt := mul_nonneg (Real.sqrt_nonneg τ) htotal
  -- Bound `∑ a, (meanH K a)^2 ≤ 10^7 * H` using `meanH_abs_le_centroid_curv`:
  have hsum_meanH2 : (∑ a : Fin (d + 2), (meanH K a) ^ 2) ≤ 10 ^ 7 * H := by
    calc
      _ ≤ ∑ a : Fin (d + 2), 5000000 * (Δ a + (retainedCentroid K a) ^ 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hm : |meanH K a| ≤ 300 * |retainedCentroid K a| + 1500 * Δ a :=
          meanH_abs_le_centroid_curv hKcl hKcv hsub hτ0 hτ1 hge a
        have hd : Δ a ^ 2 ≤ Δ a := by
          rw [sq]
          exact mul_le_of_le_one_right (hΔ_nn a) (by linarith only [hΔ_le a, hτ1])
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) hm 2).trans (add_sq_le.trans ?_)
        rw [mul_pow, mul_pow, sq_abs]
        linarith only [hd, hΔ_nn a, sq_nonneg (retainedCentroid K a)]
      _ ≤ 10 ^ 7 * H := by rw [← Finset.mul_sum]; linarith only [hcurv_sum]
  -- Uniform bound `|covY K i k| ≤ 4`:
  have hcovY_bd : ∀ a b : Fin (d + 2), |covY K a b| ≤ 4 := fun a b => by
    have hbd : ∀ᵐ y ∂(law (unif K)), ‖(y a - meanY K a) * (y b - meanY K b)‖ ≤ 4 :=
      hae_Q.mono fun y hy => by
        have hc := hcentered y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hc a) (hc b) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    simpa [Real.norm_eq_abs, covY] using norm_integral_le_of_norm_le_const hbd
  -- Omitting the diagonal can only decrease a sum of nonnegative products.
  have hprod : ∀ f : Fin (d + 2) → ℝ, (∀ i, 0 ≤ f i) →
      (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), f i * f (i.succAbove j)) ≤ (∑ i, f i) ^ 2 := by
    intro f hf
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, Fin.sum_univ_succAbove f i]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hf i)) (hf i)
  -- Step 1: Bound `∑ i, ∑ j, (Δ i + τ * covY^2) * (Δ k + τ * covY^2) ≤ 24 * √τ * (H + offSq)`:
  have hsum_L : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
      (Δ i + τ * (covY K i (i.succAbove j)) ^ 2) * (Δ (i.succAbove j) + τ * (covY K i (i.succAbove j)) ^ 2)) ≤
      24 * Real.sqrt τ * (H + offSq) := by
    have hpt : ∀ i : Fin (d + 2), ∀ j : Fin (d + 1),
        (Δ i + τ * (covY K i (i.succAbove j)) ^ 2) * (Δ (i.succAbove j) + τ * (covY K i (i.succAbove j)) ^ 2) ≤
        Δ i * Δ (i.succAbove j) + 24 * τ ^ 2 * (covY K i (i.succAbove j)) ^ 2 := fun i j => by
      have h1 := hΔ_le i
      have h2 := hΔ_le (i.succAbove j)
      have hc2 : (covY K i (i.succAbove j)) ^ 2 ≤ 16 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hcovY_bd i (i.succAbove j)) 2).trans (by norm_num)
      have hcross := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add h1 h2) hτ0.le) (sq_nonneg (covY K i (i.succAbove j)))
      have hfour := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hc2 (sq_nonneg (covY K i (i.succAbove j)))) (sq_nonneg τ)
      linarith only [hcross, hfour]
    calc
      _ ≤ ∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
          (Δ i * Δ (i.succAbove j) + 24 * τ ^ 2 * (covY K i (i.succAbove j)) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), Δ i * Δ (i.succAbove j)) +
          24 * τ ^ 2 * offSq := by
        simp only [Finset.sum_add_distrib, offSq, centroidOffSq, Finset.mul_sum]
      _ ≤ (2 * H) ^ 2 + 24 * τ ^ 2 * offSq := by
        exact add_le_add_left ((hprod Δ hΔ_nn).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hΔ_nn i) hsum_Δ 2)) _
      _ ≤ 24 * Real.sqrt τ * (H + offSq) := by
        linarith only [hHsq, sq_nonneg H,
          mul_le_mul_of_nonneg_right (hτsq.trans hτsqrt) hoff_nn]
  -- Step 2: Bound `∑ i, ∑ j, (meanH K i * meanH K k)^2 ≤ 10^14 * √τ * H`:
  have hsum_mm : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
      (meanH K i) ^ 2 * (meanH K (i.succAbove j)) ^ 2) ≤ 10 ^ 14 * Real.sqrt τ * H := by
    refine (hprod (fun i => (meanH K i) ^ 2) (fun _ => sq_nonneg _)).trans ?_
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_meanH2 2).trans ?_
    linarith only [hHsq]
  -- Use the same factored form for the mean terms in both sums below.
  simp only [← Finset.mul_sum] at hsum_mm
  have h3sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
    linarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hC_sqrt : C_aff * Real.sqrt τ ≤ C_aff :=
    mul_le_of_le_one_right hC_aff_pos.le hsqrt1
  -- Step 3: Bound `∑ i, ∑ j, (Ehk i k)^2 * (Ehk k i)^2`:
  -- First note `|Ehk k i| ≤ 40 * √τ` uniformly, AND `|Ehk k i| ≤ |meanH K k| + 16*τ*|covHY K k i| + √(∫ (R_h i (y i) j)^2)`.
  -- Write `b_{i, j} := 16 * τ * |covHY K (i.succAbove j) i| + √(∫ (R_h i (y i) j)^2)`.
  -- Then `|Ehk k i| ≤ |meanH K k| + b_{i, j}` and `|Ehk i k| ≤ 40 * √τ` (by symmetry)!
  have hsum_Ehk_prod : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
      (Ehk i (i.succAbove j)) ^ 2 * (Ehk (i.succAbove j) i) ^ 2) ≤
      (10 ^ 16 * (C_aff + 1)) * Real.sqrt τ * (H + offSq) := by
    -- Sum of `∫ (R_h i (y i) j)^2` over `i, j`:
    have hsum_Rh : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), ∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))) ≤
        C_aff * Real.sqrt τ * (2 * H + offSq) := by
      have hswap_i : ∀ i : Fin (d + 2), (∑ j : Fin (d + 1), ∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))) =
          ∫ y, sqNorm (R_h i (y i)) ∂(law (unif K)) := fun i => by
        unfold sqNorm
        refine (integral_finset_sum_local (μ := law (unif K)) (Finset.univ : Finset (Fin (d + 1)))
          (fun (j : Fin (d + 1)) (y : Space (d + 2)) => (R_h i (y i) j) ^ 2) fun j _ => ?_).symm
        have hIRm : Measurable (fun y : Space (d + 2) => R_h i (y i) j) :=
          (((measurable_pi_apply j).comp (measurable_sliceTestVec hKm hsub i testH_continuous)).comp
            (measurable_pi_apply i)).sub measurable_const |>.sub
              (((measurable_pi_apply i).sub measurable_const).mul measurable_const)
        let k := i.succAbove j
        refine Integrable.of_bound (hIRm.pow_const 2).aestronglyMeasurable
          ((20 + |meanH K k| + 2 * |covHY K k i / varY K i|) ^ 2) (hae_Q.mono fun y hy => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have hs := sliceTestVec_coord_abs_le (sliceInCube_isClosed hKcl i (y i)).measurableSet
          (sliceInCube_subset_cube hsub i (y i)) (M := 20) (by norm_num) testH_continuous
          (fun r _ => testH_abs_le r) j
        dsimp only [R_h]
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hs le_rfl)) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hcentered y hy i) (abs_nonneg _)
      simp_rw [hswap_i]
      calc
        _ ≤ ∑ i : Fin (d + 2), C_aff * Real.sqrt τ *
              (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) :=
          Finset.sum_le_sum fun i _ => hr.2.1 i
        _ = C_aff * Real.sqrt τ * ((∑ i : Fin (d + 2), Δ i) + offSq) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
        _ ≤ C_aff * Real.sqrt τ * (2 * H + offSq) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum_Δ le_rfl) (by positivity)
    -- Sum of `(covHY K (i.succAbove j) i)^2` over `i, j`:
    have hsum_covHY : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHY K (i.succAbove j) i) ^ 2) ≤
        (2 * C_aff + 2) * (H + offSq) := by
      rw [offdiag_sum_symm (fun a b => (covHY K a b) ^ 2)]
      have hrep : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
          (covHY K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) ≤
          C_aff * Real.sqrt τ * (H + offSq) := hr.2.2.2.1
      calc
        _ ≤ ∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
            (2 * (covHY K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2 +
             2 * (covY K i (i.succAbove j)) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          linarith only [sq_nonneg (covHY K i (i.succAbove j) - 2 * covY K i (i.succAbove j))]
        _ = 2 * (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
            (covHY K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) + 2 * offSq := by
          simp only [Finset.sum_add_distrib, offSq, centroidOffSq, Finset.mul_sum]
        _ ≤ (2 * C_aff + 2) * (H + offSq) := by
          linarith only [hrep.trans (mul_le_mul_of_nonneg_right hC_sqrt htotal), hH_nn]
    -- Identify the swapped `R_h` sum via `offdiag_sum_symm`!
    -- Extend the rows by zero so that the same estimate applies in both directions.
    let r : Fin (d + 2) → Fin (d + 2) → ℝ := fun i =>
      i.insertNth 0 (fun j => 16 * τ * |covHY K (i.succAbove j) i| +
        Real.sqrt (∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))))
    have hr_eq (i : Fin (d + 2)) (j : Fin (d + 1)) :
        r i (i.succAbove j) = 16 * τ * |covHY K (i.succAbove j) i| +
          Real.sqrt (∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))) := by
      simp only [r, Fin.insertNth_apply_succAbove]
    have hreg (i k : Fin (d + 2)) (hik : k ≠ i) :
        0 ≤ r i k ∧ |Ehk k i| ≤ 40 * Real.sqrt τ ∧ |Ehk k i| ≤ |meanH K k| + r i k := by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      rw [hr_eq, ← add_assoc]
      exact ⟨by positivity, (covHH_pair_and_ehk_bounds hG hKcl hKcv hsub hτ0 hτ1 hge i j).2⟩
    have hsum_r : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (r i (i.succAbove j)) ^ 2) ≤
        8 * (C_aff + 1) * (H + offSq) := by
      have hsmall : 256 * τ ^ 2 ≤ 1 := by linarith only [hτsq, hτ1]
      have hR := hsum_Rh.trans (mul_le_mul_of_nonneg_right hC_sqrt
        (show 0 ≤ 2 * H + offSq by positivity))
      calc
        _ ≤ ∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
            2 * ((covHY K (i.succAbove j) i) ^ 2 + ∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [hr_eq]
          refine add_sq_le.trans ?_
          rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
          linarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg (covHY K (i.succAbove j) i))]
        _ = 2 * ((∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHY K (i.succAbove j) i) ^ 2) +
            ∑ i : Fin (d + 2), ∑ j : Fin (d + 1), ∫ y, (R_h i (y i) j) ^ 2 ∂(law (unif K))) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 8 * (C_aff + 1) * (H + offSq) := by
          linarith only [hsum_covHY, hR, mul_nonneg hC_aff_pos.le hoff_nn, htotal]
    -- Pointwise bound on `(Ehk i k)^2 * (Ehk k i)^2` using BOTH regression bounds (zero `d`-dependent sums!):
    have hpt_ehk (i : Fin (d + 2)) (j : Fin (d + 1)) :
        let k := i.succAbove j
        (Ehk i k) ^ 2 * (Ehk k i) ^ 2 ≤
          3 * ((meanH K i) ^ 2 * (meanH K k) ^ 2) +
          4800 * τ * ((r k i) ^ 2 + (r i k) ^ 2) := by
      intro k
      obtain ⟨hr1, _, he1⟩ := hreg i k (i.succAbove_ne j)
      obtain ⟨hr2, hu, he2⟩ := hreg k i (i.succAbove_ne j).symm
      have hm : |meanH K k| ≤ 40 * Real.sqrt τ :=
        (hlaw.2.2.2.2.2.1 k).trans (mul_le_mul_of_nonneg_left hτsqrt (by norm_num))
      have hbound : |Ehk i k| * |Ehk k i| ≤ |meanH K i| * |meanH K k| +
          40 * Real.sqrt τ * r k i + 40 * Real.sqrt τ * r i k := by
        linarith only [mul_le_mul_of_nonneg_left he1 (abs_nonneg (Ehk i k)),
          mul_le_mul_of_nonneg_right he2 (abs_nonneg (meanH K k)),
          mul_le_mul_of_nonneg_right hm hr2, mul_le_mul_of_nonneg_right hu hr1]
      rw [← mul_pow, ← sq_abs, abs_mul]
      refine (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hbound 2).trans
        ((h3sq _ _ _).trans ?_)
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hτ0.le]
      exact le_of_eq (by ring)
    have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt_ehk i j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
    rw [offdiag_sum_symm (fun a b => (r a b) ^ 2)] at hsum_pt
    have herr := mul_le_mul_of_nonneg_left hsum_r hτ0.le
    have ht := mul_le_mul_of_nonneg_right hτsqrt
      (show 0 ≤ (C_aff + 1) * (H + offSq) by positivity)
    linarith only [hsum_pt, hsum_mm, herr, ht, htotal_sqrt,
      mul_nonneg (Real.sqrt_nonneg τ) hoff_nn, mul_nonneg hC_aff_pos.le htotal_sqrt]
  -- Step 4: Combine `(covHH K i k)^2 ≤ 3 * (8 * |Ehk i k| * |Ehk k i|)^2 + 3 * (|meanH K i| * |meanH K k|)^2 + 3 * (800 * 10^9)^2 * L_i * L_k`!
  unfold centroidTestOffSq
  have hpt_covHH : ∀ i : Fin (d + 2), ∀ j : Fin (d + 1),
      let k := i.succAbove j
      (covHH K i k) ^ 2 ≤
        192 * ((Ehk i k) ^ 2 * (Ehk k i) ^ 2) +
        3 * ((meanH K i) ^ 2 * (meanH K k) ^ 2) +
        (3 * (800 * (10 ^ 9 : ℝ)) ^ 2) * ((Δ i + τ * (covY K i k) ^ 2) * (Δ k + τ * (covY K i k) ^ 2)) := by
    intro i j k
    have hb : |covHH K i k| ≤ 8 * |Ehk i k| * |Ehk k i| + |meanH K i| * |meanH K k| +
        800 * (10 ^ 9 : ℝ) * Real.sqrt ((Δ i + τ * (covY K i k) ^ 2) *
          (Δ k + τ * (covY K i k) ^ 2)) :=
      (covHH_pair_and_ehk_bounds hG hKcl hKcv hsub hτ0 hτ1 hge i j).1
    have hLnn : 0 ≤ (Δ i + τ * (covY K i k) ^ 2) * (Δ k + τ * (covY K i k) ^ 2) :=
      mul_nonneg (add_nonneg (hΔ_nn i) (by positivity)) (add_nonneg (hΔ_nn k) (by positivity))
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ((h3sq _ _ _).trans ?_)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs, Real.sq_sqrt hLnn]
    exact le_of_eq (by ring)
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt_covHH i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  dsimp only [D]
  linarith only [hsum_all, hsum_Ehk_prod, hsum_mm, hsum_L, htotal_sqrt,
    mul_nonneg (Real.sqrt_nonneg τ) hoff_nn, mul_nonneg hC_aff_pos.le htotal_sqrt]

private lemma centroid_sqNorm_nonneg {n : ℕ} (x : Space n) :
    0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma centroid_offSq_nonneg {d : ℕ}
    (K : Set (Space (d + 2))) : 0 ≤ centroidOffSq K :=
  Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma centroid_trace_nonneg {n : ℕ} {B : ℝ}
    {K : Set (Space n)}
    (h : volFrac K * sqNorm (retainedCentroid K) ≤ correctedTrace B K) :
    0 ≤ correctedTrace B K :=
  (mul_nonneg (volFrac_nonneg K)
    (centroid_sqNorm_nonneg (retainedCentroid K))).trans h

private lemma centroid_covariance_comparison {d : ℕ}
    (K : Set (Space (d + 2))) :
    centroidOffSq K ≤
      2 * centroidTestOffSq K +
      2 * (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
        (covHH K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) := by
  unfold centroidOffSq centroidTestOffSq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg
    (2 * covHH K i (i.succAbove j) - covY K i (i.succAbove j))]

private lemma centroid_absorb_scalar {A D s H X Y R : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hs : 0 ≤ s)
    (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hsmall : s ≤ 1 / (4 * (A + D)))
    (hXcmp : X ≤ 2 * Y + 2 * R)
    (hY : Y ≤ D * s * (H + X))
    (hR : R ≤ A * s * (H + X)) :
    X ≤ 4 * (A + D) * s * H := by
  have hden : 0 < 4 * (A + D) := by positivity
  have h1 : s * (4 * (A + D)) ≤ 1 :=
    (le_div_iff₀ hden).mp hsmall
  have h2 : 2 * (A + D) * s ≤ 1 / 2 := by
    linarith
  have h3 : 2 * (A + D) * s * X ≤ 1 / 2 * X :=
    mul_le_mul_of_nonneg_right h2 hX
  have h4 : X ≤ 2 * (A + D) * s * (H + X) := by
    calc
      X ≤ 2 * Y + 2 * R := hXcmp
      _ ≤ 2 * (D * s * (H + X)) +
          2 * (A * s * (H + X)) := by linarith
      _ = 2 * (A + D) * s * (H + X) := by ring
  linarith

private lemma centroid_cost_small_trace {d : ℕ}
    {K : Set (Space (d + 2))} {A D τ B : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hτ : 0 < τ)
    (hH : 0 ≤ correctedTrace B K)
    (hsmall : Real.sqrt τ ≤ 1 / (4 * (A + D)))
    (hcost : centroidCost K ≤
      8 * centroidOffSq K + A * Real.sqrt τ * correctedTrace B K)
    (hrep : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
        (covHH K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) ≤
      A * Real.sqrt τ * (correctedTrace B K + centroidOffSq K))
    (hmixed : centroidTestOffSq K ≤
      D * Real.sqrt τ * (correctedTrace B K + centroidOffSq K)) :
    centroidCost K ≤
      (33 * A + 32 * D) * Real.sqrt τ * correctedTrace B K := by
  have hoff := centroid_absorb_scalar hA hD (Real.sqrt_nonneg τ) hH
    (centroid_offSq_nonneg K) hsmall
    (centroid_covariance_comparison K) hmixed hrep
  calc
    centroidCost K ≤
        8 * centroidOffSq K + A * Real.sqrt τ * correctedTrace B K :=
      hcost
    _ ≤ 8 * (4 * (A + D) * Real.sqrt τ * correctedTrace B K) +
        A * Real.sqrt τ * correctedTrace B K := by linarith
    _ = (33 * A + 32 * D) * Real.sqrt τ * correctedTrace B K := by
      ring

private lemma centroid_cost_large_trace {d : ℕ}
    {K : Set (Space (d + 2))} {τ B : ℝ}
    (hKcl : IsClosed K) (hsub : K ⊆ cube (d + 2))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1,
      1 - τ ≤ volFrac (sliceInCube K i t))
    (hp : 1 - τ ≤ volFrac K)
    (hm : sqNorm (retainedCentroid K) ≤ 2)
    (hlarge : Real.sqrt τ ≤ correctedTrace B K) :
    centroidCost K ≤ 16 * Real.sqrt τ * correctedTrace B K := by
  have hhalf : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1,
      (1 / 2 : ℝ) ≤ volFrac (sliceInCube K i t) :=
    fun i t ht => by linarith [hge i t ht]
  have hcost : centroidCost K ≤ 16 * missingFrac K :=
    efron_stein_centroid_bound hKcl hsub hhalf hm
  have ha : missingFrac K ≤ τ := by
    unfold missingFrac
    linarith
  have hprod := mul_le_mul_of_nonneg_left hlarge (Real.sqrt_nonneg τ)
  have hsq := Real.sq_sqrt hτ0.le
  calc
    centroidCost K ≤ 16 * missingFrac K := hcost
    _ ≤ 16 * τ := by linarith
    _ ≤ 16 * Real.sqrt τ * correctedTrace B K := by
      nlinarith

private lemma centroid_uniform_cost_of_mixed
    (hG : Inputs.Goel278G) (hmixed : centroidMixedEstimate) :
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ ≤ 1 / 10000 ∧
      ∀ {d : ℕ} {K : Set (Space (d + 2))},
        IsClosed K → Convex ℝ K → K ⊆ cube (d + 2) →
        ∀ {τ B : ℝ}, 0 < τ → τ ≤ δ → 200 ≤ B →
        (∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1,
          1 - τ ≤ volFrac (sliceInCube K i t)) →
        0 ≤ correctedTrace B K →
        centroidCost K ≤ L * Real.sqrt τ * correctedTrace B K := by
  obtain ⟨A, hA, haff⟩ := affine_regression_and_replacement hG
  obtain ⟨D, hD, hmix⟩ := hmixed
  let L := 16 + 33 * A + 32 * D
  let z := 1 / (4 * (A + D))
  let δ : ℝ := min (1 / 10000) (z ^ 2)
  have hz : 0 < z := by unfold z; positivity
  have hL : 0 < L := by unfold L; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨L, δ, hL, hδ, min_le_left _ _, ?_⟩
  intro d K hKcl hKcv hsub τ B hτ0 hτδ hB hge hH
  have hτ1 : τ ≤ 1 / 10000 :=
    hτδ.trans (min_le_left _ _)
  have hτz : τ ≤ z ^ 2 :=
    hτδ.trans (min_le_right _ _)
  have hs : Real.sqrt τ ≤ z := by
    have h1 := Real.sqrt_le_sqrt hτz
    rwa [Real.sqrt_sq hz.le] at h1
  have hc := marginal_curvature_estimates
    hKcl hKcv hsub hτ0 hτ1 hB hge
  have hprod : 0 ≤ Real.sqrt τ * correctedTrace B K :=
    mul_nonneg (Real.sqrt_nonneg τ) hH
  rcases le_total (correctedTrace B K) (Real.sqrt τ) with hsmall | hlarge
  · have hr := haff hKcl hKcv hsub hτ0 hτ1 hB hge
    have hcost : centroidCost K ≤
        8 * centroidOffSq K + A * Real.sqrt τ * correctedTrace B K :=
      hr.2.2.1
    have hrep : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
        (covHH K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) ≤
        A * Real.sqrt τ * (correctedTrace B K + centroidOffSq K) :=
      hr.2.2.2.2
    have hm := hmix hKcl hKcv hsub hτ0 hτ1 hB hge hsmall
    have hbound := centroid_cost_small_trace
      hA hD hτ0 hH hs hcost hrep hm
    calc
      centroidCost K ≤
          (33 * A + 32 * D) * Real.sqrt τ * correctedTrace B K :=
        hbound
      _ ≤ L * Real.sqrt τ * correctedTrace B K := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by unfold L; linarith) hprod
  · have hbound := centroid_cost_large_trace hKcl hsub hτ0 hτ1 hge
      hc.1 hc.2.2.2.2.1 hlarge
    calc
      centroidCost K ≤ 16 * Real.sqrt τ * correctedTrace B K := hbound
      _ ≤ L * Real.sqrt τ * correctedTrace B K := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by unfold L; linarith) hprod

private lemma centroid_closure_slice_invariants {m : ℕ}
    {K : Set (Space (m + 1))} (hK : Convex ℝ K)
    (B : ℝ) (i : Fin (m + 1)) :
    ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      condMissingProb K i t = condMissingProb (closure K) i t ∧
      correctedTrace B (sliceInCube K i t) =
        correctedTrace B (sliceInCube (closure K) i t) := by
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      sliceInCube K i t =ᵐ[volume] sliceInCube (closure K) i t :=
    ae_restrict_of_ae (closure_slice_ae hK i)
  filter_upwards [hae] with t ht
  obtain ⟨hv, _, htr, hm⟩ := invariants_of_ae_eq ht
  constructor
  · rw [volFrac_sliceInCube_eq, volFrac_sliceInCube_eq] at hv
    linarith
  · unfold correctedTrace
    rw [hv, htr, hm]

private lemma centroid_closure_transfer {m : ℕ}
    {K : Set (Space (m + 1))} (hK : Convex ℝ K)
    (hsub : K ⊆ cube (m + 1)) (B τ : ℝ)
    (hae : ∀ i : Fin (m + 1),
      ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
        condMissingProb K i t ≤ τ) :
    (∀ i : Fin (m + 1),
      ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
        condMissingProb (closure K) i t ≤ τ) ∧
    correctedTrace B K = correctedTrace B (closure K) ∧
    sqNorm (retainedCentroid K) = sqNorm (retainedCentroid (closure K)) ∧
    (∑ i : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1,
      correctedTrace B (sliceInCube K i t)) / 2) =
    (∑ i : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1,
      correctedTrace B (sliceInCube (closure K) i t)) / 2) ∧
    (∑ i : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1,
      (condMissingProb K i t - missingFrac K) ^ 2) / 2) =
    (∑ i : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1,
      (condMissingProb (closure K) i t - missingFrac (closure K)) ^ 2) / 2) := by
  obtain ⟨_, _, _, hv, ha, htr, hm⟩ := closure_invariants hK hsub
  have hs := centroid_closure_slice_invariants hK B
  refine ⟨?_, ?_, congrArg sqNorm hm, ?_, ?_⟩
  · intro i
    filter_upwards [hae i, hs i] with t ht he
    exact he.1 ▸ ht
  · unfold correctedTrace
    rw [hv, htr, hm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact integral_congr_ae ((hs i).mono fun _ h => h.2)
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hs i] with t ht
    rw [ht.1, ha]

private lemma centroid_closed_conclusion {d : ℕ}
    {K : Set (Space (d + 2))} {B ε τ L : ℝ}
    (hKcl : IsClosed K) (hKcv : Convex ℝ K)
    (hsub : K ⊆ cube (d + 2))
    (hB : 200 ≤ B) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1,
      1 - τ ≤ volFrac (sliceInCube K i t))
    (hH : 0 ≤ correctedTrace B K)
    (hscale : B * L * Real.sqrt τ ≤ ε)
    (hcost : centroidCost K ≤ L * Real.sqrt τ * correctedTrace B K) :
    (∑ i : Fin (d + 2), (∫ t in Icc (-1 : ℝ) 1,
        correctedTrace B (sliceInCube K i t)) / 2) ≤
      (((d + 1 : ℕ) : ℝ) + ε) * correctedTrace B K ∧
    (∑ i : Fin (d + 2), (∫ t in Icc (-1 : ℝ) 1,
        (condMissingProb K i t - missingFrac K) ^ 2) / 2) ≤
      2600 * (τ * correctedTrace B K + sqNorm (retainedCentroid K)) := by
  have hc := marginal_curvature_estimates
    hKcl hKcv hsub hτ0 hτ1 hB hge
  refine ⟨?_, hc.2.2.2.2.2.2.2⟩
  rw [slice_correctedTrace_identity hKcl.measurableSet hsub B]
  change ((d + 1 : ℕ) : ℝ) * correctedTrace B K + B * centroidCost K ≤ _
  have hB0 : 0 ≤ B := by linarith
  have h1 := mul_le_mul_of_nonneg_left hcost hB0
  have h2 := mul_le_mul_of_nonneg_right hscale hH
  calc
    ((d + 1 : ℕ) : ℝ) * correctedTrace B K + B * centroidCost K
        ≤ ((d + 1 : ℕ) : ℝ) * correctedTrace B K +
          B * (L * Real.sqrt τ * correctedTrace B K) :=
      add_le_add_right h1 _
    _ = ((d + 1 : ℕ) : ℝ) * correctedTrace B K +
        B * L * Real.sqrt τ * correctedTrace B K := by ring
    _ ≤ ((d + 1 : ℕ) : ℝ) * correctedTrace B K +
        ε * correctedTrace B K := add_le_add_right h2 _
    _ = (((d + 1 : ℕ) : ℝ) + ε) * correctedTrace B K := by ring

private lemma centroid_zero_conclusion
    {K : Set (Space 1)} {B ε τ : ℝ}
    (hpart1 : ∀ (S : Set (Space 1)), Convex ℝ S → S ⊆ cube 1 →
      volFrac S * sqNorm (retainedCentroid S) ≤ correctedTrace B S)
    (hK : Convex ℝ K) (hsub : K ⊆ cube 1)
    (hε : 0 < ε) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hae : ∀ i : Fin 1, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      condMissingProb K i t ≤ τ) :
    (∑ i : Fin 1, (∫ t in Icc (-1 : ℝ) 1,
        correctedTrace B (sliceInCube K i t)) / 2) ≤
      ((0 : ℕ) + ε) * correctedTrace B K ∧
    (∑ i : Fin 1, (∫ t in Icc (-1 : ℝ) 1,
        (condMissingProb K i t - missingFrac K) ^ 2) / 2) ≤
      2600 * (τ * correctedTrace B K + sqNorm (retainedCentroid K)) := by
  obtain ⟨h1, h2⟩ :=
    lem_centroid_n_zero hpart1 hε hτ1 hK hsub hae
  have hH := centroid_trace_nonneg (hpart1 K hK hsub)
  refine ⟨h1, ?_⟩
  rw [h2]
  exact mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg hτ0.le hH) (centroid_sqNorm_nonneg _))

private lemma lem_centroid_of_mixed
    (hG : Inputs.Goel278G) (hmixed : centroidMixedEstimate) :
    ∃ B₀ C : ℝ, 0 < B₀ ∧ 0 < C ∧
      ∀ (B : ℝ), B₀ ≤ B →
        (∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
          volFrac K * sqNorm (retainedCentroid K) ≤ correctedTrace B K) ∧
        (∀ (ε : ℝ), 0 < ε → ∃ τ₀ : ℝ, 0 < τ₀ ∧
          ∀ (n : ℕ) (K : Set (Space (n + 1))), Convex ℝ K → K ⊆ cube (n + 1) →
          ∀ (τ : ℝ), 0 < τ → τ ≤ τ₀ →
            (∀ i : Fin (n + 1), ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
              condMissingProb K i t ≤ τ) →
            (∑ i : Fin (n + 1), (∫ t in Icc (-1 : ℝ) 1,
                correctedTrace B (sliceInCube K i t)) / 2) ≤
              ((n : ℝ) + ε) * correctedTrace B K ∧
            (∑ i : Fin (n + 1), (∫ t in Icc (-1 : ℝ) 1,
                (condMissingProb K i t - missingFrac K) ^ 2) / 2) ≤
              C * (τ * correctedTrace B K + sqNorm (retainedCentroid K))) := by
  obtain ⟨B₁, hB₁, hp⟩ := lem_part1
  obtain ⟨L, δ, hL, hδ, hδ1, hcost⟩ :=
    centroid_uniform_cost_of_mixed hG hmixed
  refine ⟨max B₁ 200, 2600, lt_of_lt_of_le hB₁ (le_max_left _ _),
    by norm_num, ?_⟩
  intro B hB
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hB2 : 200 ≤ B := (le_max_right _ _).trans hB
  have hB0 : 0 < B := by linarith
  refine ⟨hp B hB1, ?_⟩
  intro ε hε
  let z := ε / (B * L)
  have hz : 0 < z := by unfold z; positivity
  refine ⟨min δ (z ^ 2), lt_min hδ (by positivity), ?_⟩
  intro n K hK hsub τ hτ0 hτle hae
  have hτδ : τ ≤ δ := hτle.trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 / 10000 := hτδ.trans hδ1
  have hτz : τ ≤ z ^ 2 := hτle.trans (min_le_right _ _)
  have hs : Real.sqrt τ ≤ z := by
    have h1 := Real.sqrt_le_sqrt hτz
    rwa [Real.sqrt_sq hz.le] at h1
  have hscale : B * L * Real.sqrt τ ≤ ε := by
    have h1 : Real.sqrt τ * (B * L) ≤ ε :=
      (le_div_iff₀ (mul_pos hB0 hL)).mp hs
    linarith
  cases n with
  | zero =>
    exact centroid_zero_conclusion
      (hp B hB1 1 (by norm_num)) hK hsub hε hτ0 (by linarith) hae
  | succ d =>
    obtain ⟨hcl, hcv, hcs, _, _, _, _⟩ := closure_invariants hK hsub
    obtain ⟨haec, htrace, hnorm, hsum, hvar⟩ :=
      centroid_closure_transfer hK hsub B τ hae
    have hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1,
        1 - τ ≤ volFrac (sliceInCube (closure K) i t) :=
      fun i => retainedSlice_ge_of_ae hcl.measurableSet hcv hcs i
        (by linarith) (haec i)
    have hH : 0 ≤ correctedTrace B (closure K) :=
      centroid_trace_nonneg
        (hp B hB1 (d + 2) (by omega) (closure K) hcv hcs)
    have hc := hcost hcl hcv hcs hτ0 hτδ hB2 hge hH
    rw [hsum, hvar, htrace, hnorm]
    exact centroid_closed_conclusion
      hcl hcv hcs hB2 hτ0 hτ1 hge hH hscale hc



theorem lem_centroid (hG : Inputs.Goel278G) :
    ∃ B₀ C : ℝ, 0 < B₀ ∧ 0 < C ∧
      ∀ (B : ℝ), B₀ ≤ B →
        (∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
          volFrac K * sqNorm (retainedCentroid K) ≤ correctedTrace B K) ∧
        (∀ (ε : ℝ), 0 < ε → ∃ τ₀ : ℝ, 0 < τ₀ ∧
          ∀ (n : ℕ) (K : Set (Space (n + 1))), Convex ℝ K → K ⊆ cube (n + 1) →
          ∀ (τ : ℝ), 0 < τ → τ ≤ τ₀ →
            (∀ i : Fin (n + 1), ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
              condMissingProb K i t ≤ τ) →
            (∑ i : Fin (n + 1), (∫ t in Icc (-1 : ℝ) 1,
                correctedTrace B (sliceInCube K i t)) / 2) ≤
              ((n : ℝ) + ε) * correctedTrace B K ∧
            (∑ i : Fin (n + 1), (∫ t in Icc (-1 : ℝ) 1,
                (condMissingProb K i t - missingFrac K) ^ 2) / 2) ≤
              C * (τ * correctedTrace B K + sqNorm (retainedCentroid K))) :=
  lem_centroid_of_mixed hG (centroidMixedEstimate_proved hG)

end CubeTV.Proofs.CentroidMove
