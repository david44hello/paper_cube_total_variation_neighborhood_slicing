-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Defs.Basic
public import CubeTV.Defs.Witnesses

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV

variable {n : ℕ}

/-- Every convex body has strictly positive finite Lebesgue volume. -/
theorem ConvexBody.vol_pos {K : Set (Space n)} (hK : ConvexBody K) : 0 < vol K := by
  have hpos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hK.interiorNonempty).trans_le (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' hK.compact.measure_lt_top.ne

theorem SymmBody.vol_pos {K : Set (Space n)} (hK : SymmBody K) : 0 < vol K :=
  hK.toConvexBody.vol_pos

/-- Uniform probability density on an origin-symmetric convex body is an `EvenLogConcave` density. -/
theorem SymmBody.evenLogConcave {K : Set (Space n)} (hK : SymmBody K) :
    EvenLogConcave (unif K) := by
  have hvol : 0 < vol K := hK.vol_pos
  have hnonneg : ∀ x, 0 ≤ unif K x := fun x => by
    by_cases hx : x ∈ K <;> simp [unif, hx, hvol.le]
  refine
    { nonneg := hnonneg
      even := fun x => by
        have hmem : -x ∈ K ↔ x ∈ K :=
          ⟨fun h => by simpa using hK.symm (-x) h, hK.symm x⟩
        by_cases hx : x ∈ K
        · simp [unif, hx, hmem.mpr hx]
        · simp [unif, hx, mt hmem.mp hx]
      measurable := measurable_const.indicator hK.compact.isClosed.measurableSet
      concave := by
        intro x y t ht0 ht1
        have ht1' : 0 < 1 - t := sub_pos.mpr ht1
        by_cases hx : x ∈ K
        · by_cases hy : y ∈ K
          · have hxy : (1 - t) • x + t • y ∈ K :=
              hK.convex hx hy ht1'.le ht0.le (sub_add_cancel 1 t)
            refine le_of_eq ?_
            rw [show unif K x = (vol K)⁻¹ by simp [unif, hx],
              show unif K y = (vol K)⁻¹ by simp [unif, hy],
              show unif K ((1 - t) • x + t • y) = (vol K)⁻¹ by simp [unif, hxy],
              ← Real.rpow_add (inv_pos.mpr hvol), sub_add_cancel, Real.rpow_one]
          · rw [show unif K y = 0 by simp [unif, hy], Real.zero_rpow ht0.ne', mul_zero]
            exact hnonneg _
        · rw [show unif K x = 0 by simp [unif, hx], Real.zero_rpow ht1'.ne', zero_mul]
          exact hnonneg _
      mass := by
        change (∫ x, K.indicator (fun _ => (vol K)⁻¹) x) = 1
        rw [integral_indicator hK.compact.isClosed.measurableSet, setIntegral_const, smul_eq_mul]
        exact mul_inv_cancel₀ hvol.ne' }

/-- Differential entropy of the uniform law on a convex body `K` is `log |K|`. -/
theorem ConvexBody.entropy_unif {K : Set (Space n)} (hK : ConvexBody K) :
    entropy (unif K) = Real.log (vol K) := by
  have hfun : ∀ x, unif K x * Real.log (unif K x) =
      K.indicator (fun _ => (vol K)⁻¹ * Real.log (vol K)⁻¹) x := fun x => by
    by_cases hx : x ∈ K <;> simp [unif, hx]
  rw [entropy]
  simp_rw [hfun]
  rw [integral_indicator hK.compact.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
    ← mul_assoc]
  change -(vol K * (vol K)⁻¹ * Real.log (vol K)⁻¹) = Real.log (vol K)
  rw [mul_inv_cancel₀ hK.vol_pos.ne', one_mul, Real.log_inv, neg_neg]

/-- Overlap formula: `TV(U_K, U_P) = 1 - |K ∩ P| / max(|K|, |P|)` for convex bodies `K, P`. -/
theorem tv_unif_overlap {K P : Set (Space n)} (hK : ConvexBody K) (hP : ConvexBody P) :
    tv (unif K) (unif P) = 1 - vol (K ∩ P) / max (vol K) (vol P) := by
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hPm : MeasurableSet P := hP.compact.isClosed.measurableSet
  have hKfin : volume K < ∞ := hK.compact.measure_lt_top
  have hPfin : volume P < ∞ := hP.compact.measure_lt_top
  have hKPfin : volume (K ∩ P) < ∞ := (measure_mono inter_subset_left).trans_lt hKfin
  have hKpos : 0 < vol K := hK.vol_pos
  have hPpos : 0 < vol P := hP.vol_pos
  have habs : ∀ x, |unif K x - unif P x| = unif K x + unif P x - 2 * min (unif K x) (unif P x) := by
    intro x
    rcases le_total (unif K x) (unif P x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  let g : Space n → ℝ := (K ∩ P).indicator (fun _ => (max (vol K) (vol P))⁻¹)
  have hmin : ∀ x, min (unif K x) (unif P x) = g x := by
    intro x
    by_cases hxK : x ∈ K <;> by_cases hxP : x ∈ P
    · have hxKP : x ∈ K ∩ P := ⟨hxK, hxP⟩
      have hval : min (vol K)⁻¹ (vol P)⁻¹ = (max (vol K) (vol P))⁻¹ := by
        rcases le_total (vol K) (vol P) with h | h
        · rw [max_eq_right h, min_eq_right (inv_anti₀ hKpos h)]
        · rw [max_eq_left h, min_eq_left (inv_anti₀ hPpos h)]
      simpa [g, unif, hxK, hxP, hxKP] using hval
    · have hxKP : x ∉ K ∩ P := fun hx => hxP hx.2
      simpa [g, unif, hxK, hxP, hxKP] using min_eq_right (inv_nonneg.mpr hKpos.le)
    · have hxKP : x ∉ K ∩ P := fun hx => hxK hx.1
      simpa [g, unif, hxK, hxP, hxKP] using min_eq_left (inv_nonneg.mpr hPpos.le)
    · have hxKP : x ∉ K ∩ P := fun hx => hxK hx.1
      simp [g, unif, hxK, hxP, hxKP]
  have hint_ind : ∀ (s : Set (Space n)), MeasurableSet s → volume s < ∞ → ∀ c : ℝ,
      Integrable (s.indicator fun _ => c) volume := by
    intro s hs hfin c
    rw [integrable_indicator_iff hs]
    have : IsFiniteMeasure (volume.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact integrable_const c
  have hK_int : Integrable (unif K) volume := hint_ind K hKm hKfin (vol K)⁻¹
  have hP_int : Integrable (unif P) volume := hint_ind P hPm hPfin (vol P)⁻¹
  have hg_int : Integrable g volume := hint_ind (K ∩ P) (hKm.inter hPm) hKPfin (max (vol K) (vol P))⁻¹
  have hK_val : (∫ x, unif K x) = 1 := by
    rw [unif, integral_indicator hKm, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hKpos.ne'
  have hP_val : (∫ x, unif P x) = 1 := by
    rw [unif, integral_indicator hPm, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hPpos.ne'
  have hg_val : (∫ x, g x) = vol (K ∩ P) / max (vol K) (vol P) := by
    change (∫ x, (K ∩ P).indicator (fun _ => (max (vol K) (vol P))⁻¹) x) =
      vol (K ∩ P) / max (vol K) (vol P)
    rw [integral_indicator (hKm.inter hPm), setIntegral_const, smul_eq_mul, div_eq_mul_inv]
    rfl
  have hfun : (fun x => |unif K x - unif P x|) = fun x => (unif K x + unif P x) - 2 * g x := by
    funext x; rw [habs x, hmin x]
  have hadd_int : Integrable (fun x => unif K x + unif P x) volume := hK_int.add hP_int
  have hmul_int : Integrable (fun x => 2 * g x) volume := hg_int.const_mul 2
  rw [tv, hfun, integral_sub hadd_int hmul_int,
    integral_add hK_int hP_int, integral_const_mul, hK_val, hP_val, hg_val]
  ring

/-- `cubeProb n` is a probability measure on `Space n`. -/
instance cubeProb_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (cubeProb n) := by
  constructor
  rw [cubeProb, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hvol : volume (cube n) = (2 : ℝ≥0∞) ^ n := by
    have h := Witnesses.vol_cube n
    have hfin : volume (cube n) ≠ ∞ := (Witnesses.cube_symmBody n).compact.measure_lt_top.ne
    have h2 : ((2 : ℝ≥0∞) ^ n).toReal = (2 : ℝ) ^ n := by
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    exact (ENNReal.toReal_eq_toReal_iff' hfin (by simp)).mp (h.trans h2.symm)
  rw [hvol, ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- Equivalence of `tvMeas (law f) (law g)` and `tv f g` for nonnegative integrable
probability densities `f, g` (Scheffé's identity). -/
theorem tvMeas_law_eq_tv {f g : Density n}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : Measurable f) (hgm : Measurable g)
    (hfi : Integrable f) (hgi : Integrable g)
    (hfm1 : (∫ x, f x) = 1) (hgm1 : (∫ x, g x) = 1) :
    tvMeas (law f) (law g) = tv f g := by
  have hreal : ∀ (h : Density n), (∀ x, 0 ≤ h x) → Measurable h → Integrable h →
      ∀ A : Set (Space n), MeasurableSet A →
        (law h).real A = ∫ x in A, h x := by
    intro h hh0 hhm hhi A hA
    rw [Measure.real, law, withDensity_apply _ hA]
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh0)
      hhm.aestronglyMeasurable.restrict).symm
  have hdiff_int : Integrable (fun x => f x - g x) := hfi.sub hgi
  have hdiff_zero : (∫ x, f x - g x) = 0 := by
    rw [integral_sub hfi hgi, hfm1, hgm1, sub_self]
  have hA_bound : ∀ A : Set (Space n), MeasurableSet A →
      |(law f).real A - (law g).real A| ≤ tv f g := by
    intro A hA
    rw [hreal f hf0 hfm hfi A hA, hreal g hg0 hgm hgi A hA,
      ← integral_sub hfi.integrableOn hgi.integrableOn]
    have hcompl : (∫ x in Aᶜ, f x - g x) = -(∫ x in A, f x - g x) := by
      have hadd := integral_add_compl hA hdiff_int
      linarith
    have h1 : |∫ x in A, f x - g x| ≤ ∫ x in A, |f x - g x| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - g x)
    have h2 : |∫ x in A, f x - g x| ≤ ∫ x in Aᶜ, |f x - g x| := by
      rw [← abs_neg, ← hcompl]
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - g x)
    have hsum : (∫ x in A, |f x - g x|) + (∫ x in Aᶜ, |f x - g x|) = ∫ x, |f x - g x| :=
      integral_add_compl hA hdiff_int.abs
    rw [tv]
    linarith
  have hB : MeasurableSet {x | g x ≤ f x} := measurableSet_le hgm hfm
  have hB_att : |(law f).real {x | g x ≤ f x} - (law g).real {x | g x ≤ f x}| = tv f g := by
    set B := {x | g x ≤ f x}
    rw [hreal f hf0 hfm hfi B hB, hreal g hg0 hgm hgi B hB,
      ← integral_sub hfi.integrableOn hgi.integrableOn]
    have hpos : ∫ x in B, |f x - g x| = ∫ x in B, f x - g x :=
      setIntegral_congr_fun hB fun x hx => abs_of_nonneg (sub_nonneg.mpr hx)
    have hneg : ∫ x in Bᶜ, |f x - g x| = -(∫ x in Bᶜ, f x - g x) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun hB.compl fun x hx => by
        have hlt : f x < g x := not_le.mp hx
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have hcompl : (∫ x in Bᶜ, f x - g x) = -(∫ x in B, f x - g x) := by
      have hadd := integral_add_compl hB hdiff_int
      linarith
    have hsum : (∫ x in B, |f x - g x|) + (∫ x in Bᶜ, |f x - g x|) = ∫ x, |f x - g x| :=
      integral_add_compl hB hdiff_int.abs
    have hnn : 0 ≤ ∫ x in B, f x - g x :=
      setIntegral_nonneg hB fun x hx => sub_nonneg.mpr hx
    rw [abs_of_nonneg hnn, tv]
    linarith
  rw [tvMeas]
  have htv_nn : 0 ≤ tv f g := by
    unfold tv
    exact div_nonneg (integral_nonneg fun x => abs_nonneg (f x - g x)) (by norm_num)
  apply le_antisymm
  · refine ciSup_le fun A => ?_
    by_cases hA : MeasurableSet A
    · rw [ciSup_pos hA]; exact hA_bound A hA
    · rw [ciSup_neg hA, Real.sSup_empty]; exact htv_nn
  · rw [← hB_att]
    have hbdd : BddAbove (Set.range fun A : Set (Space n) =>
        ⨆ (_ : MeasurableSet A), |(law f).real A - (law g).real A|) := by
      refine ⟨tv f g, ?_⟩
      rintro _ ⟨A, rfl⟩
      dsimp only
      by_cases hA : MeasurableSet A
      · rw [ciSup_pos hA]; exact hA_bound A hA
      · rw [ciSup_neg hA, Real.sSup_empty]; exact htv_nn
    exact le_trans (by rw [ciSup_pos hB]) (le_ciSup hbdd {x | g x ≤ f x})

/-- The missing trace equals `p * (n - 3 * meanSqRadius K)` for convex bodies `K ⊆ Q_n`. -/
theorem missingTrace_eq_volFrac_mul {K : Set (Space n)} (hK : ConvexBody K) (hsub : K ⊆ cube n) :
    missingTrace K = volFrac K * ((n : ℝ) - 3 * meanSqRadius K) := by
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hQm : MeasurableSet (cube n) := (Witnesses.cube_symmBody n).compact.isClosed.measurableSet
  have hvolQ : vol (cube n) = (2 : ℝ) ^ n := Witnesses.vol_cube n
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hKpos : 0 < vol K := hK.vol_pos
  have hint_score : ∀ i : Fin n, Integrable (coordScore i) (cubeProb n) := by
    intro i
    have hcont : Continuous (coordScore i) :=
      (continuous_const.mul ((continuous_apply i).pow 2)).sub continuous_const
    have h1 : IntegrableOn (coordScore i) (cube n) volume :=
      hcont.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact
    rw [cubeProb]
    exact h1.smul_measure (by simp)
  have hint_cube : ∀ i : Fin n, (∫ x, coordScore i x ∂(cubeProb n)) = 0 := by
    intro i
    rw [cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, smul_eq_mul]
    suffices h0 : (∫ x in cube n, coordScore i x) = 0 by rw [h0, mul_zero]
    rw [Witnesses.cube_eq_pi]
    have hfun : ∀ x : Space n, (Set.univ.pi fun _ : Fin n => Icc (-1 : ℝ) 1).indicator
        (coordScore i) x = 3 * (∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) -
        (∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) := by
      intro x
      by_cases hx : x ∈ Set.univ.pi fun _ : Fin n => Icc (-1 : ℝ) 1
      · have hxk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) = 1 :=
          fun k => indicator_of_mem (hx k (mem_univ k)) _
        simp only [indicator_of_mem hx, coordScore, hxk, mul_one, Finset.prod_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.prod_const_one]
      · rw [indicator_of_notMem hx]
        have hx' : ∃ k, x k ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; exact hx fun k _ => by_contra fun hk => hall ⟨k, hk⟩
        obtain ⟨k, hk⟩ := hx'
        have h1 : (∏ j : Fin n, (if j = i then (x j) ^ 2 else 1) *
            (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
        have h2 : (∏ j : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
        rw [h1, h2]; ring
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
    simp_rw [hfun]
    have hI1 : (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 2 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc]
      norm_num
    have hI2 : (∫ t : ℝ, t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 2 / 3 := by
      have heq : (fun t : ℝ => t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
          (Icc (-1 : ℝ) 1).indicator (fun t : ℝ => t ^ 2) := by
        ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
      norm_num
    have hint1 : Integrable (fun x : Space n =>
        ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) := by
      have hcont : Continuous (fun x : Space n => ∏ k : Fin n, if k = i then (x k) ^ 2 else 1) := by
        have hsimp : (fun x : Space n => ∏ k : Fin n, if k = i then (x k) ^ 2 else 1) =
            fun x => (x i) ^ 2 := by
          ext x; simp [Finset.prod_ite_eq']
        rw [hsimp]; fun_prop
      have heq : (fun x : Space n => ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) =
          (cube n).indicator (fun x => ∏ k : Fin n, if k = i then (x k) ^ 2 else 1) := by
        ext x
        by_cases hx : x ∈ cube n
        · have hx' := (Witnesses.cube_eq_pi n ▸ hx)
          have hxk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) = 1 :=
            fun k => indicator_of_mem (hx' k (mem_univ k)) _
          simp [hx, hxk]
        · rw [indicator_of_notMem hx]
          have hx' : ∃ k, x k ∉ Icc (-1 : ℝ) 1 := by
            by_contra hall
            exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => by_contra fun hk => hall ⟨k, hk⟩)
          obtain ⟨k, hk⟩ := hx'
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      rw [heq, integrable_indicator_iff hQm]
      exact hcont.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact
    have hint2 : Integrable (fun x : Space n =>
        ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) := by
      have heq : (fun x : Space n =>
          ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) =
          (cube n).indicator (fun _ => (1 : ℝ)) := by
        ext x
        by_cases hx : x ∈ cube n
        · have hx' := (Witnesses.cube_eq_pi n ▸ hx)
          have hxk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) = 1 :=
            fun k => indicator_of_mem (hx' k (mem_univ k)) _
          simp [hx, hxk]
        · rw [indicator_of_notMem hx]
          have hx' : ∃ k, x k ∉ Icc (-1 : ℝ) 1 := by
            by_contra hall
            exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => by_contra fun hk => hall ⟨k, hk⟩)
          obtain ⟨k, hk⟩ := hx'
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      rw [heq, integrable_indicator_iff hQm]
      exact continuousOn_const.integrableOn_compact (Witnesses.cube_symmBody n).compact
    have hpi1 : (∫ x : Space n, ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) *
        (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) =
        ∏ k : Fin n, ∫ t : ℝ, (if k = i then t ^ 2 else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t :=
      MeasureTheory.integral_fintype_prod_eq_prod
        (fun k t => (if k = i then t ^ 2 else 1) * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t)
    have hpi2 : (∫ x : Space n, ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) =
        ∏ _k : Fin n, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t :=
      MeasureTheory.integral_fintype_prod_eq_prod
        (fun _ t => (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t)
    rw [integral_sub (hint1.const_mul 3) hint2, integral_const_mul, hpi1, hpi2]
    have hprod2 : (∏ _k : Fin n, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
        (2 : ℝ) ^ n := by
      simp [hI1]
    have hprod1 : (∏ k : Fin n, ∫ t : ℝ, (if k = i then t ^ 2 else 1) *
        (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = (2 : ℝ) ^ n / 3 := by
      have hterm : ∀ k : Fin n, (∫ t : ℝ, (if k = i then t ^ 2 else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
          (if k = i then (1 / 3 : ℝ) else 1) * 2 := by
        intro k
        by_cases hk : k = i
        · subst hk; simp [hI2]; ring
        · simp [hk, hI1]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      simp [div_eq_mul_inv, mul_comm]
    rw [hprod1, hprod2]; ring
  have hcoord : ∀ i : Fin n, missingTraceCoord K i =
      -(∫ x in K, coordScore i x) / (2 : ℝ) ^ n := by
    intro i
    rw [missingTraceCoord]
    have hadd : (∫ x, K.indicator (coordScore i) x ∂(cubeProb n)) +
        (∫ x, Kᶜ.indicator (coordScore i) x ∂(cubeProb n)) =
        ∫ x, coordScore i x ∂(cubeProb n) := by
      rw [← integral_add ((hint_score i).indicator hKm) ((hint_score i).indicator hKm.compl)]
      congr 1; ext x; by_cases hx : x ∈ K <;> simp [hx]
    have hK_eq : (∫ x, K.indicator (coordScore i) x ∂(cubeProb n)) =
        (∫ x in K, coordScore i x) / (2 : ℝ) ^ n := by
      rw [integral_indicator hKm, cubeProb, Measure.restrict_smul, Measure.restrict_restrict hKm,
        inter_eq_left.mpr hsub, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [neg_div]
    linarith [hint_cube i]
  rw [missingTrace]
  simp_rw [hcoord]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hintK : ∀ i : Fin n, IntegrableOn (coordScore i) K volume := fun i =>
    ((continuous_const.mul ((continuous_apply i).pow 2)).sub continuous_const).continuousOn.integrableOn_compact
      hK.compact
  have hsum_int : (∑ i : Fin n, ∫ x in K, coordScore i x) =
      3 * (∫ x in K, sqNorm x) - (n : ℝ) * vol K := by
    have hfinset : ∀ (s : Finset (Fin n)),
        IntegrableOn (fun x => ∑ i ∈ s, coordScore i x) K volume ∧
        (∑ i ∈ s, ∫ x in K, coordScore i x) = ∫ x in K, ∑ i ∈ s, coordScore i x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        refine ⟨?_, ?_⟩
        · have h := (hintK a).add ih.1
          refine h.congr_fun (fun x _ => ?_) hKm
          simp [Finset.sum_insert ha]
        · rw [Finset.sum_insert ha, ih.2, ← integral_add (hintK a) ih.1]
          congr 1; ext x; rw [Finset.sum_insert ha]
    rw [(hfinset Finset.univ).2]
    have hfun : (fun x => ∑ i : Fin n, coordScore i x) = fun x => 3 * sqNorm x - (n : ℝ) := by
      ext x; simp [coordScore, sqNorm, Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [hfun]
    have hsq_cont : Continuous (sqNorm (n := n)) := by unfold sqNorm; fun_prop
    have hsq_int : IntegrableOn sqNorm K volume :=
      hsq_cont.continuousOn.integrableOn_compact hK.compact
    have h1_int : IntegrableOn (fun _ : Space n => (n : ℝ)) K volume :=
      continuousOn_const.integrableOn_compact hK.compact
    rw [integral_sub (hsq_int.const_mul 3) h1_int, integral_const_mul, setIntegral_const,
      smul_eq_mul]
    unfold vol; ring
  have hmean : meanSqRadius K = (∫ x in K, sqNorm x) / vol K := by
    rw [meanSqRadius]
    have hfun : (fun x => sqNorm x * unif K x) =
        K.indicator (fun x => sqNorm x * (vol K)⁻¹) := by
      ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
    rw [hfun, integral_indicator hKm, integral_mul_const, div_eq_mul_inv]
  rw [hsum_int, hmean, volFrac]
  field_simp [hKpos.ne', h2pos.ne']
  ring

end CubeTV
