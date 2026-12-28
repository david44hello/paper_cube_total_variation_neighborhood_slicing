-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.FaceStrips
public import CubeTV.Inputs.Published
public import CubeTV.Proofs.CentroidMoveAux

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeTV.Proofs.FaceStrips
open scoped ENNReal Topology
namespace CubeTV.Proofs.CentroidMove

/-! ### Module 5b: Affine Regressions and Test-Function Covariance Replacement -/

lemma continuous_sqNorm (k : ℕ) : Continuous (sqNorm : Space k → ℝ) := by
  unfold sqNorm; fun_prop

lemma ae_law_unif_mem {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S) :
    ∀ᵐ y ∂(law (unif S)), y ∈ S := by
  rw [ae_iff]; change (law (unif S)) Sᶜ = 0
  rw [law, withDensity_apply _ hSm.compl]
  have h0 : ∀ y ∈ Sᶜ, ENNReal.ofReal (unif S y) = 0 := fun y hy => by
    have hy' : y ∉ S := hy; simp [unif, hy']
  exact (setLIntegral_congr_fun hSm.compl h0).trans (by simp)

lemma isProbabilityMeasure_map_local {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

lemma measurable_retainedCentroid_slice_vec {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) :
    Measurable (fun t : ℝ => retainedCentroid (sliceInCube K i t)) :=
  Measurable.of_eval (measurable_retainedCentroid_slice hKm hsub i)

/-- Coordinatewise expectation of a 1D test function `g` under the uniform law on `S`. -/
def sliceTestVec {n : ℕ} (g : ℝ → ℝ) (S : Set (Space n)) : Space n :=
  fun j => ∫ y, g (y j) ∂(law (unif S))

lemma sliceTestVec_eq_cubeProb {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S)
    (hSsub : S ⊆ cube n) (g : ℝ → ℝ) (j : Fin n) :
    sliceTestVec g S j = (volFrac S)⁻¹ * ∫ y, S.indicator (fun z => g (z j)) y ∂(cubeProb n) := by
  by_cases hpos : 0 < volFrac S
  · exact integral_law_unif_eq_cubeProb hSm hSsub hpos (fun z => g (z j))
  · have h0 : volFrac S = 0 := le_antisymm (not_lt.mp hpos) (volFrac_nonneg S)
    have hv0 : vol S = 0 := by
      unfold volFrac at h0; exact (div_eq_zero_iff.mp h0).resolve_right (by positivity)
    have hunif0 : unif S = 0 := by ext x; by_cases hx : x ∈ S <;> simp [unif, hx, hv0]
    have hlaw0 : law (unif S) = 0 := by
      rw [law, hunif0]; simp
    simp [sliceTestVec, hlaw0, h0]

lemma sliceTestVec_id_eq_retainedCentroid {n : ℕ} {S : Set (Space n)}
    (hSm : MeasurableSet S) (hSsub : S ⊆ cube n) :
    sliceTestVec id S = retainedCentroid S := by
  ext j
  rw [sliceTestVec_eq_cubeProb hSm hSsub id j]
  unfold retainedCentroid
  by_cases h0 : volFrac S = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, id_eq, div_eq_inv_mul]

lemma sliceTestVec_id_eq_meanVec {n : ℕ} {S : Set (Space n)}
    (hSm : MeasurableSet S) (hSsub : S ⊆ cube n) (hpos : 0 < volFrac S) :
    sliceTestVec id S = meanVec (unif S) := by
  have hvpos : 0 < vol S := by
    unfold volFrac at hpos; have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact (div_pos_iff_of_pos_right this).mp hpos
  ext j
  simp only [sliceTestVec, id_eq, meanVec]
  have hum : Measurable (fun x : Space n => ENNReal.ofReal (unif S x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.indicator hSm)
  rw [law, integral_withDensity_eq_integral_toReal_smul hum (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; ext y; by_cases hy : y ∈ S
  · simp [unif, hy, ENNReal.toReal_ofReal (inv_nonneg.mpr hvpos.le), mul_comm]
  · simp [unif, hy]

lemma measurable_sliceTestVec {m : ℕ} {K : Set (Space (m + 1))} (hKm : MeasurableSet K)
    (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun t : ℝ => sliceTestVec g (sliceInCube K i t)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  refine Measurable.of_eval fun j => ?_
  have hfun : (fun t : ℝ => sliceTestVec g (sliceInCube K i t) j) =
      fun t => (volFrac (sliceInCube K i t))⁻¹ *
        ∫ y, (sliceInCube K i t).indicator (fun z => g (z j)) y ∂(cubeProb m) := by
    ext t
    have hSm : MeasurableSet (sliceInCube K i t) := by
      rw [sliceInCube_eq_piFinSuccAbove]
      exact (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hKm
    exact sliceTestVec_eq_cubeProb hSm (sliceInCube_subset_cube hsub i t) g j
  rw [hfun]
  refine (measurable_volFrac_slice hKm hsub i).inv.mul ?_
  have heq : (fun t : ℝ => ∫ y, (sliceInCube K i t).indicator (fun z : Space m => g (z j)) y ∂(cubeProb m)) =
      fun t => ((2 : ℝ) ^ m)⁻¹ * ∫ y : Space m, (Set.univ ×ˢ cube m).indicator
        (fun q : ℝ × Space m => K.indicator (fun x => g (x (i.succAbove j))) (e.symm q)) (t, y) := by
    ext t; unfold cubeProb
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet]
    congr 1; congr 1; funext y
    by_cases hy : y ∈ cube m
    · rw [indicator_of_mem hy]
      have hmem_prod : (t, y) ∈ Set.univ ×ˢ cube m := ⟨trivial, hy⟩
      rw [indicator_of_mem hmem_prod]
      change (sliceInCube K i t).indicator (fun z : Space m => g (z j)) y =
        K.indicator (fun x => g (x (i.succAbove j))) (i.insertNth t y)
      by_cases hK : i.insertNth t y ∈ K
      · have hmem : y ∈ sliceInCube K i t := hK
        rw [indicator_of_mem hmem, indicator_of_mem hK, Fin.insertNth_apply_succAbove]
      · have hmem : y ∉ sliceInCube K i t := hK
        rw [indicator_of_notMem hmem, indicator_of_notMem hK]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h : (t, y) ∈ Set.univ ×ˢ cube m => hy h.2)]
  rw [heq]
  have hm_prod : Measurable (fun q : ℝ × Space m => (Set.univ ×ˢ cube m).indicator
      (fun q => K.indicator (fun x : Space (m + 1) => g (x (i.succAbove j))) (e.symm q)) q) :=
    (((hg.measurable.comp (measurable_pi_apply _)).indicator hKm).comp e.symm.measurable).indicator
      (MeasurableSet.univ.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
  exact measurable_const.mul hm_prod.stronglyMeasurable.integral_prod_right'.measurable

lemma sliceTestVec_coord_abs_le {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S)
    (hSsub : S ⊆ cube n) {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : Continuous g)
    (hMg : ∀ t ∈ Icc (-1 : ℝ) 1, |g t| ≤ M) (j : Fin n) :
    |sliceTestVec g S j| ≤ M := by
  by_cases hpos : 0 < volFrac S
  · have := law_unif_isProbabilityMeasure hSm hSsub hpos
    have hae_Q : ∀ᵐ z ∂(law (unif S)), z ∈ cube n := (ae_law_unif_mem hSm).mono fun z hz => hSsub hz
    have hI : Integrable (fun z : Space n => g (z j)) (law (unif S)) :=
      Integrable.of_bound (hg.comp (continuous_apply j)).aestronglyMeasurable M
        (hae_Q.mono fun z hz => by
          rw [Real.norm_eq_abs]; exact hMg (z j) ((Witnesses.cube_eq_pi n ▸ hz) j (mem_univ j)))
    unfold sliceTestVec
    calc |∫ z, g (z j) ∂(law (unif S))|
        ≤ ∫ z, |g (z j)| ∂(law (unif S)) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := law (unif S)) (fun z => g (z j))
      _ ≤ ∫ _z, M ∂(law (unif S)) :=
          integral_mono_ae hI.abs (integrable_const M)
            (hae_Q.mono fun z hz => hMg (z j) ((Witnesses.cube_eq_pi n ▸ hz) j (mem_univ j)))
      _ = M := by simp
  · have h0 : volFrac S = 0 := le_antisymm (not_lt.mp hpos) (volFrac_nonneg S)
    rw [sliceTestVec_eq_cubeProb hSm hSsub g j, h0, inv_zero, zero_mul, abs_zero]
    exact hM

lemma integral_odd_coord_cubeProb {n : ℕ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_odd : ∀ t, g (-t) = -g t) (j : Fin n) :
    (∫ y, g (y j) ∂(cubeProb n)) = 0 := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    have hgi : Integrable (fun y : Space (m + 1) => g (y j)) (cubeProb (m + 1)) := by
      unfold cubeProb
      exact ((hg_cont.comp (continuous_apply j)).continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
    rw [cubeProb_fubini_slice j _ hgi]
    have hinner : ∀ t : ℝ, (∫ y, g (Fin.insertNth (α := fun _ => ℝ) j t y j) ∂(cubeProb m)) = g t := fun t => by
      have := cubeProb_isProbabilityMeasure m
      simp [Fin.insertNth_apply_same]
    simp_rw [hinner, integral_unifInterval_eq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hneg := intervalIntegral.integral_comp_neg g (a := (-1 : ℝ)) (b := 1)
    simp only [hg_odd, neg_neg, intervalIntegral.integral_neg] at hneg
    linarith

lemma sliceTestVec_sqNorm_le {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S)
    (hSsub : S ⊆ cube n) {τ M : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) (hM : 0 < M)
    (hge : 1 - τ ≤ volFrac S) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_odd : ∀ t, g (-t) = -g t)
    (hg_bd : ∀ t ∈ Icc (-1 : ℝ) 1, |g t| ≤ M) :
    sqNorm (sliceTestVec g S) ≤ 4 * M ^ 2 * τ := by
  have hpos : 0 < volFrac S := by linarith
  have := cubeProb_isProbabilityMeasure n
  let w : Fin n → ℝ := fun j => ∫ y, Sᶜ.indicator (fun z => g (z j)) y ∂(cubeProb n)
  have hcoord : ∀ j : Fin n, sliceTestVec g S j = -(volFrac S)⁻¹ * w j := by
    intro j
    rw [sliceTestVec_eq_cubeProb hSm hSsub g j]
    have hgi : Integrable (fun y : Space n => g (y j)) (cubeProb n) := by
      unfold cubeProb
      exact ((hg_cont.comp (continuous_apply j)).continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
    have hsplit : (fun y : Space n => g (y j)) =
        fun y => S.indicator (fun z => g (z j)) y + Sᶜ.indicator (fun z => g (z j)) y := by
      ext y; by_cases hy : y ∈ S <;> simp [hy]
    have h0 := integral_odd_coord_cubeProb hg_cont hg_odd j
    rw [hsplit, integral_add (hgi.indicator hSm) (hgi.indicator hSm.compl)] at h0
    have hneg : (∫ y, S.indicator (fun z => g (z j)) y ∂(cubeProb n)) = -w j := by linarith
    rw [hneg]; ring
  have hw_sq : sqNorm w ≤ M ^ 2 * τ := by
    set r := Real.sqrt (sqNorm w)
    have hnn : 0 ≤ sqNorm w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr2 : r ^ 2 = sqNorm w := Real.sq_sqrt hnn
    by_cases hr0 : r = 0
    · rw [← hr2, hr0]; norm_num; positivity
    have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let v : Fin n → ℝ := fun j => w j / r
    have hv1 : sqNorm v = 1 := by
      unfold sqNorm; simp only [v, div_pow, ← Finset.sum_div]
      change sqNorm w / r ^ 2 = 1
      rw [← hr2]; exact div_self (pow_ne_zero 2 hr_pos.ne')
    let Z : Space n → ℝ := fun y => ∑ j : Fin n, v j * g (y j)
    have hZ_cont : Continuous Z := by unfold Z; fun_prop
    have hZ_int : Integrable Z (cubeProb n) := by
      unfold cubeProb
      exact (hZ_cont.continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
    have hZ2_int : Integrable (fun y => (Z y) ^ 2) (cubeProb n) := by
      unfold cubeProb
      exact ((hZ_cont.pow 2).continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
    have h1Sc_int : Integrable (Sᶜ.indicator (fun _ : Space n => (1 : ℝ))) (cubeProb n) :=
      (integrable_const 1).indicator hSm.compl
    have hr_eq : r = ∫ y, Sᶜ.indicator Z y ∂(cubeProb n) := by
      have hrew : Sᶜ.indicator Z = fun y => ∑ j : Fin n, v j * Sᶜ.indicator (fun z => g (z j)) y := by
        ext y; by_cases hy : y ∈ Sᶜ <;> simp [Z, hy, Finset.mul_sum]
      have hgj_int : ∀ j : Fin n, Integrable (fun y : Space n => v j * Sᶜ.indicator (fun z => g (z j)) y) (cubeProb n) := by
        intro j
        have hgi : Integrable (fun y : Space n => g (y j)) (cubeProb n) := by
          unfold cubeProb
          exact ((hg_cont.comp (continuous_apply j)).continuousOn.integrableOn_compact
            (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
        exact (hgi.indicator hSm.compl).const_mul _
      rw [hrew, integral_finset_sum_local Finset.univ _ fun j _ => hgj_int j]
      simp_rw [integral_const_mul]
      change r = ∑ j : Fin n, (w j / r) * w j
      simp only [div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
      change r = sqNorm w / r
      rw [← hr2]; field_simp [hr_pos.ne']
    have h1Sc_val : (∫ y, Sᶜ.indicator (fun _ : Space n => (1 : ℝ)) y ∂(cubeProb n)) = 1 - volFrac S := by
      have h1 : (fun _ : Space n => (1 : ℝ)) =
          fun y => S.indicator (fun _ => (1 : ℝ)) y + Sᶜ.indicator (fun _ => (1 : ℝ)) y := by
        ext y; by_cases hy : y ∈ S <;> simp [hy]
      have htot : (∫ _y, (1 : ℝ) ∂(cubeProb n)) = 1 := by simp
      have hS_val : (∫ y, S.indicator (fun _ : Space n => (1 : ℝ)) y ∂(cubeProb n)) = volFrac S := by
        rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one]
        unfold Measure.real cubeProb volFrac vol
        rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
          inter_eq_left.mpr hSsub, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl
      rw [h1, integral_add ((integrable_const 1).indicator hSm) h1Sc_int, hS_val] at htot
      linarith
    have hEZ2_le : (∫ y, (Z y) ^ 2 ∂(cubeProb n)) ≤ M ^ 2 := by
      have hrew : (fun y : Space n => (Z y) ^ 2) =
          fun y => ∑ j : Fin n, ∑ k : Fin n, (v j * v k) * (g (y j) * g (y k)) := by
        ext y; simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have hjk_int : ∀ j k : Fin n, Integrable (fun y : Space n => (v j * v k) * (g (y j) * g (y k))) (cubeProb n) := by
        intro j k; unfold cubeProb
        exact ((((hg_cont.comp (continuous_apply j)).mul (hg_cont.comp (continuous_apply k))).continuousOn.integrableOn_compact
          (Witnesses.cube_symmBody n).compact).smul_measure (by simp)).const_mul _
      rw [hrew, integral_finset_sum_local Finset.univ _ fun j _ =>
        integrable_finset_sum_local Finset.univ _ fun k _ => hjk_int j k]
      have hpair : ∀ j k : Fin n, (∫ y, g (y j) * g (y k) ∂(cubeProb n)) ≤ if j = k then M ^ 2 else 0 := by
        intro j k
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]
          have hgi2 : Integrable (fun y : Space n => g (y j) * g (y j)) (cubeProb n) := by
            unfold cubeProb
            exact ((((hg_cont.comp (continuous_apply j)).mul (hg_cont.comp (continuous_apply j))).continuousOn.integrableOn_compact
              (Witnesses.cube_symmBody n).compact).smul_measure (by simp))
          calc (∫ y, g (y j) * g (y j) ∂(cubeProb n))
              ≤ ∫ _y, M ^ 2 ∂(cubeProb n) := integral_mono_ae hgi2 (integrable_const _)
                (ae_cubeProb_mem n |>.mono fun y hy => by
                  dsimp only; rw [← sq, ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (hg_bd (y j) ((Witnesses.cube_eq_pi n ▸ hy) j (mem_univ j))) 2)
            _ = M ^ 2 := by simp
        · simp only [hjk, ↓reduceIte]
          have h0 : (∫ y, g (y j) * g (y k) ∂(cubeProb n)) = 0 := by
            unfold cubeProb
            rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
              smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
            let f : Fin n → ℝ → ℝ := fun a t =>
              (Icc (-1 : ℝ) 1).indicator (fun s => (if a = j then g s else 1) * (if a = k then g s else 1)) t
            have hfun : (cube n).indicator (fun y : Space n => g (y j) * g (y k)) = fun y => ∏ a : Fin n, f a (y a) := by
              ext y; by_cases hy : y ∈ cube n
              · rw [indicator_of_mem hy]
                have h1 : (∏ a : Fin n, f a (y a)) = ∏ a : Fin n, (if a = j then g (y a) else 1) * (if a = k then g (y a) else 1) :=
                  Finset.prod_congr rfl fun a _ => by
                    dsimp only [f]; rw [indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hy) a (mem_univ a))]
                rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp
              · rw [indicator_of_notMem hy]
                have hex : ∃ a : Fin n, y a ∉ Icc (-1 : ℝ) 1 := by
                  by_contra hall; push Not at hall; exact hy (Witnesses.cube_eq_pi n ▸ fun a _ => hall a)
                obtain ⟨a, ha⟩ := hex
                exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [f, ha])).symm
            rw [hfun, show (volume : Measure (Space n)) = Measure.pi (fun _ => volume) from rfl,
              MeasureTheory.integral_fintype_prod_eq_prod]
            have hfj : (∫ t, f j t) = 0 := by
              dsimp only [f]; rw [integral_indicator measurableSet_Icc]
              have heq : (fun t : ℝ => (if j = j then g t else 1) * (if j = k then g t else 1)) = g := by
                ext t; simp [hjk]
              rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
              have hneg := intervalIntegral.integral_comp_neg g (a := (-1 : ℝ)) (b := 1)
              simp only [hg_odd, neg_neg, intervalIntegral.integral_neg] at hneg; linarith
            rw [Finset.prod_eq_zero (Finset.mem_univ j) hfj, mul_zero]
          exact h0.le
      have hinner_eq : ∀ j : Fin n, (∫ y, ∑ k : Fin n, (v j * v k) * (g (y j) * g (y k)) ∂(cubeProb n)) ≤
          (v j) ^ 2 * M ^ 2 := by
        intro j
        rw [integral_finset_sum_local Finset.univ _ fun k _ => hjk_int j k]
        simp_rw [integral_const_mul]
        have hsum_eq : (∑ k : Fin n, (v j * v k) * ∫ y, g (y j) * g (y k) ∂(cubeProb n)) =
            (v j) ^ 2 * ∫ y, g (y j) * g (y j) ∂(cubeProb n) := by
          rw [Finset.sum_eq_single j]
          · ring
          · intro k _ hkj
            have h0 : (∫ y, g (y j) * g (y k) ∂(cubeProb n)) = 0 := by
              have h1 := hpair j k; simp only [Ne.symm hkj, ↓reduceIte] at h1
              have h2 := hpair k j
              -- Actually let's just prove equality directly via Fubini or use the fact that both ≤ 0 for g and -g!
              -- Better: we already proved equality above! Let's apply it cleanly:
              unfold cubeProb
              rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
                smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
              let f : Fin n → ℝ → ℝ := fun a t =>
                (Icc (-1 : ℝ) 1).indicator (fun s => (if a = j then g s else 1) * (if a = k then g s else 1)) t
              have hfun : (cube n).indicator (fun y : Space n => g (y j) * g (y k)) = fun y => ∏ a : Fin n, f a (y a) := by
                ext y; by_cases hy : y ∈ cube n
                · rw [indicator_of_mem hy]
                  have h1' : (∏ a : Fin n, f a (y a)) = ∏ a : Fin n, (if a = j then g (y a) else 1) * (if a = k then g (y a) else 1) :=
                    Finset.prod_congr rfl fun a _ => by
                      dsimp only [f]; rw [indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hy) a (mem_univ a))]
                  rw [h1', Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp
                · rw [indicator_of_notMem hy]
                  have hex : ∃ a : Fin n, y a ∉ Icc (-1 : ℝ) 1 := by
                    by_contra hall; push Not at hall; exact hy (Witnesses.cube_eq_pi n ▸ fun a _ => hall a)
                  obtain ⟨a, ha⟩ := hex
                  exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [f, ha])).symm
              rw [hfun, show (volume : Measure (Space n)) = Measure.pi (fun _ => volume) from rfl,
                MeasureTheory.integral_fintype_prod_eq_prod]
              have hfj : (∫ t, f j t) = 0 := by
                dsimp only [f]; rw [integral_indicator measurableSet_Icc]
                have heq : (fun t : ℝ => (if j = j then g t else 1) * (if j = k then g t else 1)) = g := by
                  ext t; simp [Ne.symm hkj]
                rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
                have hneg := intervalIntegral.integral_comp_neg g (a := (-1 : ℝ)) (b := 1)
                simp only [hg_odd, neg_neg, intervalIntegral.integral_neg] at hneg; linarith
              rw [Finset.prod_eq_zero (Finset.mem_univ j) hfj, mul_zero]
            rw [h0, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hsum_eq]
        have hjj := hpair j j; simp only [↓reduceIte] at hjj
        exact mul_le_mul_of_nonneg_left hjj (sq_nonneg _)
      calc (∑ j : Fin n, ∫ y, ∑ k : Fin n, (v j * v k) * (g (y j) * g (y k)) ∂(cubeProb n))
          ≤ ∑ j : Fin n, (v j) ^ 2 * M ^ 2 := Finset.sum_le_sum fun j _ => hinner_eq j
        _ = sqNorm v * M ^ 2 := by rw [← Finset.sum_mul]; rfl
        _ = M ^ 2 := by rw [hv1, one_mul]
    -- AM-GM / Cauchy-Schwarz: for every α > 0, 2 * α * r ≤ α^2 * (1 - volFrac S) + M^2!
    have hcs : ∀ α : ℝ, 2 * α * r ≤ α ^ 2 * (1 - volFrac S) + M ^ 2 := by
      intro α
      have hle : (∫ y, (2 * α) * Sᶜ.indicator Z y ∂(cubeProb n)) ≤
          ∫ y, (α ^ 2 * Sᶜ.indicator (fun _ => (1 : ℝ)) y + (Z y) ^ 2) ∂(cubeProb n) := by
        refine integral_mono ((hZ_int.indicator hSm.compl).const_mul _) ((h1Sc_int.const_mul _).add hZ2_int) fun y => ?_
        by_cases hy : y ∈ Sᶜ
        · simp only [indicator_of_mem hy]; nlinarith [sq_nonneg (α - Z y)]
        · simp only [indicator_of_notMem hy, mul_zero, zero_add]; exact sq_nonneg _
      rw [integral_const_mul, ← hr_eq, integral_add (h1Sc_int.const_mul _) hZ2_int,
        integral_const_mul, h1Sc_val] at hle
      linarith [hEZ2_le]
    have hinst := hcs (M / Real.sqrt τ)
    have hsqτ : (M / Real.sqrt τ) ^ 2 = M ^ 2 / τ := by rw [div_pow, Real.sq_sqrt hτ0.le]
    rw [hsqτ] at hinst
    have h1v_le : 1 - volFrac S ≤ τ := by linarith
    have hterm : M ^ 2 / τ * (1 - volFrac S) ≤ M ^ 2 := by
      calc M ^ 2 / τ * (1 - volFrac S) ≤ M ^ 2 / τ * τ :=
            mul_le_mul_of_nonneg_left h1v_le (by positivity)
        _ = M ^ 2 := div_mul_cancel₀ _ hτ0.ne'
    have h2 : 2 * (M / Real.sqrt τ) * r ≤ 2 * M ^ 2 := by linarith
    have hr_le : r ≤ M * Real.sqrt τ := by
      have hpos1 : 0 < M / Real.sqrt τ := div_pos hM (Real.sqrt_pos.mpr hτ0)
      have hmul : (M / Real.sqrt τ) * r ≤ (M / Real.sqrt τ) * (M * Real.sqrt τ) := by
        have : (M / Real.sqrt τ) * (M * Real.sqrt τ) = M ^ 2 := by
          field_simp [(Real.sqrt_pos.mpr hτ0).ne']
        linarith
      exact le_of_mul_le_mul_left hmul hpos1
    rw [← hr2]
    calc r ^ 2 ≤ (M * Real.sqrt τ) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le 2
      _ = M ^ 2 * τ := by rw [mul_pow, Real.sq_sqrt hτ0.le]
  have hinv2 : (volFrac S)⁻¹ ^ 2 ≤ 4 := by
    have h1 : (volFrac S)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hpos (by norm_num)]; linarith
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) h1 2).trans (by norm_num)
  unfold sqNorm
  simp_rw [hcoord, mul_pow, neg_sq]
  rw [← Finset.mul_sum, show 4 * M ^ 2 * τ = 4 * (M ^ 2 * τ) by ring]
  exact mul_le_mul hinv2 hw_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

lemma gamma_sq_log_sq_le {γ τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4)
    (hγ0 : 0 < γ) (hγ2 : γ ≤ 2 * τ) :
    γ ^ 2 * (Real.log (Real.exp 1 / γ)) ^ 2 ≤ 64 * Real.sqrt τ * γ ∧
    γ ^ 2 * Real.log (Real.exp 1 / γ) ≤ 64 * Real.sqrt τ * γ := by
  have hu_ge1 : 1 ≤ Real.exp 1 / γ := by
    rw [one_le_div hγ0]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / γ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hγ0.ne', Real.log_exp]
    linarith [Real.log_nonpos hγ0.le (by linarith : γ ≤ 1)]
  set u := Real.exp 1 / γ
  set r := Real.sqrt (Real.sqrt u)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
  have hr4 : r ^ 4 = u := by
    have h1 : r ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt u) ^ 2 := by rw [h1]
      _ = u := Real.sq_sqrt hu_pos.le
  have hlog_le : Real.log u ≤ 4 * r := by
    have h1 : Real.log u = 4 * Real.log r := by
      rw [← hr4, Real.log_pow]; norm_num
    rw [h1]; linarith [Real.log_le_sub_one_of_pos hr_pos]
  have hlog2_le : (Real.log u) ^ 2 ≤ 16 * Real.sqrt u := by
    calc (Real.log u) ^ 2 ≤ (4 * r) ^ 2 := pow_le_pow_left₀ (by linarith) hlog_le 2
      _ = 16 * r ^ 2 := by ring
      _ = 16 * Real.sqrt u := by rw [Real.sq_sqrt (Real.sqrt_nonneg u)]
  have he_le4 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hmul : Real.exp (1 / 2 : ℝ) * (1 / 2) ≤ Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; congr 1; norm_num
    rw [← hsq]; exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 2).trans (by norm_num)
  have hsqrt_u_le : Real.sqrt u ≤ 2 / Real.sqrt γ := by
    dsimp only [u]; rw [Real.sqrt_div (Real.exp_pos 1).le]
    have hsqe : Real.sqrt (Real.exp 1) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    exact div_le_div_of_nonneg_right hsqe (Real.sqrt_nonneg γ)
  have hsqγ_le : Real.sqrt γ ≤ 2 * Real.sqrt τ := by
    have h1 : Real.sqrt γ ≤ Real.sqrt (2 * τ) := Real.sqrt_le_sqrt hγ2
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg τ]
  have hmain : γ ^ 2 * (Real.log u) ^ 2 ≤ 64 * Real.sqrt τ * γ := by
    have h1 : γ ^ 2 * (Real.log u) ^ 2 ≤ γ ^ 2 * (16 * (2 / Real.sqrt γ)) :=
      mul_le_mul_of_nonneg_left (hlog2_le.trans (by linarith)) (sq_nonneg γ)
    have h2 : γ ^ 2 * (16 * (2 / Real.sqrt γ)) = 32 * γ * Real.sqrt γ := by
      have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
      field_simp [(Real.sqrt_pos.mpr hγ0).ne']
      nlinarith [hsq]
    rw [h2] at h1
    nlinarith
  refine ⟨hmain, ?_⟩
  have hle : Real.log u ≤ (Real.log u) ^ 2 := by nlinarith [hlog_ge1]
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg γ)).trans hmain

set_option maxHeartbeats 800000 in
lemma slice_midpoint_bounds (hG : Inputs.Goel278G) :
    ∃ C_mid : ℝ, 0 < C_mid ∧
      ∀ {d : ℕ} {K : Set (Space (d + 2))} (hKcl : IsClosed K) (hKcv : Convex ℝ K)
        (hsub : K ⊆ cube (d + 2)) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
        (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t))
        (i : Fin (d + 2)) {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1),
        let V : ℝ → ℝ := fun r => -Real.log (volFrac (sliceInCube K i r))
        let o : ℝ := (s + t) / 2
        let γ : ℝ := (V s + V t) / 2 - V o
        let m_i : ℝ → Space (d + 1) := fun r => retainedCentroid (sliceInCube K i r)
        let h_i : ℝ → Space (d + 1) := fun r => sliceTestVec testH (sliceInCube K i r)
        0 ≤ γ ∧ γ ≤ 2 * τ ∧
        (∀ j : Fin (d + 1), |m_i s j + m_i t j - 2 * m_i o j| ≤ 12 * γ) ∧
        sqNorm (m_i s + m_i t - (2 : ℝ) • m_i o) ≤ 1024000 * Real.sqrt τ * γ ∧
        ((∀ u ∈ Icc (-1 : ℝ) 2, s + u * (t - s) ∈ Ioo (-1 : ℝ) 1) →
          sqNorm (h_i s + h_i t - (2 : ℝ) • h_i o) ≤
            10 ^ 8 * τ * sqNorm (m_i s - m_i t) + C_mid * Real.sqrt τ * γ) := by
  obtain ⟨C₄, hC₄pos, hL41⟩ := hG.lemma_4_1
  refine ⟨10 ^ 11 * (1 + C₄ ^ 2), by positivity, ?_⟩
  intro d K hKcl hKcv hsub τ hτ0 hτ1 hge i s t hs ht
  dsimp only
  set V : ℝ → ℝ := fun r => -Real.log (volFrac (sliceInCube K i r))
  set o : ℝ := (s + t) / 2
  set γ : ℝ := (V s + V t) / 2 - V o
  set m_i : ℝ → Space (d + 1) := fun r => retainedCentroid (sliceInCube K i r)
  set h_i : ℝ → Space (d + 1) := fun r => sliceTestVec testH (sliceInCube K i r)
  have hKm : MeasurableSet K := hKcl.measurableSet
  have ho : o ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp only [o]; linarith [hs.1, ht.1], by dsimp only [o]; linarith [hs.2, ht.2]⟩
  have hVcv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) V :=
    negLogSlice_convexOn hKm hKcv hsub i (by linarith) (hge i)
  have hVbd : ∀ r ∈ Ioo (-1 : ℝ) 1, 0 ≤ V r ∧ V r ≤ 2 * τ := fun r hr => by
    have hq_pos : 0 < volFrac (sliceInCube K i r) := lt_of_lt_of_le (by linarith) (hge i r hr)
    have hq_le1 : volFrac (sliceInCube K i r) ≤ 1 := volFrac_le_one (sliceInCube_subset_cube hsub i r)
    exact ⟨neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_le1),
      (neg_log_one_sub_le (by linarith) (by linarith)).trans'
        (neg_le_neg (Real.log_le_log (by linarith) (hge i r hr)))⟩
  have hγ_nn : 0 ≤ γ := by
    have hmid := hVcv.2 hs ht (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have harg : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • t = o := by dsimp only [o]; simp [smul_eq_mul]; ring
    rw [harg] at hmid; simp only [smul_eq_mul] at hmid; dsimp only [γ]; linarith
  have hγ_le : γ ≤ 2 * τ := by
    dsimp only [γ]; linarith [(hVbd s hs).2, (hVbd t ht).2, (hVbd o ho).1]
  -- Core asymmetric helper for `a < b`!
  have hordered : ∀ {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) (hab : a < b),
      let o' := (a + b) / 2
      let γ' := (V a + V b) / 2 - V o'
      (∀ j : Fin (d + 1), |m_i a j + m_i b j - 2 * m_i o' j| ≤ 12 * γ') ∧
      sqNorm (m_i a + m_i b - (2 : ℝ) • m_i o') ≤ 1024000 * Real.sqrt τ * γ' ∧
      ((a - (b - a) ∈ Ioo (-1 : ℝ) 1 ∧ b + (b - a) ∈ Ioo (-1 : ℝ) 1) →
        sqNorm (h_i a + h_i b - (2 : ℝ) • h_i o') ≤
          10 ^ 8 * τ * sqNorm (m_i a - m_i b) + (10 ^ 11 * (1 + C₄ ^ 2)) * Real.sqrt τ * γ') := by
    intro a b ha hb hab
    dsimp only
    set o' := (a + b) / 2
    set γ' := (V a + V b) / 2 - V o'
    have ho' : o' ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp only [o']; linarith [ha.1, hb.1], by dsimp only [o']; linarith [ha.2, hb.2]⟩
    have hγ'_nn : 0 ≤ γ' := by
      have hmid := hVcv.2 ha hb (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      have harg : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = o' := by dsimp only [o']; simp [smul_eq_mul]; ring
      rw [harg] at hmid; simp only [smul_eq_mul] at hmid; dsimp only [γ']; linarith
    have hγ'_le : γ' ≤ 2 * τ := by
      dsimp only [γ']; linarith [(hVbd a ha).2, (hVbd b hb).2, (hVbd o' ho').1]
    -- Apply hL41 on `(-1, 1)` to `fun r => sliceInCube K i r` with `R = 1`!
    have hfam_body : ∀ r ∈ Ioo (-1 : ℝ) 1, ConvexBody (sliceInCube K i r) := fun r hr =>
      sliceInCube_convexBody hKcl hKcv hsub i r (lt_of_lt_of_le (by linarith) (hge i r hr))
    have hfam_conv : ∀ r₁ ∈ Ioo (-1 : ℝ) 1, ∀ r₂ ∈ Ioo (-1 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
        ∀ x ∈ sliceInCube K i r₁, ∀ y ∈ sliceInCube K i r₂,
        (1 - θ) • x + θ • y ∈ sliceInCube K i ((1 - θ) * r₁ + θ * r₂) := by
      intro r₁ _ r₂ _ θ hθ x hx y hy
      change i.insertNth ((1 - θ) * r₁ + θ * r₂) ((1 - θ) • x + θ • y) ∈ K
      have hpt : i.insertNth ((1 - θ) * r₁ + θ * r₂) ((1 - θ) • x + θ • y) =
          (1 - θ) • i.insertNth r₁ x + θ • i.insertNth r₂ y := by
        ext k; by_cases hk : k = i
        · subst hk; simp [Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp [Fin.insertNth_apply_succAbove]
      rw [hpt]; exact hKcv hx hy (by linarith [hθ.2]) hθ.1 (by ring)
    have hfam_cov : ∀ r ∈ Icc a b, Inputs.covOpLe (generalCov (unif (sliceInCube K i r))) 1 := fun r hr =>
      slice_covOpLe (sliceInCube_isClosed hKcl i r).measurableSet (sliceInCube_subset_cube hsub i r)
        (le_trans (by linarith) (hge i r ⟨lt_of_lt_of_le ha.1 hr.1, lt_of_le_of_lt hr.2 hb.2⟩))
    obtain ⟨π, hπ_prob, hπ_fst, hπ_snd, hπ_mid, hπ_cost⟩ :=
      hL41 (d + 1) (by omega) (-1) 1 a b 1 ha.1 hab hb.2 (by norm_num) (fun r => sliceInCube K i r)
        hfam_body hfam_conv hfam_cov
    -- Identify `ℓ o' - (ℓ a + ℓ b) / 2 = γ'`!
    have hℓ_eq : ∀ r ∈ Ioo (-1 : ℝ) 1,
        Real.log (vol (sliceInCube K i r)) = (d + 1 : ℕ) * Real.log 2 - V r := fun r hr => by
      have hpos : 0 < volFrac (sliceInCube K i r) := lt_of_lt_of_le (by linarith) (hge i r hr)
      have hv : vol (sliceInCube K i r) = (2 : ℝ) ^ (d + 1) * volFrac (sliceInCube K i r) := by
        have h2 : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
        unfold volFrac; exact (mul_div_cancel₀ _ h2).symm
      rw [hv, Real.log_mul (by positivity) hpos.ne', Real.log_pow]; dsimp only [V]; ring
    have hγ_eq : Real.log (vol (sliceInCube K i o')) -
        (Real.log (vol (sliceInCube K i a)) + Real.log (vol (sliceInCube K i b))) / 2 = γ' := by
      rw [hℓ_eq o' ho', hℓ_eq a ha, hℓ_eq b hb]; dsimp only [γ']; ring
    rw [hγ_eq] at hπ_mid
    let midMap : Space (d + 1) × Space (d + 1) → Space (d + 1) := fun p => (2 : ℝ)⁻¹ • (p.1 + p.2)
    have hmidMap_m : Measurable midMap := Measurable.const_smul (measurable_fst.add measurable_snd) (2 : ℝ)⁻¹
    let ν : Measure (Space (d + 1)) := π.map midMap
    have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_map_local hmidMap_m
    have hmid_diff := midpoint_law_test_diff (n := d + 1) (by omega)
      (sliceInCube_isClosed hKcl i o').measurableSet (sliceInCube_subset_cube hsub i o')
      (le_trans (by linarith) (hge i o' ho')) (ν := ν) hγ'_nn (by linarith) hπ_mid
    -- Marginal integrals under π and ν!
    have hKo_ge : (1 / 2 : ℝ) ≤ volFrac (sliceInCube K i o') := le_trans (by linarith) (hge i o' ho')
    have hKa_ge : (1 / 2 : ℝ) ≤ volFrac (sliceInCube K i a) := le_trans (by linarith) (hge i a ha)
    have hKb_ge : (1 / 2 : ℝ) ≤ volFrac (sliceInCube K i b) := le_trans (by linarith) (hge i b hb)
    have := law_unif_isProbabilityMeasure (sliceInCube_isClosed hKcl i a).measurableSet
      (sliceInCube_subset_cube hsub i a) (by linarith)
    have := law_unif_isProbabilityMeasure (sliceInCube_isClosed hKcl i b).measurableSet
      (sliceInCube_subset_cube hsub i b) (by linarith)
    have := law_unif_isProbabilityMeasure (sliceInCube_isClosed hKcl i o').measurableSet
      (sliceInCube_subset_cube hsub i o') (by linarith)
    have hae_Ka : ∀ᵐ p ∂π, p.1 ∈ sliceInCube K i a := by
      have h0 : (law (unif (sliceInCube K i a))) (sliceInCube K i a)ᶜ = 0 :=
        ae_iff.mp (ae_law_unif_mem (sliceInCube_isClosed hKcl i a).measurableSet)
      rw [ae_iff]; change π (Prod.fst ⁻¹' (sliceInCube K i a)ᶜ) = 0
      rw [← Measure.map_apply measurable_fst (sliceInCube_isClosed hKcl i a).measurableSet.compl, hπ_fst, h0]
    have hae_Kb : ∀ᵐ p ∂π, p.2 ∈ sliceInCube K i b := by
      have h0 : (law (unif (sliceInCube K i b))) (sliceInCube K i b)ᶜ = 0 :=
        ae_iff.mp (ae_law_unif_mem (sliceInCube_isClosed hKcl i b).measurableSet)
      rw [ae_iff]; change π (Prod.snd ⁻¹' (sliceInCube K i b)ᶜ) = 0
      rw [← Measure.map_apply measurable_snd (sliceInCube_isClosed hKcl i b).measurableSet.compl, hπ_snd, h0]
    have hae_Q1 : ∀ᵐ p ∂π, p.1 ∈ cube (d + 1) := hae_Ka.mono fun p hp => sliceInCube_subset_cube hsub i a hp
    have hae_Q2 : ∀ᵐ p ∂π, p.2 ∈ cube (d + 1) := hae_Kb.mono fun p hp => sliceInCube_subset_cube hsub i b hp
    have hν_coord : ∀ j : Fin (d + 1),
        (∫ y, y j ∂ν) = (m_i a j + m_i b j) / 2 := by
      intro j
      have hmeas_j : Measurable (fun y : Space (d + 1) => y j) := measurable_pi_apply j
      have h1 : (∫ y, y j ∂ν) = ∫ p, ((p.1 j + p.2 j) / 2) ∂π := by
        rw [integral_map hmidMap_m.aemeasurable hmeas_j.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [midMap, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      have hi1 : Integrable (fun p : Space (d + 1) × Space (d + 1) => p.1 j) π :=
        Integrable.of_bound (hmeas_j.comp measurable_fst).aestronglyMeasurable 1
          (hae_Q1.mono fun p hp => by
            rw [Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi (d + 1) ▸ hp) j (mem_univ j)))
      have hi2 : Integrable (fun p : Space (d + 1) × Space (d + 1) => p.2 j) π :=
        Integrable.of_bound (hmeas_j.comp measurable_snd).aestronglyMeasurable 1
          (hae_Q2.mono fun p hp => by
            rw [Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi (d + 1) ▸ hp) j (mem_univ j)))
      have hm1 : (∫ p, p.1 j ∂π) = m_i a j := by
        rw [← integral_map measurable_fst.aemeasurable hmeas_j.aestronglyMeasurable, hπ_fst]
        exact congrFun (sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i a).measurableSet
          (sliceInCube_subset_cube hsub i a)) j
      have hm2 : (∫ p, p.2 j ∂π) = m_i b j := by
        rw [← integral_map measurable_snd.aemeasurable hmeas_j.aestronglyMeasurable, hπ_snd]
        exact congrFun (sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i b).measurableSet
          (sliceInCube_subset_cube hsub i b)) j
      rw [h1, integral_div, integral_add hi1 hi2, hm1, hm2]
    have hKo_coord : ∀ j : Fin (d + 1), (∫ y, y j ∂(law (unif (sliceInCube K i o')))) = m_i o' j := fun j =>
      congrFun (sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i o').measurableSet
        (sliceInCube_subset_cube hsub i o')) j
    -- (1) Coordinatewise midpoint bound for m_i
    have hcoord_bd : ∀ j : Fin (d + 1), |m_i a j + m_i b j - 2 * m_i o' j| ≤ 12 * γ' := by
      intro j
      have hG := hmid_diff.1 (fun y => max (-1 : ℝ) (min 1 (y j))) 1 (by norm_num)
        (measurable_const.max (measurable_const.min (measurable_pi_apply j)))
        (fun y => by rw [abs_le]; constructor <;> [exact le_max_left _ _; exact max_le (by norm_num) (min_le_left _ _)])
      have hae_Ko : ∀ᵐ y ∂(law (unif (sliceInCube K i o'))), y ∈ cube (d + 1) :=
        (ae_law_unif_mem (sliceInCube_isClosed hKcl i o').measurableSet).mono
          fun y hy => sliceInCube_subset_cube hsub i o' hy
      have hae_νQ : ∀ᵐ y ∂ν, y ∈ cube (d + 1) := by
        have h0 : (law (unif (sliceInCube K i ((a + b) / 2)))) (cube (d + 1))ᶜ = 0 := ae_iff.mp hae_Ko
        rw [ae_iff]; exact le_antisymm ((hπ_mid (cube (d + 1))ᶜ).trans (by simp [smul_apply, h0])) zero_le
      have h1 : (∫ y, max (-1 : ℝ) (min 1 (y j)) ∂ν) = ∫ y, y j ∂ν :=
        integral_congr_ae (hae_νQ.mono fun y hy => by
          dsimp only; have hmem := (Witnesses.cube_eq_pi (d + 1) ▸ hy) j (mem_univ j)
          rw [min_eq_right hmem.2, max_eq_right hmem.1])
      have h2 : (∫ y, max (-1 : ℝ) (min 1 (y j)) ∂(law (unif (sliceInCube K i o')))) =
          ∫ y, y j ∂(law (unif (sliceInCube K i o'))) :=
        integral_congr_ae (hae_Ko.mono fun y hy => by
          dsimp only; have hmem := (Witnesses.cube_eq_pi (d + 1) ▸ hy) j (mem_univ j)
          rw [min_eq_right hmem.2, max_eq_right hmem.1])
      rw [h1, h2, hν_coord j, hKo_coord j] at hG
      have heq : m_i a j + m_i b j - 2 * m_i o' j = 2 * ((m_i a j + m_i b j) / 2 - m_i o' j) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    -- (2) Vector midpoint bound for m_i
    have hvec_m : sqNorm (m_i a + m_i b - (2 : ℝ) • m_i o') ≤ 1024000 * Real.sqrt τ * γ' := by
      have hvec := hmid_diff.2 id 1 (by norm_num) continuous_id (fun _ => rfl)
        (fun x hx => abs_le.mpr hx)
      have heq : sqNorm (m_i a + m_i b - (2 : ℝ) • m_i o') =
          4 * sqNorm (fun j : Fin (d + 1) => ∫ y, y j ∂ν - ∫ y, y j ∂(law (unif (sliceInCube K i o')))) := by
        unfold sqNorm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hν_coord j, hKo_coord j]; ring
      rw [heq]
      by_cases hγ0 : γ' = 0
      · simp only [hγ0, ↓reduceIte, id_eq] at hvec; rw [hγ0, mul_zero]; linarith
      · simp only [hγ0, ↓reduceIte, id_eq] at hvec
        have hγ'_pos : 0 < γ' := lt_of_le_of_ne hγ'_nn (Ne.symm hγ0)
        have hlg := (gamma_sq_log_sq_le hτ0 (by linarith) hγ'_pos hγ'_le).2
        calc 4 * sqNorm (fun j : Fin (d + 1) => ∫ y, y j ∂ν - ∫ y, y j ∂(law (unif (sliceInCube K i o'))))
            ≤ 4 * (4000 * 1 ^ 2 * γ' ^ 2 * Real.log (Real.exp 1 / γ')) := by linarith
          _ = 16000 * (γ' ^ 2 * Real.log (Real.exp 1 / γ')) := by ring
          _ ≤ 16000 * (64 * Real.sqrt τ * γ') := by linarith
          _ = 1024000 * Real.sqrt τ * γ' := by ring
    refine ⟨hcoord_bd, hvec_m, ?_⟩
    -- (3) Extended chord vector midpoint bound for h_i
    rintro ⟨ha_ext, hb_ext⟩
    -- Identify the transport cost RHS with `transport_cost_log_bound`!
    have hg_congr : ∀ r ∈ Icc a b,
        deriv (fun x => derivWithin (fun u => -Real.log (vol (sliceInCube K i u))) (Ioi x) x) r =
        deriv (fun x => derivWithin V (Ioi x) x) r := by
      intro r hr
      have hrI : r ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_lt_of_le ha.1 hr.1, lt_of_le_of_lt hr.2 hb.2⟩
      refine Filter.EventuallyEq.deriv_eq ?_
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hrI) fun x hx => ?_
      have hev : (fun u => -Real.log (vol (sliceInCube K i u))) =ᶠ[𝓝[Ioi x] x]
          (fun u => -(↑(d + 1) * Real.log 2) + V u) := by
        refine Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)) fun u hu => ?_
        dsimp only; rw [hℓ_eq u hu]; ring
      dsimp only
      have hx_eq : -Real.log (vol (sliceInCube K i x)) = -(↑(d + 1) * Real.log 2) + V x := by
        rw [hℓ_eq x hx]; ring
      rw [hev.derivWithin_eq hx_eq]
      have hdiff_V : DifferentiableWithinAt ℝ V (Ioi x) x :=
        hVcv.differentiableWithinAt_Ioi_of_mem_interior (mem_interior_iff_mem_nhds.mpr (isOpen_Ioo.mem_nhds hx))
      have hhd_c : HasDerivWithinAt (fun _ : ℝ => -(↑(d + 1) * Real.log 2)) 0 (Ioi x) x :=
        hasDerivWithinAt_const x (Ioi x) _
      have hhd_V : HasDerivWithinAt V (derivWithin V (Ioi x) x) (Ioi x) x := hdiff_V.hasDerivWithinAt
      have hhd_add := hhd_c.add hhd_V
      rw [zero_add] at hhd_add
      exact hhd_add.derivWithin (uniqueDiffWithinAt_Ioi x)
    have htlog := (transport_cost_log_bound hτ0 (by linarith) hVcv hVbd hab ha_ext hb_ext).2.2
    have hcost_int_eq : (∫ r in Icc a b, Real.sqrt (max 0 (deriv (fun x =>
          derivWithin (fun u => -Real.log (vol (sliceInCube K i u))) (Ioi x) x) r))) =
        ∫ r in Icc a b, Real.sqrt (max 0 (deriv (fun x => derivWithin V (Ioi x) x) r)) :=
      setIntegral_congr_fun measurableSet_Icc fun r hr => by rw [hg_congr r hr]
    rw [hcost_int_eq, mul_one] at hπ_cost
    have htrans_le : (∫ p, sqNorm ((p.1 - m_i a) - (p.2 - m_i b)) ∂π) ≤
        if γ' = 0 then 0 else 12 * C₄ * γ' * Real.log (Real.exp 1 / γ') := by
      have hm_eq_a : meanVec (unif (sliceInCube K i a)) = m_i a := by
        rw [← sliceTestVec_id_eq_meanVec (sliceInCube_isClosed hKcl i a).measurableSet
          (sliceInCube_subset_cube hsub i a) (by linarith),
          sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i a).measurableSet
          (sliceInCube_subset_cube hsub i a)]
      have hm_eq_b : meanVec (unif (sliceInCube K i b)) = m_i b := by
        rw [← sliceTestVec_id_eq_meanVec (sliceInCube_isClosed hKcl i b).measurableSet
          (sliceInCube_subset_cube hsub i b) (by linarith),
          sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i b).measurableSet
          (sliceInCube_subset_cube hsub i b)]
      rw [hm_eq_a, hm_eq_b] at hπ_cost
      calc (∫ p, sqNorm ((p.1 - m_i a) - (p.2 - m_i b)) ∂π)
          ≤ C₄ * (∫ r in Icc a b, Real.sqrt (max 0 (deriv (fun x => derivWithin V (Ioi x) x) r))) ^ 2 := hπ_cost
        _ ≤ C₄ * (if γ' = 0 then 0 else 12 * γ' * Real.log (Real.exp 1 / γ')) :=
            mul_le_mul_of_nonneg_left htlog hC₄pos.le
        _ = if γ' = 0 then 0 else 12 * C₄ * γ' * Real.log (Real.exp 1 / γ') := by
            split_ifs <;> ring
    -- Bound E_π[sqNorm (p.1 - p.2)] ≤ 2 sqNorm (m_i a - m_i b) + 2 E_π[sqNorm ((p.1 - m_i a) - (p.2 - m_i b))]!
    have hdisp_int : Integrable (fun p : Space (d + 1) × Space (d + 1) => sqNorm (p.1 - p.2)) π := by
      refine Integrable.of_bound
        (((continuous_sqNorm (d + 1)).measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
        (4 * ((d + 1 : ℕ) : ℝ)) ?_
      filter_upwards [hae_Q1, hae_Q2] with p hp1 hp2
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      calc sqNorm (p.1 - p.2) ≤ ∑ _j : Fin (d + 1), (4 : ℝ) := Finset.sum_le_sum fun j _ => by
            have h1 := (Witnesses.cube_eq_pi (d + 1) ▸ hp1) j (mem_univ j)
            have h2 := (Witnesses.cube_eq_pi (d + 1) ▸ hp2) j (mem_univ j)
            have hd : |p.1 j - p.2 j| ≤ 2 := abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
            simp only [Pi.sub_apply]; rw [← sq_abs]; nlinarith [abs_nonneg (p.1 j - p.2 j)]
        _ = 4 * ((d + 1 : ℕ) : ℝ) := by simp [mul_comm]
    have hcent_int : Integrable (fun p : Space (d + 1) × Space (d + 1) =>
        sqNorm ((p.1 - m_i a) - (p.2 - m_i b))) π := by
      refine Integrable.of_bound
        (((continuous_sqNorm (d + 1)).measurable.comp
          ((measurable_fst.sub measurable_const).sub (measurable_snd.sub measurable_const))).aestronglyMeasurable)
        (16 * ((d + 1 : ℕ) : ℝ)) ?_
      filter_upwards [hae_Q1, hae_Q2] with p hp1 hp2
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      calc sqNorm ((p.1 - m_i a) - (p.2 - m_i b)) ≤ ∑ _j : Fin (d + 1), (16 : ℝ) := Finset.sum_le_sum fun j _ => by
            have h1 := (Witnesses.cube_eq_pi (d + 1) ▸ hp1) j (mem_univ j)
            have h2 := (Witnesses.cube_eq_pi (d + 1) ▸ hp2) j (mem_univ j)
            have hma := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i a).measurableSet
              (sliceInCube_subset_cube hsub i a) j
            have hmb := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i b).measurableSet
              (sliceInCube_subset_cube hsub i b) j
            have hd : |(p.1 j - m_i a j) - (p.2 j - m_i b j)| ≤ 4 :=
              abs_le.mpr ⟨by linarith [h1.1, h2.2, (abs_le.mp hma).1, (abs_le.mp hma).2, (abs_le.mp hmb).1, (abs_le.mp hmb).2],
                by linarith [h1.2, h2.1, (abs_le.mp hma).1, (abs_le.mp hma).2, (abs_le.mp hmb).1, (abs_le.mp hmb).2]⟩
            simp only [Pi.sub_apply]; rw [← sq_abs]; nlinarith [abs_nonneg ((p.1 j - m_i a j) - (p.2 j - m_i b j))]
        _ = 16 * ((d + 1 : ℕ) : ℝ) := by simp [mul_comm]
    have hdisp_le : (∫ p, sqNorm (p.1 - p.2) ∂π) ≤
        2 * sqNorm (m_i a - m_i b) + 2 * (if γ' = 0 then 0 else 12 * C₄ * γ' * Real.log (Real.exp 1 / γ')) := by
      have hsum_i : Integrable (fun p : Space (d + 1) × Space (d + 1) =>
          2 * sqNorm (m_i a - m_i b) + 2 * sqNorm ((p.1 - m_i a) - (p.2 - m_i b))) π :=
        (integrable_const _).add (hcent_int.const_mul 2)
      have h1 : (∫ p, sqNorm (p.1 - p.2) ∂π) ≤
          ∫ p, (2 * sqNorm (m_i a - m_i b) + 2 * sqNorm ((p.1 - m_i a) - (p.2 - m_i b))) ∂π := by
        refine integral_mono hdisp_int hsum_i fun p => ?_
        unfold sqNorm; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Pi.sub_apply]
        linarith [sq_nonneg ((m_i a j - m_i b j) - ((p.1 j - m_i a j) - (p.2 j - m_i b j)))]
      rw [integral_add (integrable_const _) (hcent_int.const_mul 2), integral_const_mul, integral_const_mul] at h1
      simp only [integral_const, smul_eq_mul] at h1
      have huniv : π.real Set.univ = 1 := by simp [Measure.real]
      rw [huniv, one_mul] at h1
      linarith [htrans_le]
    -- Split `h_i a + h_i b - 2 • h_i o' = taylor_err + 2 • mid_err`!
    let taylor_err : Space (d + 1) := fun j =>
      ∫ p, (testH (p.1 j) + testH (p.2 j) - 2 * testH ((p.1 j + p.2 j) / 2)) ∂π
    let mid_err : Space (d + 1) := fun j =>
      ∫ y, testH (y j) ∂ν - ∫ y, testH (y j) ∂(law (unif (sliceInCube K i o')))
    have hsplit_h : ∀ j : Fin (d + 1), h_i a j + h_i b j - 2 * h_i o' j = taylor_err j + 2 * mid_err j := by
      intro j
      have hi1 : Integrable (fun p : Space (d + 1) × Space (d + 1) => testH (p.1 j)) π :=
        Integrable.of_bound (testH_continuous.comp ((continuous_apply j).comp continuous_fst)).aestronglyMeasurable
          20 (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact testH_abs_le _)
      have hi2 : Integrable (fun p : Space (d + 1) × Space (d + 1) => testH (p.2 j)) π :=
        Integrable.of_bound (testH_continuous.comp ((continuous_apply j).comp continuous_snd)).aestronglyMeasurable
          20 (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact testH_abs_le _)
      have hi3 : Integrable (fun p : Space (d + 1) × Space (d + 1) => 2 * testH ((p.1 j + p.2 j) / 2)) π :=
        (Integrable.of_bound (testH_continuous.comp
          ((((continuous_apply j).comp continuous_fst).add ((continuous_apply j).comp continuous_snd)).div_const 2)).aestronglyMeasurable
          20 (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact testH_abs_le _)).const_mul 2
      have h1 : (∫ p, testH (p.1 j) ∂π) = h_i a j := by
        have hm : Measurable (fun y : Space (d + 1) => testH (y j)) := testH_continuous.measurable.comp (measurable_pi_apply j)
        rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable, hπ_fst]; rfl
      have h2 : (∫ p, testH (p.2 j) ∂π) = h_i b j := by
        have hm : Measurable (fun y : Space (d + 1) => testH (y j)) := testH_continuous.measurable.comp (measurable_pi_apply j)
        rw [← integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable, hπ_snd]; rfl
      have h3 : (∫ p, testH ((p.1 j + p.2 j) / 2) ∂π) = ∫ y, testH (y j) ∂ν := by
        have hm : Measurable (fun y : Space (d + 1) => testH (y j)) := testH_continuous.measurable.comp (measurable_pi_apply j)
        rw [integral_map hmidMap_m.aemeasurable hm.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [midMap, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; congr 1; ring
      dsimp only [taylor_err, mid_err]
      have hi12 : Integrable (fun p : Space (d + 1) × Space (d + 1) => testH (p.1 j) + testH (p.2 j)) π := hi1.add hi2
      rw [integral_sub hi12 hi3, integral_add hi1 hi2, integral_const_mul, h1, h2, h3]
      change h_i a j + h_i b j - 2 * h_i o' j = _
      dsimp only [h_i, sliceTestVec]; ring
    have htaylor_sq : sqNorm taylor_err ≤ 560 ^ 2 * (∫ p, sqNorm (p.1 - p.2) ∂π) ^ 2 := by
      have hcoord_t : ∀ j : Fin (d + 1), |taylor_err j| ≤ 560 * ∫ p, (p.1 j - p.2 j) ^ 2 ∂π := by
        intro j
        have hI_err : Integrable (fun p : Space (d + 1) × Space (d + 1) =>
            testH (p.1 j) + testH (p.2 j) - 2 * testH ((p.1 j + p.2 j) / 2)) π :=
          Integrable.of_bound ((((testH_continuous.comp ((continuous_apply j).comp continuous_fst)).add
            (testH_continuous.comp ((continuous_apply j).comp continuous_snd))).sub
            (continuous_const.mul (testH_continuous.comp ((((continuous_apply j).comp continuous_fst).add
              ((continuous_apply j).comp continuous_snd)).div_const 2)))).aestronglyMeasurable) 80
            (Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs]
              have h1 := testH_abs_le (p.1 j); have h2 := testH_abs_le (p.2 j); have h3 := testH_abs_le ((p.1 j + p.2 j) / 2)
              rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith)
        have hI_sq : Integrable (fun p : Space (d + 1) × Space (d + 1) => (p.1 j - p.2 j) ^ 2) π :=
          Integrable.of_bound ((by fun_prop : Continuous fun p : Space (d + 1) × Space (d + 1) =>
            (p.1 j - p.2 j) ^ 2).aestronglyMeasurable) 4
            (hae_Q1.and hae_Q2 |>.mono fun p ⟨hp1, hp2⟩ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 := (Witnesses.cube_eq_pi (d + 1) ▸ hp1) j (mem_univ j)
              have h2 := (Witnesses.cube_eq_pi (d + 1) ▸ hp2) j (mem_univ j)
              have hd : |p.1 j - p.2 j| ≤ 2 := abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
              rw [← sq_abs]; nlinarith [abs_nonneg (p.1 j - p.2 j)])
        calc |taylor_err j| ≤ ∫ p, |testH (p.1 j) + testH (p.2 j) - 2 * testH ((p.1 j + p.2 j) / 2)| ∂π := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun p : Space (d + 1) × Space (d + 1) => testH (p.1 j) + testH (p.2 j) - 2 * testH ((p.1 j + p.2 j) / 2))
          _ ≤ ∫ p, 560 * (p.1 j - p.2 j) ^ 2 ∂π :=
              integral_mono hI_err.abs (hI_sq.const_mul 560) fun p => testH_midpoint_taylor (p.1 j) (p.2 j)
          _ = 560 * ∫ p, (p.1 j - p.2 j) ^ 2 ∂π := integral_const_mul 560 _
      have hsum_sq_le : ∀ (f : Fin (d + 1) → ℝ), (∀ j, 0 ≤ f j) →
          (∑ j : Fin (d + 1), (f j) ^ 2) ≤ (∑ j : Fin (d + 1), f j) ^ 2 := by
        intro f hf
        have h1 : (∑ j : Fin (d + 1), f j) ^ 2 = ∑ j, ∑ k, f j * f k := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        rw [h1]
        refine Finset.sum_le_sum fun j _ => ?_
        have hmem : j ∈ (Finset.univ : Finset (Fin (d + 1))) := Finset.mem_univ j
        rw [sq]; exact Finset.single_le_sum (fun k _ => mul_nonneg (hf j) (hf k)) hmem
      have hI_sum : (∑ j : Fin (d + 1), ∫ p, (p.1 j - p.2 j) ^ 2 ∂π) = ∫ p, sqNorm (p.1 - p.2) ∂π := by
        rw [← integral_finset_sum_local Finset.univ (fun j (p : Space (d + 1) × Space (d + 1)) => (p.1 j - p.2 j) ^ 2)
          (fun j _ => Integrable.of_bound ((by fun_prop : Continuous fun p : Space (d + 1) × Space (d + 1) =>
            (p.1 j - p.2 j) ^ 2).aestronglyMeasurable) 4
            (hae_Q1.and hae_Q2 |>.mono fun p ⟨hp1, hp2⟩ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 := (Witnesses.cube_eq_pi (d + 1) ▸ hp1) j (mem_univ j)
              have h2 := (Witnesses.cube_eq_pi (d + 1) ▸ hp2) j (mem_univ j)
              have hd : |p.1 j - p.2 j| ≤ 2 := abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
              rw [← sq_abs]; nlinarith [abs_nonneg (p.1 j - p.2 j)]))]
        rfl
      calc sqNorm taylor_err
          ≤ ∑ j : Fin (d + 1), (560 * ∫ p, (p.1 j - p.2 j) ^ 2 ∂π) ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs (taylor_err j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_t j) 2
        _ = 560 ^ 2 * ∑ j : Fin (d + 1), (∫ p, (p.1 j - p.2 j) ^ 2 ∂π) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 560 ^ 2 * (∑ j : Fin (d + 1), ∫ p, (p.1 j - p.2 j) ^ 2 ∂π) ^ 2 :=
            mul_le_mul_of_nonneg_left (hsum_sq_le _ fun j => integral_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = 560 ^ 2 * (∫ p, sqNorm (p.1 - p.2) ∂π) ^ 2 := by rw [hI_sum]
    have hmid_h_sq : sqNorm mid_err ≤ 102400000 * Real.sqrt τ * γ' := by
      have hv := hmid_diff.2 testH 20 (by norm_num) testH_continuous testH_odd (fun x _ => testH_abs_le x)
      by_cases hγ0 : γ' = 0
      · simp only [hγ0, ↓reduceIte] at hv; rw [hγ0, mul_zero]; exact hv
      · simp only [hγ0, ↓reduceIte] at hv
        have hγ'_pos : 0 < γ' := lt_of_le_of_ne hγ'_nn (Ne.symm hγ0)
        have hlg := (gamma_sq_log_sq_le hτ0 (by linarith) hγ'_pos hγ'_le).2
        calc sqNorm mid_err ≤ 4000 * 20 ^ 2 * γ' ^ 2 * Real.log (Real.exp 1 / γ') := hv
          _ = 1600000 * (γ' ^ 2 * Real.log (Real.exp 1 / γ')) := by ring
          _ ≤ 1600000 * (64 * Real.sqrt τ * γ') := by linarith
          _ = 102400000 * Real.sqrt τ * γ' := by ring
    -- Uniform bound `sqNorm (m_i a - m_i b) ≤ 16 * τ`!
    have hma_sq : sqNorm (m_i a) ≤ 4 * τ := by
      have h1 := sliceTestVec_sqNorm_le (sliceInCube_isClosed hKcl i a).measurableSet
        (sliceInCube_subset_cube hsub i a) hτ0 (by linarith) (by norm_num : (0 : ℝ) < 1) (hge i a ha)
        continuous_id (fun _ => rfl) (fun x hx => abs_le.mpr hx)
      rw [sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i a).measurableSet
        (sliceInCube_subset_cube hsub i a)] at h1
      simpa using h1
    have hmb_sq : sqNorm (m_i b) ≤ 4 * τ := by
      have h1 := sliceTestVec_sqNorm_le (sliceInCube_isClosed hKcl i b).measurableSet
        (sliceInCube_subset_cube hsub i b) hτ0 (by linarith) (by norm_num : (0 : ℝ) < 1) (hge i b hb)
        continuous_id (fun _ => rfl) (fun x hx => abs_le.mpr hx)
      rw [sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i b).measurableSet
        (sliceInCube_subset_cube hsub i b)] at h1
      simpa using h1
    have hmdiff_sq : sqNorm (m_i a - m_i b) ≤ 16 * τ := by
      have h1 : sqNorm (m_i a - m_i b) ≤ 2 * sqNorm (m_i a) + 2 * sqNorm (m_i b) := by
        unfold sqNorm; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => by simp only [Pi.sub_apply]; linarith [sq_nonneg (m_i a j + m_i b j)]
      linarith
    have hdisp_sq_le : (∫ p, sqNorm (p.1 - p.2) ∂π) ^ 2 ≤
        128 * τ * sqNorm (m_i a - m_i b) + 73728 * C₄ ^ 2 * Real.sqrt τ * γ' := by
      have hnn_d : 0 ≤ ∫ p, sqNorm (p.1 - p.2) ∂π :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      set T := if γ' = 0 then 0 else 12 * C₄ * γ' * Real.log (Real.exp 1 / γ')
      have h1 : (∫ p, sqNorm (p.1 - p.2) ∂π) ^ 2 ≤ (2 * sqNorm (m_i a - m_i b) + 2 * T) ^ 2 :=
        pow_le_pow_left₀ hnn_d hdisp_le 2
      have h2 : (2 * sqNorm (m_i a - m_i b) + 2 * T) ^ 2 ≤ 8 * (sqNorm (m_i a - m_i b)) ^ 2 + 8 * T ^ 2 := by
        linarith [sq_nonneg (2 * sqNorm (m_i a - m_i b) - 2 * T)]
      have h3 : (sqNorm (m_i a - m_i b)) ^ 2 ≤ 16 * τ * sqNorm (m_i a - m_i b) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hmdiff_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h4 : T ^ 2 ≤ 9216 * C₄ ^ 2 * Real.sqrt τ * γ' := by
        dsimp only [T]; split_ifs with hγ0
        · rw [hγ0, mul_zero]; norm_num
        · have hγ'_pos : 0 < γ' := lt_of_le_of_ne hγ'_nn (Ne.symm hγ0)
          have hlg := (gamma_sq_log_sq_le hτ0 (by linarith) hγ'_pos hγ'_le).1
          calc (12 * C₄ * γ' * Real.log (Real.exp 1 / γ')) ^ 2
              = 144 * C₄ ^ 2 * (γ' ^ 2 * (Real.log (Real.exp 1 / γ')) ^ 2) := by ring
            _ ≤ 144 * C₄ ^ 2 * (64 * Real.sqrt τ * γ') :=
                mul_le_mul_of_nonneg_left hlg (by positivity)
            _ = 9216 * C₄ ^ 2 * Real.sqrt τ * γ' := by ring
      linarith
    have hcomb_h : sqNorm (h_i a + h_i b - (2 : ℝ) • h_i o') ≤ 2 * sqNorm taylor_err + 8 * sqNorm mid_err := by
      unfold sqNorm; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsplit_h j]
      linarith [sq_nonneg (taylor_err j - 2 * mid_err j)]
    have hsqτ_γ_nn : 0 ≤ Real.sqrt τ * γ' := mul_nonneg (Real.sqrt_nonneg τ) hγ'_nn
    have hC4_nn : 0 ≤ C₄ ^ 2 * (Real.sqrt τ * γ') := mul_nonneg (sq_nonneg C₄) hsqτ_γ_nn
    have hτm_nn : 0 ≤ τ * sqNorm (m_i a - m_i b) :=
      mul_nonneg hτ0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc sqNorm (h_i a + h_i b - (2 : ℝ) • h_i o')
        ≤ 2 * (560 ^ 2 * (128 * τ * sqNorm (m_i a - m_i b) + 73728 * C₄ ^ 2 * Real.sqrt τ * γ')) +
            8 * (102400000 * Real.sqrt τ * γ') := by linarith [hcomb_h, htaylor_sq, hdisp_sq_le, hmid_h_sq]
      _ = 80281600 * (τ * sqNorm (m_i a - m_i b)) +
            (46242201600 * C₄ ^ 2 * (Real.sqrt τ * γ') + 819200000 * (Real.sqrt τ * γ')) := by ring
      _ ≤ 10 ^ 8 * (τ * sqNorm (m_i a - m_i b)) +
            (10 ^ 11 * (1 + C₄ ^ 2)) * (Real.sqrt τ * γ') := by linarith
      _ = 10 ^ 8 * τ * sqNorm (m_i a - m_i b) + (10 ^ 11 * (1 + C₄ ^ 2)) * Real.sqrt τ * γ' := by ring
  -- Now dispatch on `s < t`, `s = t`, `t < s`!
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have h := hordered hs ht hlt
    refine ⟨hγ_nn, hγ_le, h.1, h.2.1, fun hext => h.2.2 ⟨?_, ?_⟩⟩
    · have h1 := hext (-1) (by norm_num); convert h1 using 1; ring
    · have h2 := hext 2 (by norm_num); convert h2 using 1; ring
  · have ho_eq : o = s := by dsimp only [o]; ring
    have hγ0 : γ = 0 := by dsimp only [γ]; rw [ho_eq]; ring
    refine ⟨hγ_nn, hγ_le, fun j => by rw [ho_eq, hγ0]; ring_nf; simp, ?_, fun _ => ?_⟩
    · rw [ho_eq, hγ0, mul_zero]
      have h0 : m_i s + m_i s - (2 : ℝ) • m_i s = 0 := by ext j; simp; ring
      rw [h0]; unfold sqNorm; simp
    · rw [ho_eq, hγ0, mul_zero, add_zero]
      have h0 : h_i s + h_i s - (2 : ℝ) • h_i s = 0 := by ext j; simp; ring
      rw [h0]; unfold sqNorm; simp
  · have h := hordered ht hs hgt
    have ho_symm : (t + s) / 2 = o := by dsimp only [o]; ring
    have hγ_symm : (V t + V s) / 2 - V o = γ := by dsimp only [γ]; ring
    dsimp only at h; rw [ho_symm, hγ_symm] at h
    refine ⟨hγ_nn, hγ_le, fun j => by simpa [add_comm] using h.1 j, ?_, fun hext => ?_⟩
    · have hadd : m_i s + m_i t - (2 : ℝ) • m_i o = m_i t + m_i s - (2 : ℝ) • m_i o := by rw [add_comm (m_i s) (m_i t)]
      rw [hadd]; exact h.2.1
    · have hadd : h_i s + h_i t - (2 : ℝ) • h_i o = h_i t + h_i s - (2 : ℝ) • h_i o := by rw [add_comm (h_i s) (h_i t)]
      have hsub_eq : sqNorm (m_i t - m_i s) = sqNorm (m_i s - m_i t) := by
        unfold sqNorm; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
      rw [hadd, ← hsub_eq]
      refine h.2.2 ⟨?_, ?_⟩
      · have h1 := hext 2 (by norm_num); convert h1 using 1; ring
      · have h2 := hext (-1) (by norm_num); convert h2 using 1; ring

/-! ### Conditioning under `law (unif K)`, Moments, and Optimal L^2 Regression -/

lemma integral_law_unif_slice_fubini {m : ℕ} {K : Set (Space (m + 1))}
    (hKcl : IsClosed K) (hsub : K ⊆ cube (m + 1)) (hpos : 0 < volFrac K)
    (i : Fin (m + 1)) (hge : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < volFrac (sliceInCube K i t))
    (F : Space (m + 1) → ℝ) (hF_int : Integrable (K.indicator F) (cubeProb (m + 1))) :
    (∫ y, F y ∂(law (unif K))) =
      (volFrac K)⁻¹ * ∫ t, volFrac (sliceInCube K i t) *
        (∫ z, F (i.insertNth t z) ∂(law (unif (sliceInCube K i t)))) ∂Inputs.unifInterval := by
  rw [integral_law_unif_eq_cubeProb hKcl.measurableSet hsub hpos F,
    cubeProb_fubini_slice i (K.indicator F) hF_int]
  congr 1
  refine integral_congr_ae (ae_unifInterval_mem.mono fun t ht => ?_)
  dsimp only
  have ht_pos : 0 < volFrac (sliceInCube K i t) := hge t ht
  rw [integral_law_unif_eq_cubeProb (sliceInCube_isClosed hKcl i t).measurableSet
    (sliceInCube_subset_cube hsub i t) ht_pos (fun z => F (i.insertNth t z)),
    ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
  refine integral_congr_ae (ae_cubeProb_mem m |>.mono fun z hz => ?_)
  dsimp only
  have hmem : i.insertNth t z ∈ K ↔ z ∈ sliceInCube K i t := by
    simp [sliceInCube, hz]
  by_cases h : z ∈ sliceInCube K i t
  · rw [indicator_of_mem h, indicator_of_mem (hmem.mpr h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mp h)]

lemma integral_law_unif_coord {m : ℕ} {K : Set (Space (m + 1))}
    (hKcl : IsClosed K) (hsub : K ⊆ cube (m + 1)) (hpos : 0 < volFrac K)
    (i : Fin (m + 1)) (hge : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < volFrac (sliceInCube K i t))
    (Φ : ℝ → ℝ) (hΦm : Measurable Φ) (hΦbd : ∃ M : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, |Φ t| ≤ M) :
    (∫ y, Φ (y i) ∂(law (unif K))) =
      (volFrac K)⁻¹ * ∫ t, volFrac (sliceInCube K i t) * Φ t ∂Inputs.unifInterval := by
  obtain ⟨M, hM⟩ := hΦbd
  have := cubeProb_isProbabilityMeasure (m + 1)
  have hF_int : Integrable (K.indicator (fun y : Space (m + 1) => Φ (y i))) (cubeProb (m + 1)) := by
    refine Integrable.of_bound ((hΦm.comp (measurable_pi_apply i)).indicator hKcl.measurableSet).aestronglyMeasurable
      (max M 0) (ae_cubeProb_mem (m + 1) |>.mono fun y hy => ?_)
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK, Real.norm_eq_abs]
      exact (hM (y i) ((Witnesses.cube_eq_pi (m + 1) ▸ hy) i (mem_univ i))).trans (le_max_left _ _)
    · rw [indicator_of_notMem hyK, norm_zero]; exact le_max_right _ _
  rw [integral_law_unif_slice_fubini hKcl hsub hpos i hge _ hF_int]
  congr 1
  refine integral_congr_ae (ae_unifInterval_mem.mono fun t ht => ?_)
  have := law_unif_isProbabilityMeasure (sliceInCube_isClosed hKcl i t).measurableSet
    (sliceInCube_subset_cube hsub i t) (hge t ht)
  simp [Fin.insertNth_apply_same]

/-- Coordinate mean of `Y ~ unif(K)`. -/
def meanY {n : ℕ} (K : Set (Space n)) (i : Fin n) : ℝ :=
  retainedCentroid K i

/-- Mean of `testH (Y_i)` under `Y ~ unif(K)`. -/
def meanH {n : ℕ} (K : Set (Space n)) (i : Fin n) : ℝ :=
  ∫ y, testH (y i) ∂(law (unif K))

/-- Covariance `Cov(Y_i, Y_k)` under `Y ~ unif(K)`. -/
def covY {n : ℕ} (K : Set (Space n)) (i k : Fin n) : ℝ :=
  ∫ y, (y i - meanY K i) * (y k - meanY K k) ∂(law (unif K))

/-- Variance `Var(Y_i)` under `Y ~ unif(K)`. -/
def varY {n : ℕ} (K : Set (Space n)) (i : Fin n) : ℝ :=
  covY K i i

/-- Cross-covariance `Cov(testH(Y_i), Y_k)` under `Y ~ unif(K)`. -/
def covHY {n : ℕ} (K : Set (Space n)) (i k : Fin n) : ℝ :=
  ∫ y, (testH (y i) - meanH K i) * (y k - meanY K k) ∂(law (unif K))

/-- Transformed covariance `Cov(testH(Y_i), testH(Y_k))` under `Y ~ unif(K)`. -/
def covHH {n : ℕ} (K : Set (Space n)) (i k : Fin n) : ℝ :=
  ∫ y, (testH (y i) - meanH K i) * (testH (y k) - meanH K k) ∂(law (unif K))

lemma marginal_law_unif_estimates {m : ℕ} {K : Set (Space (m + 1))}
    (hKcl : IsClosed K) (hsub : K ⊆ cube (m + 1)) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (m + 1), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t)) :
    let p := volFrac K
    1 - τ ≤ p ∧ p ≤ 1 ∧
    (∀ i : Fin (m + 1), ∀ t ∈ Ioo (-1 : ℝ) 1, |volFrac (sliceInCube K i t) / p - 1| ≤ 2 * τ) ∧
    (∀ i : Fin (m + 1), ∀ (Φ : ℝ → ℝ) (M : ℝ), 0 ≤ M → Measurable Φ →
      (∀ t ∈ Icc (-1 : ℝ) 1, |Φ t| ≤ M) →
      |∫ y, Φ (y i) ∂(law (unif K)) - ∫ t, Φ t ∂Inputs.unifInterval| ≤ 2 * M * τ) ∧
    (∀ i : Fin (m + 1), |meanY K i| ≤ 2 * τ) ∧
    (∀ i : Fin (m + 1), |meanH K i| ≤ 40 * τ) ∧
    (∀ i : Fin (m + 1), 1 / 4 ≤ varY K i ∧ varY K i ≤ 1) ∧
    (∀ i : Fin (m + 1), |covHY K i i / varY K i - 1| ≤ 176 * τ) ∧
    (∀ i : Fin (m + 1), (∫ y, (testH (y i) - meanH K i) ^ 2 ∂(law (unif K))) ≤ 900) := by
  dsimp only
  have := unifInterval_isProbabilityMeasure
  have hKm : MeasurableSet K := hKcl.measurableSet
  have hp_ge : 1 - τ ≤ volFrac K := by
    rw [volFrac_eq_integral_slice hKm hsub (0 : Fin (m + 1))]
    have hq_int : Integrable (fun t => volFrac (sliceInCube K 0 t)) Inputs.unifInterval :=
      Integrable.of_bound (measurable_volFrac_slice hKm hsub 0).aestronglyMeasurable 1
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (volFrac_nonneg _)]
          exact volFrac_le_one (sliceInCube_subset_cube hsub 0 t))
    calc (1 - τ : ℝ) = ∫ _t, (1 - τ) ∂Inputs.unifInterval := by simp
      _ ≤ ∫ t, volFrac (sliceInCube K 0 t) ∂Inputs.unifInterval :=
          integral_mono_ae (integrable_const _) hq_int (ae_unifInterval_mem.mono fun t ht => hge 0 t ht)
  have hp_le1 : volFrac K ≤ 1 := volFrac_le_one hsub
  have hp_pos : 0 < volFrac K := by linarith
  have := law_unif_isProbabilityMeasure hKm hsub hp_pos
  have hdens : ∀ i : Fin (m + 1), ∀ t ∈ Ioo (-1 : ℝ) 1, |volFrac (sliceInCube K i t) / volFrac K - 1| ≤ 2 * τ := by
    intro i t ht
    have hq1 : volFrac (sliceInCube K i t) ≤ 1 := volFrac_le_one (sliceInCube_subset_cube hsub i t)
    have hq0 : 1 - τ ≤ volFrac (sliceInCube K i t) := hge i t ht
    have hdiff : |volFrac (sliceInCube K i t) - volFrac K| ≤ τ := by
      rw [abs_le]; constructor <;> linarith
    have heq : volFrac (sliceInCube K i t) / volFrac K - 1 = (volFrac (sliceInCube K i t) - volFrac K) / volFrac K := by
      field_simp [hp_pos.ne']
    rw [heq, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    nlinarith
  have hdiff_int : ∀ i : Fin (m + 1), ∀ (Φ : ℝ → ℝ) (M : ℝ), 0 ≤ M → Measurable Φ →
      (∀ t ∈ Icc (-1 : ℝ) 1, |Φ t| ≤ M) →
      |∫ y, Φ (y i) ∂(law (unif K)) - ∫ t, Φ t ∂Inputs.unifInterval| ≤ 2 * M * τ := by
    intro i Φ M hM hΦm hΦbd
    rw [integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht)) Φ hΦm ⟨M, hΦbd⟩,
      ← integral_const_mul]
    have hi1 : Integrable (fun t => (volFrac K)⁻¹ * (volFrac (sliceInCube K i t) * Φ t)) Inputs.unifInterval :=
      Integrable.of_bound
        ((measurable_const.mul ((measurable_volFrac_slice hKm hsub i).mul hΦm)).aestronglyMeasurable) (2 * M)
        (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp_pos), abs_of_nonneg (volFrac_nonneg _)]
          have h1 : (volFrac K)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp_pos (by norm_num)]; linarith
          have h2 : volFrac (sliceInCube K i t) * |Φ t| ≤ M := by
            have := volFrac_le_one (sliceInCube_subset_cube hsub i t)
            have := hΦbd t ⟨ht.1.le, ht.2.le⟩
            nlinarith [volFrac_nonneg (sliceInCube K i t), abs_nonneg (Φ t)]
          exact (mul_le_mul h1 h2 (mul_nonneg (volFrac_nonneg _) (abs_nonneg _)) (by norm_num)))
    have hi2 : Integrable Φ Inputs.unifInterval :=
      Integrable.of_bound hΦm.aestronglyMeasurable M
        (ae_unifInterval_mem.mono fun t ht => by rw [Real.norm_eq_abs]; exact hΦbd t ⟨ht.1.le, ht.2.le⟩)
    rw [← integral_sub hi1 hi2]
    have hrew : (fun t => (volFrac K)⁻¹ * (volFrac (sliceInCube K i t) * Φ t) - Φ t) =
        fun t => (volFrac (sliceInCube K i t) / volFrac K - 1) * Φ t := by
      ext t; field_simp [hp_pos.ne']
    rw [hrew]
    calc |∫ t, (volFrac (sliceInCube K i t) / volFrac K - 1) * Φ t ∂Inputs.unifInterval|
        ≤ ∫ t, |(volFrac (sliceInCube K i t) / volFrac K - 1) * Φ t| ∂Inputs.unifInterval := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := Inputs.unifInterval) (fun t => (volFrac (sliceInCube K i t) / volFrac K - 1) * Φ t)
      _ ≤ ∫ _t, 2 * M * τ ∂Inputs.unifInterval := by
          refine integral_mono_ae ((hi1.sub hi2).congr (Eventually.of_forall fun t => by
            simp only [Pi.sub_apply]; field_simp [hp_pos.ne'])).abs (integrable_const _)
            (ae_unifInterval_mem.mono fun t ht => ?_)
          dsimp only; rw [abs_mul]
          calc |volFrac (sliceInCube K i t) / volFrac K - 1| * |Φ t|
              ≤ (2 * τ) * M := mul_le_mul (hdens i t ht) (hΦbd t ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) (by linarith)
            _ = 2 * M * τ := by ring
      _ = 2 * M * τ := by simp
  have hmeanY_eq : ∀ i : Fin (m + 1), meanY K i = ∫ y, y i ∂(law (unif K)) := fun i =>
    (congrFun (sliceTestVec_id_eq_retainedCentroid hKm hsub) i).symm
  have hmeanY_bd : ∀ i : Fin (m + 1), |meanY K i| ≤ 2 * τ := fun i => by
    have h := hdiff_int i id 1 (by norm_num) measurable_id (fun t ht => abs_le.mpr ht)
    simp only [id_eq] at h
    rw [integral_unifInterval_id, sub_zero, ← hmeanY_eq i] at h; linarith
  have hmeanH_bd : ∀ i : Fin (m + 1), |meanH K i| ≤ 40 * τ := fun i => by
    have h := hdiff_int i testH 20 (by norm_num) testH_continuous.measurable (fun t _ => testH_abs_le t)
    rw [testH_integral_zero, sub_zero] at h; change |meanH K i| ≤ _ at h; linarith
  have hae_Q : ∀ᵐ y ∂(law (unif K)), y ∈ cube (m + 1) :=
    (ae_law_unif_mem hKm).mono fun y hy => hsub hy
  have hint_y : ∀ i : Fin (m + 1), Integrable (fun y : Space (m + 1) => y i) (law (unif K)) := fun i =>
    Integrable.of_bound (continuous_apply i).aestronglyMeasurable 1
      (hae_Q.mono fun y hy => by rw [Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hy) i (mem_univ i)))
  have hint_y2 : ∀ i : Fin (m + 1), Integrable (fun y : Space (m + 1) => (y i) ^ 2) (law (unif K)) := fun i =>
    Integrable.of_bound ((continuous_apply i).pow 2).aestronglyMeasurable 1
      (hae_Q.mono fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |y i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hy) i (mem_univ i))
        nlinarith [abs_nonneg (y i)])
  have hint_h : ∀ i : Fin (m + 1), Integrable (fun y : Space (m + 1) => testH (y i)) (law (unif K)) := fun i =>
    Integrable.of_bound (testH_continuous.comp (continuous_apply i)).aestronglyMeasurable 20
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact testH_abs_le _)
  have hint_yh : ∀ i : Fin (m + 1), Integrable (fun y : Space (m + 1) => y i * testH (y i)) (law (unif K)) := fun i =>
    Integrable.of_bound ((continuous_apply i).mul (testH_continuous.comp (continuous_apply i))).aestronglyMeasurable 20
      (hae_Q.mono fun y hy => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |y i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hy) i (mem_univ i))
        have h2 : |testH (y i)| ≤ 20 := testH_abs_le _
        nlinarith [abs_nonneg (y i), abs_nonneg (testH (y i))])
  have hvarY_diff : ∀ i : Fin (m + 1), |varY K i - 1 / 3| ≤ 3 * τ := by
    intro i
    have hvar_eq : varY K i = (∫ y, (y i) ^ 2 ∂(law (unif K))) - (meanY K i) ^ 2 := by
      unfold varY covY
      have h12 : Integrable (fun y : Space (m + 1) => (y i) ^ 2 - (2 * meanY K i) * y i) (law (unif K)) :=
        (hint_y2 i).sub ((hint_y i).const_mul _)
      have hrew : (fun y : Space (m + 1) => (y i - meanY K i) * (y i - meanY K i)) =
          fun y => ((y i) ^ 2 - (2 * meanY K i) * y i) + (meanY K i) ^ 2 := by ext y; ring
      rw [hrew, integral_add h12 (integrable_const _),
        integral_sub (hint_y2 i) ((hint_y i).const_mul _), integral_const_mul, ← hmeanY_eq i]
      simp only [integral_const, smul_eq_mul]
      have huniv : (law (unif K)).real Set.univ = 1 := by simp [Measure.real]
      rw [huniv, one_mul]; ring
    have hsq := hdiff_int i (fun t => t ^ 2) 1 (by norm_num) (measurable_id.pow_const 2)
      (fun t ht => by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; have h1 := abs_le.mpr ht; nlinarith [abs_nonneg t])
    rw [integral_unifInterval_sq] at hsq
    have hm2 : (meanY K i) ^ 2 ≤ 4 * τ ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hmeanY_bd i) 2).trans (by ring_nf; rfl)
    rw [hvar_eq]
    rw [abs_le] at hsq ⊢; constructor <;> nlinarith [sq_nonneg (meanY K i)]
  have hvarY_bd : ∀ i : Fin (m + 1), 1 / 4 ≤ varY K i ∧ varY K i ≤ 1 := fun i => by
    have h := abs_le.mp (hvarY_diff i); constructor <;> linarith
  have hcovHY_ratio : ∀ i : Fin (m + 1), |covHY K i i / varY K i - 1| ≤ 176 * τ := by
    intro i
    have hcov_eq : covHY K i i = (∫ y, y i * testH (y i) ∂(law (unif K))) - meanH K i * meanY K i := by
      unfold covHY
      have h12 : Integrable (fun y : Space (m + 1) => y i * testH (y i) - meanY K i * testH (y i)) (law (unif K)) :=
        (hint_yh i).sub ((hint_h i).const_mul _)
      have h123 : Integrable (fun y : Space (m + 1) => (y i * testH (y i) - meanY K i * testH (y i)) - meanH K i * y i) (law (unif K)) :=
        h12.sub ((hint_y i).const_mul _)
      have hrew : (fun y : Space (m + 1) => (testH (y i) - meanH K i) * (y i - meanY K i)) =
          fun y => ((y i * testH (y i) - meanY K i * testH (y i)) - meanH K i * y i) + meanH K i * meanY K i := by
        ext y; ring
      rw [hrew, integral_add h123 (integrable_const _), integral_sub h12 ((hint_y i).const_mul _),
        integral_sub (hint_yh i) ((hint_h i).const_mul _),
        integral_const_mul, integral_const_mul, ← hmeanY_eq i]
      simp only [integral_const, smul_eq_mul]
      have huniv : (law (unif K)).real Set.univ = 1 := by simp [Measure.real]
      rw [huniv, one_mul]; change _ = (∫ y, y i * testH (y i) ∂law (unif K)) - meanH K i * meanY K i
      dsimp only [meanH]; ring
    have hyh := hdiff_int i (fun t => t * testH t) 20 (by norm_num)
      (measurable_id.mul testH_continuous.measurable)
      (fun t ht => by
        rw [abs_mul]; have h1 := abs_le.mpr ht; have h2 := testH_abs_le t
        nlinarith [abs_nonneg t, abs_nonneg (testH t)])
    rw [testH_integral_mul_id] at hyh
    have hprod : |meanH K i * meanY K i| ≤ 80 * τ ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul (hmeanH_bd i) (hmeanY_bd i) (abs_nonneg _) (by linarith)).trans (by ring_nf; rfl)
    have hcov_diff : |covHY K i i - 1 / 3| ≤ 41 * τ := by
      rw [hcov_eq]; rw [abs_le] at hyh hprod ⊢; constructor <;> nlinarith
    have hcv : |covHY K i i - varY K i| ≤ 44 * τ := by
      have h1 := abs_le.mp hcov_diff; have h2 := abs_le.mp (hvarY_diff i)
      rw [abs_le]; constructor <;> linarith
    have hvpos : 0 < varY K i := by linarith [(hvarY_bd i).1]
    have heq : covHY K i i / varY K i - 1 = (covHY K i i - varY K i) / varY K i := by field_simp [hvpos.ne']
    rw [heq, abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos]
    nlinarith [(hvarY_bd i).1]
  have hvarH_le : ∀ i : Fin (m + 1), (∫ y, (testH (y i) - meanH K i) ^ 2 ∂(law (unif K))) ≤ 900 := by
    intro i
    have hI : Integrable (fun y : Space (m + 1) => (testH (y i) - meanH K i) ^ 2) (law (unif K)) :=
      Integrable.of_bound (((testH_continuous.comp (continuous_apply i)).sub continuous_const).pow 2).aestronglyMeasurable
        900 (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 := abs_le.mp (testH_abs_le (y i))
          have h2 := abs_le.mp (hmeanH_bd i)
          have h3 : |testH (y i) - meanH K i| ≤ 30 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (testH (y i) - meanH K i)])
    calc (∫ y, (testH (y i) - meanH K i) ^ 2 ∂(law (unif K)))
        ≤ ∫ _y, (900 : ℝ) ∂(law (unif K)) := integral_mono hI (integrable_const _) fun y => by
          rw [← sq_abs]
          have h1 := abs_le.mp (testH_abs_le (y i))
          have h2 := abs_le.mp (hmeanH_bd i)
          have h3 : |testH (y i) - meanH K i| ≤ 30 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (testH (y i) - meanH K i)]
      _ = 900 := by simp
  exact ⟨hp_ge, hp_le1, hdens, hdiff_int, hmeanY_bd, hmeanH_bd, hvarY_bd, hcovHY_ratio, hvarH_le⟩

lemma optimal_affine_regression_le {k : ℕ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Icc (-1 : ℝ) 1)
    {f : ℝ → Space k} (hfm : Measurable f) (hfbd : ∃ M : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j, |f t j| ≤ M)
    (b v : Space k) :
    let μ := ∫ t, t ∂ρ
    let σ2 := ∫ t, (t - μ) ^ 2 ∂ρ
    0 < σ2 →
    let bStar : Space k := fun j => ∫ t, f t j ∂ρ
    let vStar : Space k := fun j => (∫ t, (t - μ) * f t j ∂ρ) / σ2
    (∫ t, sqNorm (f t - bStar - (t - μ) • vStar) ∂ρ) ≤
      ∫ t, sqNorm (f t - b - t • v) ∂ρ := by
  intro μ σ2 hσ2 bStar vStar
  obtain ⟨M, hM⟩ := hfbd
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have ht_int : Integrable (fun t : ℝ => t) ρ :=
    Integrable.of_bound continuous_id.aestronglyMeasurable 1
      (hsupp.mono fun t ht => by rw [Real.norm_eq_abs]; exact abs_le.mpr ht)
  have htm_int : Integrable (fun t : ℝ => t - μ) ρ := ht_int.sub (integrable_const _)
  have htm2_int : Integrable (fun t : ℝ => (t - μ) ^ 2) ρ :=
    Integrable.of_bound ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable ((1 + |μ|) ^ 2)
      (hsupp.mono fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |t - μ| ≤ 1 + |μ| := (abs_sub t μ).trans (by linarith [abs_le.mpr ht])
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
  have hfj_int : ∀ j : Fin k, Integrable (fun t => f t j) ρ := fun j =>
    Integrable.of_bound ((measurable_pi_apply j).comp hfm).aestronglyMeasurable (max M 0)
      (hsupp.mono fun t ht => by rw [Real.norm_eq_abs]; exact (hM t ht j).trans (le_max_left _ _))
  have htmfj_int : ∀ j : Fin k, Integrable (fun t => (t - μ) * f t j) ρ := fun j =>
    Integrable.of_bound ((measurable_id.sub measurable_const).mul ((measurable_pi_apply j).comp hfm)).aestronglyMeasurable
      ((1 + |μ|) * max M 0)
      (hsupp.mono fun t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |t - μ| ≤ 1 + |μ| := (abs_sub t μ).trans (by linarith [abs_le.mpr ht])
        have h2 : |f t j| ≤ max M 0 := (hM t ht j).trans (le_max_left _ _)
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
  have hcoord_int : ∀ (a c : Space k) (j : Fin k),
      Integrable (fun t => (f t j - a j - t * c j) ^ 2) ρ := by
    intro a c j
    let B := max M 0 + |a j| + |c j|
    refine Integrable.of_bound (((((measurable_pi_apply j).comp hfm).sub measurable_const).sub
      (measurable_id.mul measurable_const)).pow_const 2).aestronglyMeasurable (B ^ 2)
      (hsupp.mono fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |f t j| ≤ max M 0 := (hM t ht j).trans (le_max_left _ _)
    have h2 : |t| ≤ 1 := abs_le.mpr ht
    have h3 : |f t j - a j - t * c j| ≤ B := by
      have htc : |t * c j| ≤ |c j| := by rw [abs_mul]; nlinarith [abs_nonneg (c j)]
      have hsub1 := abs_sub (f t j - a j) (t * c j)
      have hsub2 := abs_sub (f t j) (a j)
      dsimp only [B]; linarith
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hcoord_le : ∀ j : Fin k,
      (∫ t, (f t j - bStar j - (t - μ) * vStar j) ^ 2 ∂ρ) ≤
      ∫ t, (f t j - b j - t * v j) ^ 2 ∂ρ := by
    intro j
    let R : ℝ → ℝ := fun t => f t j - bStar j - (t - μ) * vStar j
    set δb : ℝ := bStar j - (b j + μ * v j)
    set δv : ℝ := vStar j - v j
    have hR_int : Integrable R ρ :=
      ((hfj_int j).sub (integrable_const _)).sub (htm_int.mul_const _)
    have hR2_int : Integrable (fun t => (R t) ^ 2) ρ := by
      have hrew : (fun t => (R t) ^ 2) = fun t => (f t j - (bStar j - μ * vStar j) - t * vStar j) ^ 2 := by
        ext t; dsimp only [R]; ring
      rw [hrew]; exact hcoord_int (fun l => bStar l - μ * vStar l) vStar j
    have hR_tm_int : Integrable (fun t => (t - μ) * R t) ρ := by
      have hrew : (fun t => (t - μ) * R t) = fun t => ((t - μ) * f t j - bStar j * (t - μ)) - vStar j * (t - μ) ^ 2 := by
        ext t; dsimp only [R]; ring
      rw [hrew]; exact ((htmfj_int j).sub (htm_int.const_mul _)).sub (htm2_int.const_mul _)
    have htm_mean : (∫ t, (t - μ) ∂ρ) = 0 := by
      rw [integral_sub ht_int (integrable_const _)]
      have huniv : ρ.real Set.univ = 1 := by simp [Measure.real]
      simp [μ, huniv]
    have hR_mean : (∫ t, R t ∂ρ) = 0 := by
      dsimp only [R]
      have h12 : Integrable (fun t => f t j - bStar j) ρ := (hfj_int j).sub (integrable_const _)
      rw [integral_sub h12 (htm_int.mul_const _),
        integral_sub (hfj_int j) (integrable_const _), integral_mul_const, htm_mean, zero_mul, sub_zero]
      have huniv : ρ.real Set.univ = 1 := by simp [Measure.real]
      simp [bStar, huniv]
    have hR_orth : (∫ t, (t - μ) * R t ∂ρ) = 0 := by
      have h12 : Integrable (fun t => (t - μ) * f t j - bStar j * (t - μ)) ρ :=
        (htmfj_int j).sub (htm_int.const_mul _)
      have hrew : (fun t => (t - μ) * R t) = fun t => ((t - μ) * f t j - bStar j * (t - μ)) - vStar j * (t - μ) ^ 2 := by
        ext t; dsimp only [R]; ring
      rw [hrew, integral_sub h12 (htm2_int.const_mul _),
        integral_sub (htmfj_int j) (htm_int.const_mul _), integral_const_mul, htm_mean, mul_zero, sub_zero,
        integral_const_mul]
      change (∫ t, (t - μ) * f t j ∂ρ) - vStar j * σ2 = 0
      dsimp only [vStar]; rw [div_mul_cancel₀ _ hσ2.ne', sub_self]
    have hE2_int : Integrable (fun t => (δb + δv * (t - μ)) ^ 2) ρ := by
      have hrew : (fun t => (δb + δv * (t - μ)) ^ 2) = fun t => (δb ^ 2 + (2 * δb * δv) * (t - μ)) + δv ^ 2 * (t - μ) ^ 2 := by
        ext t; ring
      rw [hrew]; exact ((integrable_const _).add (htm_int.const_mul _)).add (htm2_int.const_mul _)
    have hcross_int : Integrable (fun t => (2 * δb) * R t + (2 * δv) * ((t - μ) * R t)) ρ :=
      (hR_int.const_mul _).add (hR_tm_int.const_mul _)
    have hR2c_int : Integrable (fun t => (R t) ^ 2 + ((2 * δb) * R t + (2 * δv) * ((t - μ) * R t))) ρ :=
      hR2_int.add hcross_int
    have hexp : (fun t => (f t j - b j - t * v j) ^ 2) =
        fun t => ((R t) ^ 2 + ((2 * δb) * R t + (2 * δv) * ((t - μ) * R t))) + (δb + δv * (t - μ)) ^ 2 := by
      ext t; dsimp only [R, δb, δv]; ring
    rw [hexp, integral_add hR2c_int hE2_int, integral_add hR2_int hcross_int,
      integral_add (hR_int.const_mul _) (hR_tm_int.const_mul _), integral_const_mul, integral_const_mul,
      hR_mean, hR_orth, mul_zero, mul_zero, add_zero, add_zero]
    have hnn : 0 ≤ ∫ t, (δb + δv * (t - μ)) ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
    linarith
  have hlhs_eq : (∫ t, sqNorm (f t - bStar - (t - μ) • vStar) ∂ρ) =
      ∑ j : Fin k, ∫ t, (f t j - bStar j - (t - μ) * vStar j) ^ 2 ∂ρ := by
    unfold sqNorm; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finset_sum_local Finset.univ (fun j t => (f t j - bStar j - (t - μ) * vStar j) ^ 2)
      (fun j _ => by
        have hrew : (fun t => (f t j - bStar j - (t - μ) * vStar j) ^ 2) =
            fun t => (f t j - (bStar j - μ * vStar j) - t * vStar j) ^ 2 := by ext t; ring
        rw [hrew]; exact hcoord_int (fun l => bStar l - μ * vStar l) vStar j)]
  have hrhs_eq : (∫ t, sqNorm (f t - b - t • v) ∂ρ) =
      ∑ j : Fin k, ∫ t, (f t j - b j - t * v j) ^ 2 ∂ρ := by
    unfold sqNorm; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finset_sum_local Finset.univ (fun j t => (f t j - b j - t * v j) ^ 2)
      (fun j _ => hcoord_int b v j)]
  rw [hlhs_eq, hrhs_eq]
  exact Finset.sum_le_sum fun j _ => hcoord_le j

/-! ### Main Module 5b Theorem: Affine Regressions and Covariance Replacement (`eq:centroidaff`, `eq:centroidreplace`) -/

lemma offdiag_sum_symm {d : ℕ} (F : Fin (d + 2) → Fin (d + 2) → ℝ) :
    (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), F (i.succAbove j) i) =
      ∑ i : Fin (d + 2), ∑ j : Fin (d + 1), F i (i.succAbove j) := by
  have h1 : ∀ a : Fin (d + 2), (∑ j : Fin (d + 1), F a (a.succAbove j)) =
      (∑ b : Fin (d + 2), F a b) - F a a := fun a => by
    have hsum := Fin.sum_univ_succAbove (fun b : Fin (d + 2) => F a b) a
    linarith
  have h2 : ∀ b : Fin (d + 2), (∑ j : Fin (d + 1), F (b.succAbove j) b) =
      (∑ a : Fin (d + 2), F a b) - F b b := fun b => by
    have hsum := Fin.sum_univ_succAbove (fun a : Fin (d + 2) => F a b) b
    linarith
  simp_rw [h1, h2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

set_option maxHeartbeats 1200000 in
lemma affine_regression_and_replacement (hG : Inputs.Goel278G) :
    ∃ C_aff : ℝ, 0 < C_aff ∧
      ∀ {d : ℕ} {K : Set (Space (d + 2))} (hKcl : IsClosed K) (hKcv : Convex ℝ K)
        (hsub : K ⊆ cube (d + 2)) {τ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000) (hB : 200 ≤ B)
        (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t)),
        let Δ : Fin (d + 2) → ℝ := fun i =>
          ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K i t))) ∂Inputs.unifInterval
        let offSq : ℝ := ∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2
        let R_id : Fin (d + 2) → ℝ → Space (d + 1) := fun i t j =>
          retainedCentroid (sliceInCube K i t) j - meanY K (i.succAbove j) -
            (t - meanY K i) * (covY K i (i.succAbove j) / varY K i)
        let R_h : Fin (d + 2) → ℝ → Space (d + 1) := fun i t j =>
          sliceTestVec testH (sliceInCube K i t) j - meanH K (i.succAbove j) -
            (t - meanY K i) * (covHY K (i.succAbove j) i / varY K i)
        (∀ i : Fin (d + 2), (∫ y, sqNorm (R_id i (y i)) ∂(law (unif K))) ≤
          C_aff * Real.sqrt τ * Δ i) ∧
        (∀ i : Fin (d + 2), (∫ y, sqNorm (R_h i (y i)) ∂(law (unif K))) ≤
          C_aff * Real.sqrt τ * (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2)) ∧
        (∑ i : Fin (d + 2), ∫ t, volFrac (sliceInCube K i t) *
            sqNorm (retainedCentroid (sliceInCube K i t) - fun j => retainedCentroid K (i.succAbove j))
            ∂Inputs.unifInterval) ≤
          8 * offSq + C_aff * Real.sqrt τ * correctedTrace B K ∧
        (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHY K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) ≤
          C_aff * Real.sqrt τ * (correctedTrace B K + offSq) ∧
        (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHH K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) ≤
          C_aff * Real.sqrt τ * (correctedTrace B K + offSq) := by
  obtain ⟨C₃, M₃, μ₃, hC₃pos, _hM₃, hμ₃_prob, hμ₃_fst, hμ₃_snd, hμ₃_ext, _hμ₃_mid, hμ₃_conc, hμ₃_aff⟩ := hG.lemma_3_1
  obtain ⟨C_mid, hC_mid_pos, hmid_bds⟩ := slice_midpoint_bounds hG
  -- Pick a single generous constant `C_aff` depending ONLY on `C₃` and `C_mid`!
  let C_id : ℝ := 4096000 * C₃
  let C_h : ℝ := 2 * C₃ * (2 * 10 ^ 8 * 192 + 2 * C_mid + 2 * 10 ^ 8 * 12 * C_id)
  let C_rep1 : ℝ := 2 * (176 ^ 2 + 1800 * C_id)
  let C_rep2 : ℝ := 2 * (2 * 176 ^ 2 * (2 + 2 * C_rep1) + 1800 * (2 * C_h)) + 2 * C_rep1
  let C_aff : ℝ := max (max (max (max C_id C_h) (4 * C_id)) C_rep1) C_rep2 + 1
  have hC_aff_pos : 0 < C_aff := by
    have : 0 ≤ C_id := by positivity
    dsimp only [C_aff]; linarith [le_max_left (max (max (max C_id C_h) (4 * C_id)) C_rep1) C_rep2,
      le_max_left (max (max C_id C_h) (4 * C_id)) C_rep1, le_max_left (max C_id C_h) (4 * C_id),
      le_max_left C_id C_h]
  refine ⟨C_aff, hC_aff_pos, ?_⟩
  intro d K hKcl hKcv hsub τ B hτ0 hτ1 hB hge
  dsimp only
  have := unifInterval_isProbabilityMeasure
  have hKm : MeasurableSet K := hKcl.measurableSet
  have hmarg_curv := marginal_curvature_estimates hKcl hKcv hsub hτ0 hτ1 hB hge
  have hmarg_law := marginal_law_unif_estimates hKcl hsub hτ0 hτ1 hge
  have hp_ge : 1 - τ ≤ volFrac K := hmarg_law.1
  have hp_le1 : volFrac K ≤ 1 := hmarg_law.2.1
  have hp_pos : 0 < volFrac K := by linarith
  have := law_unif_isProbabilityMeasure hKm hsub hp_pos
  have hH_nn : 0 ≤ correctedTrace B K := by
    have h1 := hmarg_curv.2.2.2.2.2.2.1
    have h2 : 0 ≤ ∑ i : Fin (d + 2), ((∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K i t)))
        ∂Inputs.unifInterval) + (retainedCentroid K i) ^ 2) :=
      Finset.sum_nonneg fun i _ => add_nonneg (hmarg_curv.2.2.1 i).1 (sq_nonneg _)
    linarith
  set Δ : Fin (d + 2) → ℝ := fun i =>
    ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K i t))) ∂Inputs.unifInterval
  set offSq : ℝ := ∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2
  have hoffSq_nn : 0 ≤ offSq := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_Δ_le : (∑ i : Fin (d + 2), Δ i) ≤ 2 * correctedTrace B K := by
    have h1 := hmarg_curv.2.2.2.2.2.2.1
    have h2 : (∑ i : Fin (d + 2), Δ i) ≤ ∑ i : Fin (d + 2), (Δ i + (retainedCentroid K i) ^ 2) :=
      Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)
    exact h2.trans h1
  -- Density comparison between `law (unif K)` marginal `ρ_i` and `unifInterval`: `1/2 ≤ q_i(t)/p ≤ 2`!
  have hdens_bounds : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1,
      (1 / 2 : ℝ) ≤ volFrac (sliceInCube K i t) / volFrac K ∧
      volFrac (sliceInCube K i t) / volFrac K ≤ 2 := fun i t ht => by
    have hd := abs_le.mp (hmarg_law.2.2.1 i t ht); constructor <;> linarith
  -- Expected `γ_i` under `μ₃` is at most `2 * Δ i`!
  have hEγ_le : ∀ i : Fin (d + 2),
      let V : ℝ → ℝ := fun r => -Real.log (volFrac (sliceInCube K i r))
      (∫ p, ((V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2)) ∂μ₃) ≤ 2 * Δ i := by
    intro i V
    have hVcv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) V :=
      negLogSlice_convexOn hKm hKcv hsub i (by linarith) (hge i)
    have hVbd : ∀ r ∈ Ioo (-1 : ℝ) 1, 0 ≤ V r ∧ V r ≤ 2 * τ := fun r hr => by
      have hq_pos : 0 < volFrac (sliceInCube K i r) := lt_of_lt_of_le (by linarith) (hge i r hr)
      have hq_le1 : volFrac (sliceInCube K i r) ≤ 1 := volFrac_le_one (sliceInCube_subset_cube hsub i r)
      exact ⟨neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_le1),
        (neg_log_one_sub_le (by linarith) (by linarith)).trans'
          (neg_le_neg (Real.log_le_log (by linarith) (hge i r hr)))⟩
    have hV_m : Measurable V := (measurable_volFrac_slice hKm hsub i).log.neg
    have hV_int : Integrable V Inputs.unifInterval :=
      Integrable.of_bound hV_m.aestronglyMeasurable (2 * τ)
        (ae_unifInterval_mem.mono fun r hr => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hVbd r hr).1]; exact (hVbd r hr).2)
    set c : ℝ := ∫ r, V r ∂Inputs.unifInterval
    let u : ℝ → ℝ := fun r => c - V r
    have hu_conc : ConcaveOn ℝ (Ioo (-1 : ℝ) 1) u := by
      refine ⟨convex_Ioo (-1) 1, fun x hx y hy a b ha hb hab => ?_⟩
      have h := hVcv.2 hx hy ha hb hab
      simp only [u, smul_eq_mul] at h ⊢
      have hc : (a + b) * c = c := by rw [hab, one_mul]
      linarith
    have hu_bdd : BddBelow (u '' Ioo (-1 : ℝ) 1) := ⟨c - 2 * τ, by rintro _ ⟨r, hr, rfl⟩; dsimp only [u]; linarith [(hVbd r hr).2]⟩
    have hu_zero : (∫ r, u r ∂Inputs.unifInterval) = 0 := by
      dsimp only [u]; rw [integral_sub (integrable_const c) hV_int]
      have huniv : Inputs.unifInterval.real Set.univ = 1 := by simp [Measure.real]
      simp [c, huniv]
    have hconc := hμ₃_conc u hu_conc hu_bdd hu_zero
    have hlhs_eq : (fun p : ℝ × ℝ => u ((p.1 + p.2) / 2) - (u p.1 + u p.2) / 2) =
        fun p => (V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2) := by
      ext p; dsimp only [u]; ring
    have hrhs_eq : -(∫ x, (3 * x ^ 2 - 1) * u x ∂Inputs.unifInterval) = Δ i := by
      have hsc_c : Integrable (fun x : ℝ => (3 * x ^ 2 - 1) * c) Inputs.unifInterval :=
        (integrable_unifInterval_iff _).mpr
          ((by fun_prop : Continuous fun x : ℝ => (3 * x ^ 2 - 1) * c).continuousOn.integrableOn_compact isCompact_Icc)
      have hsc_V : Integrable (fun x : ℝ => (3 * x ^ 2 - 1) * V x) Inputs.unifInterval :=
        Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2 - 1).aestronglyMeasurable.mul
          hV_m.aestronglyMeasurable) (4 * τ) (ae_unifInterval_mem.mono fun x hx => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hVbd x hx).1]
            have hsc : |3 * x ^ 2 - 1| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
            nlinarith [(hVbd x hx).1, (hVbd x hx).2, abs_nonneg (3 * x ^ 2 - 1)])
      have hrew : (fun x : ℝ => (3 * x ^ 2 - 1) * u x) = fun x => (3 * x ^ 2 - 1) * c - (3 * x ^ 2 - 1) * V x := by
        ext x; dsimp only [u]; ring
      rw [hrew, integral_sub hsc_c hsc_V, integral_mul_const, integral_unifInterval_score, zero_mul, zero_sub, neg_neg]
    rw [hlhs_eq, hrhs_eq] at hconc
    exact hconc
  -- Helper: pushforward of `law (unif K)` by `y ↦ y i` and its expectations!
  have hpush_eval : ∀ (i : Fin (d + 2)) (Φ : ℝ → ℝ) (M : ℝ), Measurable Φ →
      (∀ t ∈ Icc (-1 : ℝ) 1, |Φ t| ≤ M) →
      (∫ t, Φ t ∂((law (unif K)).map (fun y : Space (d + 2) => y i))) =
        ∫ y, Φ (y i) ∂(law (unif K)) := fun i Φ _ hΦm _ =>
    integral_map (measurable_pi_apply i).aemeasurable hΦm.aestronglyMeasurable
  -- Helper: optimal regression parameters of `sliceTestVec g` on `Y_i`!
  have hcond_moment : ∀ (i : Fin (d + 2)) (g : ℝ → ℝ) (Mg : ℝ), Continuous g →
      (∀ t ∈ Icc (-1 : ℝ) 1, |g t| ≤ Mg) →
      ∀ (Φ : ℝ → ℝ) (MΦ : ℝ), Measurable Φ → (∀ t ∈ Icc (-1 : ℝ) 1, |Φ t| ≤ MΦ) →
      ∀ j : Fin (d + 1),
        (∫ y, Φ (y i) * g (y (i.succAbove j)) ∂(law (unif K))) =
          ∫ y, Φ (y i) * sliceTestVec g (sliceInCube K i (y i)) j ∂(law (unif K)) := by
    intro i g Mg hg hMg Φ MΦ hΦm hMΦ j
    have := cubeProb_isProbabilityMeasure (d + 2)
    have hF1 : Integrable (K.indicator (fun y : Space (d + 2) => Φ (y i) * g (y (i.succAbove j)))) (cubeProb (d + 2)) := by
      refine Integrable.of_bound
        (((hΦm.comp (measurable_pi_apply i)).mul (hg.measurable.comp (measurable_pi_apply (i.succAbove j)))).indicator hKm).aestronglyMeasurable
        (max MΦ 0 * max Mg 0) (ae_cubeProb_mem (d + 2) |>.mono fun y hy => ?_)
      by_cases hyK : y ∈ K
      · rw [indicator_of_mem hyK, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          ((hMΦ (y i) ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i))).trans (le_max_left _ _))
          ((hMg (y (i.succAbove j)) ((Witnesses.cube_eq_pi (d + 2) ▸ hy) (i.succAbove j) (mem_univ _))).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)
      · rw [indicator_of_notMem hyK, norm_zero]; positivity
    have hst_bd : ∀ t ∈ Icc (-1 : ℝ) 1, |sliceTestVec g (sliceInCube K i t) j| ≤ max Mg 0 := fun t _ =>
      sliceTestVec_coord_abs_le (sliceInCube_isClosed hKcl i t).measurableSet
        (sliceInCube_subset_cube hsub i t) (le_max_right _ _) hg
        (fun s hs => (hMg s hs).trans (le_max_left _ _)) j
    rw [integral_law_unif_slice_fubini hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht)) _ hF1,
      integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht))
        (fun t => Φ t * sliceTestVec g (sliceInCube K i t) j)
        (hΦm.mul ((measurable_pi_apply j).comp (measurable_sliceTestVec hKm hsub i hg)))
        ⟨max MΦ 0 * max Mg 0, fun t ht => by
          rw [abs_mul]
          exact mul_le_mul ((hMΦ t ht).trans (le_max_left _ _)) (hst_bd t ht) (abs_nonneg _) (le_max_right _ _)⟩]
    congr 1
    refine integral_congr_ae (ae_unifInterval_mem.mono fun t ht => ?_)
    dsimp only
    have hinner : (∫ z, Φ (Fin.insertNth (α := fun _ => ℝ) i t z i) *
        g (Fin.insertNth (α := fun _ => ℝ) i t z (i.succAbove j))
        ∂(law (unif (sliceInCube K i t)))) = Φ t * sliceTestVec g (sliceInCube K i t) j := by
      simp_rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, integral_const_mul]; rfl
    rw [hinner]
  -- (A) Optimal affine regression for `m_i` (identity test) on every coordinate `i`:
  have hreg_id : ∀ i : Fin (d + 2),
      let R_i : ℝ → Space (d + 1) := fun t j =>
        retainedCentroid (sliceInCube K i t) j - meanY K (i.succAbove j) -
          (t - meanY K i) * (covY K i (i.succAbove j) / varY K i)
      (∫ y, sqNorm (R_i (y i)) ∂(law (unif K))) ≤ C_id * Real.sqrt τ * Δ i := by
    intro i R_i
    let m_i : ℝ → Space (d + 1) := fun t => retainedCentroid (sliceInCube K i t)
    have hm_meas : Measurable m_i := measurable_retainedCentroid_slice_vec hKm hsub i
    have hm_sq_bd : ∀ t ∈ Ioo (-1 : ℝ) 1, sqNorm (m_i t) ≤ 4 * τ := fun t ht => by
      have h1 := sliceTestVec_sqNorm_le (sliceInCube_isClosed hKcl i t).measurableSet
        (sliceInCube_subset_cube hsub i t) hτ0 (by linarith) (by norm_num : (0 : ℝ) < 1) (hge i t ht)
        continuous_id (fun _ => rfl) (fun x hx => abs_le.mpr hx)
      rw [sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i t).measurableSet
        (sliceInCube_subset_cube hsub i t)] at h1
      simpa using h1
    have hm_sq_int : Integrable (fun t => sqNorm (m_i t)) Inputs.unifInterval :=
      Integrable.of_bound ((continuous_sqNorm (d + 1)).measurable.comp hm_meas).aestronglyMeasurable
        (4 * τ) (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact hm_sq_bd t ht)
    obtain ⟨b, v, haff⟩ := hμ₃_aff (d + 1) m_i hm_meas.aestronglyMeasurable hm_sq_int
    let V : ℝ → ℝ := fun r => -Real.log (volFrac (sliceInCube K i r))
    have hV_m : Measurable V := (measurable_volFrac_slice hKm hsub i).log.neg
    have hμ₃_pts : ∀ᵐ p ∂μ₃, p.1 ∈ Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1 ∧ (p.1 + p.2) / 2 ∈ Ioo (-1 : ℝ) 1 := by
      filter_upwards [hμ₃_ext] with p hp
      refine ⟨?_, ?_, ?_⟩
      · simpa using hp 0 (by norm_num)
      · have := hp 1 (by norm_num); convert this using 1; ring
      · have := hp (1 / 2) (by norm_num); convert this using 1; ring
    have hmid_int_lhs : Integrable (fun p : ℝ × ℝ => sqNorm (m_i p.1 + m_i p.2 - (2 : ℝ) • m_i ((p.1 + p.2) / 2))) μ₃ := by
      have hmeas : Measurable (fun p : ℝ × ℝ => sqNorm (m_i p.1 + m_i p.2 - (2 : ℝ) • m_i ((p.1 + p.2) / 2))) :=
        (continuous_sqNorm (d + 1)).measurable.comp
          (((hm_meas.comp measurable_fst).add (hm_meas.comp measurable_snd)).sub
            (Measurable.const_smul (hm_meas.comp ((measurable_fst.add measurable_snd).div_const 2)) (2 : ℝ)))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (72 * τ) (hμ₃_pts.mono fun p ⟨hp1, hp2, hpo⟩ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h1 : sqNorm (m_i p.1 + m_i p.2 - (2 : ℝ) • m_i ((p.1 + p.2) / 2)) ≤
          3 * sqNorm (m_i p.1) + 3 * sqNorm (m_i p.2) + 12 * sqNorm (m_i ((p.1 + p.2) / 2)) := by
        unfold sqNorm; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg (m_i p.1 j - m_i p.2 j), sq_nonneg (m_i p.1 j + 2 * m_i ((p.1 + p.2) / 2) j),
          sq_nonneg (m_i p.2 j + 2 * m_i ((p.1 + p.2) / 2) j)]
      linarith [hm_sq_bd p.1 hp1, hm_sq_bd p.2 hp2, hm_sq_bd ((p.1 + p.2) / 2) hpo]
    have hγ_int : Integrable (fun p : ℝ × ℝ => (V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2)) μ₃ := by
      have hmeas : Measurable (fun p : ℝ × ℝ => (V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2)) :=
        (((hV_m.comp measurable_fst).add (hV_m.comp measurable_snd)).div_const 2).sub
          (hV_m.comp ((measurable_fst.add measurable_snd).div_const 2))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * τ) (hμ₃_pts.mono fun p ⟨hp1, hp2, _⟩ => ?_)
      have h := hmid_bds hKcl hKcv hsub hτ0 hτ1 hge i hp1 hp2
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2.1
    have haff_unif : (∫ t, sqNorm (m_i t - b - t • v) ∂Inputs.unifInterval) ≤
        2048000 * C₃ * Real.sqrt τ * Δ i := by
      have h1 : (∫ p, sqNorm (m_i p.1 + m_i p.2 - (2 : ℝ) • m_i ((p.1 + p.2) / 2)) ∂μ₃) ≤
          1024000 * Real.sqrt τ * ∫ p, ((V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2)) ∂μ₃ := by
        rw [← integral_const_mul]
        refine integral_mono_ae hmid_int_lhs (hγ_int.const_mul _) (hμ₃_pts.mono fun p ⟨hp1, hp2, _⟩ => ?_)
        exact (hmid_bds hKcl hKcv hsub hτ0 hτ1 hge i hp1 hp2).2.2.2.1
      have h2 := hEγ_le i
      have h3 : (∫ p, sqNorm (m_i p.1 + m_i p.2 - (2 : ℝ) • m_i ((p.1 + p.2) / 2)) ∂μ₃) ≤
          2048000 * Real.sqrt τ * Δ i := by
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1024000 * Real.sqrt τ)
        linarith
      calc (∫ t, sqNorm (m_i t - b - t • v) ∂Inputs.unifInterval)
          ≤ C₃ * (∫ p, sqNorm (m_i p.1 + m_i p.2 - (2 : ℝ) • m_i ((p.1 + p.2) / 2)) ∂μ₃) := haff
        _ ≤ C₃ * (2048000 * Real.sqrt τ * Δ i) := mul_le_mul_of_nonneg_left h3 hC₃pos.le
        _ = 2048000 * C₃ * Real.sqrt τ * Δ i := by ring
    -- Pass from `unifInterval` to `ρ_i = (law (unif K)).map (· i)` (density ≤ 2), then apply optimal regression!
    let ρ : Measure ℝ := (law (unif K)).map (fun y : Space (d + 2) => y i)
    have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_map_local (measurable_pi_apply i)
    have hρ_supp : ∀ᵐ t ∂ρ, t ∈ Icc (-1 : ℝ) 1 := by
      have hae_Q : ∀ᵐ y ∂(law (unif K)), y ∈ cube (d + 2) := (ae_law_unif_mem hKm).mono fun y hy => hsub hy
      rw [ae_iff]; change ρ (Icc (-1 : ℝ) 1)ᶜ = 0
      rw [Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl]
      exact measure_mono_null (fun y hy => fun hyQ => hy ((Witnesses.cube_eq_pi (d + 2) ▸ hyQ) i (mem_univ i)))
        (ae_iff.mp hae_Q)
    have hρ_mean : (∫ t, t ∂ρ) = meanY K i := by
      have h1 := hpush_eval i id 1 measurable_id (fun t ht => abs_le.mpr ht)
      simp only [id_eq] at h1; rw [h1]
      change sliceTestVec id K i = retainedCentroid K i
      exact congrFun (sliceTestVec_id_eq_retainedCentroid hKm hsub) i
    have hρ_var : (∫ t, (t - meanY K i) ^ 2 ∂ρ) = varY K i := by
      rw [hpush_eval i (fun t => (t - meanY K i) ^ 2) 9 ((measurable_id.sub measurable_const).pow_const 2)
        (fun t ht => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i)
          have h2 : |t - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          nlinarith [abs_nonneg (t - meanY K i)])]
      unfold varY covY; congr 1; ext y; ring
    have hρ_bStar : ∀ j : Fin (d + 1), (∫ t, m_i t j ∂ρ) = meanY K (i.succAbove j) := by
      intro j
      rw [hpush_eval i (fun t => m_i t j) 1 ((measurable_pi_apply j).comp hm_meas)
        (fun t _ => retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i t).measurableSet
          (sliceInCube_subset_cube hsub i t) j)]
      have hc := hcond_moment i id 1 continuous_id (fun t ht => abs_le.mpr ht) (fun _ => 1) 1 measurable_const
        (fun _ _ => by norm_num) j
      simp only [one_mul, id_eq] at hc
      have hst : (fun y : Space (d + 2) => sliceTestVec id (sliceInCube K i (y i)) j) = fun y => m_i (y i) j := by
        ext y; exact congrFun (sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i (y i)).measurableSet
          (sliceInCube_subset_cube hsub i (y i))) j
      rw [hst] at hc
      rw [← hc]
      change sliceTestVec id K (i.succAbove j) = retainedCentroid K (i.succAbove j)
      exact congrFun (sliceTestVec_id_eq_retainedCentroid hKm hsub) (i.succAbove j)
    have hρ_vStar : ∀ j : Fin (d + 1), (∫ t, (t - meanY K i) * m_i t j ∂ρ) = covY K i (i.succAbove j) := by
      intro j
      rw [hpush_eval i (fun t => (t - meanY K i) * m_i t j) 3
        ((measurable_id.sub measurable_const).mul ((measurable_pi_apply j).comp hm_meas))
        (fun t ht => by
          rw [abs_mul]
          have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i)
          have h2 : |t - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have h3 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i t).measurableSet
            (sliceInCube_subset_cube hsub i t) j
          nlinarith [abs_nonneg (t - meanY K i), abs_nonneg (m_i t j)])]
      have hc := hcond_moment i id 1 continuous_id (fun t ht => abs_le.mpr ht) (fun t => t - meanY K i) 3
        (measurable_id.sub measurable_const) (fun t ht => by
          have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i)
          exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) j
      have hst : (fun y : Space (d + 2) => (y i - meanY K i) * sliceTestVec id (sliceInCube K i (y i)) j) =
          fun y => (y i - meanY K i) * m_i (y i) j := by
        ext y; congr 1; exact congrFun (sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i (y i)).measurableSet
          (sliceInCube_subset_cube hsub i (y i))) j
      rw [hst] at hc; rw [← hc]
      -- Note `∫ (y i - meanY K i) * (y k - meanY K k) = ∫ (y i - meanY K i) * y k` since `∫ (y i - meanY K i) = 0`!
      unfold covY
      have hae_Q : ∀ᵐ y ∂(law (unif K)), y ∈ cube (d + 2) := (ae_law_unif_mem hKm).mono fun y hy => hsub hy
      have hi1 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * y (i.succAbove j)) (law (unif K)) :=
        Integrable.of_bound (((continuous_apply i).sub continuous_const).mul
          (continuous_apply (i.succAbove j))).aestronglyMeasurable 3
          (hae_Q.mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i)
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            have hy2 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) (i.succAbove j) (mem_univ _)
            have ha1 : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩
            have ha2 : |y (i.succAbove j)| ≤ 1 := abs_le.mpr hy2
            nlinarith [abs_nonneg (y i - meanY K i), abs_nonneg (y (i.succAbove j))])
      have hi2 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * meanY K (i.succAbove j)) (law (unif K)) :=
        (Integrable.of_bound ((continuous_apply i).sub continuous_const).aestronglyMeasurable 3
          (hae_Q.mono fun y hy => by
            change |y i - meanY K i| ≤ 3
            have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i)
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            exact abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩)).mul_const _
      have hrew : (fun y : Space (d + 2) => (y i - meanY K i) * (y (i.succAbove j) - meanY K (i.succAbove j))) =
          fun y => (y i - meanY K i) * y (i.succAbove j) - (y i - meanY K i) * meanY K (i.succAbove j) := by
        ext y; ring
      have hmean0 : (∫ y, (y i - meanY K i) ∂(law (unif K))) = 0 := by
        have hiy : Integrable (fun y : Space (d + 2) => y i) (law (unif K)) :=
          Integrable.of_bound (continuous_apply i).aestronglyMeasurable 1
            (hae_Q.mono fun y hy => by rw [Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)))
        rw [integral_sub hiy (integrable_const _)]
        have huniv : (law (unif K)).real Set.univ = 1 := by simp [Measure.real]
        have hme : (∫ y, y i ∂(law (unif K))) = meanY K i := congrFun (sliceTestVec_id_eq_retainedCentroid hKm hsub) i
        simp only [integral_const, smul_eq_mul, huniv, one_mul, hme, sub_self]
      rw [hrew, integral_sub hi1 hi2, integral_mul_const, hmean0, zero_mul, sub_zero]
      rfl
    have hopt := optimal_affine_regression_le hρ_supp hm_meas
      ⟨1, fun t _ j => retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i t).measurableSet
        (sliceInCube_subset_cube hsub i t) j⟩ b v (by rw [hρ_mean, hρ_var]; linarith [(hmarg_law.2.2.2.2.2.2.1 i).1])
    simp only [hρ_mean, hρ_var] at hopt
    have hopt_lhs : (∫ t, sqNorm (m_i t - (fun j => ∫ s, m_i s j ∂ρ) -
        (t - meanY K i) • (fun j => (∫ s, (s - meanY K i) * m_i s j ∂ρ) / varY K i)) ∂ρ) =
        ∫ y, sqNorm (R_i (y i)) ∂(law (unif K)) := by
      have hfun : (fun t => sqNorm (m_i t - (fun j => ∫ s, m_i s j ∂ρ) -
          (t - meanY K i) • (fun j => (∫ s, (s - meanY K i) * m_i s j ∂ρ) / varY K i))) =
          fun t => sqNorm (R_i t) := by
        ext t; unfold sqNorm; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hρ_bStar j, hρ_vStar j, R_i]; rfl
      rw [hfun]
      have hRm : Measurable (fun t => sqNorm (R_i t)) := by
        unfold sqNorm R_i
        exact Finset.measurable_sum Finset.univ fun j _ =>
          ((((measurable_pi_apply j).comp hm_meas).sub measurable_const).sub
            ((measurable_id.sub measurable_const).mul measurable_const)).pow_const 2
      dsimp only [ρ]
      exact integral_map (measurable_pi_apply i).aemeasurable hRm.aestronglyMeasurable
    have hopt_rhs_le : (∫ t, sqNorm (m_i t - b - t • v) ∂ρ) ≤
        2 * ∫ t, sqNorm (m_i t - b - t • v) ∂Inputs.unifInterval := by
      have hΦm : Measurable (fun t => sqNorm (m_i t - b - t • v)) :=
        (continuous_sqNorm (d + 1)).measurable.comp
          ((hm_meas.sub measurable_const).sub (measurable_id.smul measurable_const))
      have hΦbd : ∃ M : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, |sqNorm (m_i t - b - t • v)| ≤ M := by
        refine ⟨∑ j : Fin (d + 1), (1 + |b j| + |v j|) ^ 2, fun t ht => ?_⟩
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [← sq_abs]
        have h1 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i t).measurableSet
          (sliceInCube_subset_cube hsub i t) j
        have h2 : |t| ≤ 1 := abs_le.mpr ht
        have h3 : |m_i t j - b j - t * v j| ≤ 1 + |b j| + |v j| := by
          have htv : |t * v j| ≤ |v j| := by rw [abs_mul]; nlinarith [abs_nonneg (v j)]
          linarith [abs_sub (m_i t j - b j) (t * v j), abs_sub (m_i t j) (b j)]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      obtain ⟨MΦ, hMΦ⟩ := hΦbd
      rw [hpush_eval i _ MΦ hΦm hMΦ,
        integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht)) _ hΦm ⟨MΦ, hMΦ⟩,
        ← integral_const_mul, ← integral_const_mul]
      have hi1 : Integrable (fun t => (volFrac K)⁻¹ * (volFrac (sliceInCube K i t) * sqNorm (m_i t - b - t • v)))
          Inputs.unifInterval :=
        Integrable.of_bound
          ((measurable_const.mul ((measurable_volFrac_slice hKm hsub i).mul hΦm)).aestronglyMeasurable) (2 * max MΦ 0)
          (ae_unifInterval_mem.mono fun t ht => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp_pos), abs_of_nonneg (volFrac_nonneg _)]
            have h1 : (volFrac K)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp_pos (by norm_num)]; linarith
            have h2 := volFrac_le_one (sliceInCube_subset_cube hsub i t)
            have h3 : |sqNorm (m_i t - b - t • v)| ≤ max MΦ 0 :=
              (hMΦ t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left MΦ 0)
            have h4 : volFrac (sliceInCube K i t) * |sqNorm (m_i t - b - t • v)| ≤ max MΦ 0 :=
              (mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
            exact mul_le_mul h1 h4 (mul_nonneg (volFrac_nonneg _) (abs_nonneg _)) (by norm_num))
      have hi2 : Integrable (fun t => 2 * sqNorm (m_i t - b - t • v)) Inputs.unifInterval :=
        (Integrable.of_bound hΦm.aestronglyMeasurable (max MΦ 0)
          (ae_unifInterval_mem.mono fun t ht => by
            rw [Real.norm_eq_abs]; exact (hMΦ t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _))).const_mul 2
      refine integral_mono_ae hi1 hi2 (ae_unifInterval_mem.mono fun t ht => ?_)
      dsimp only
      have hrew : (volFrac K)⁻¹ * (volFrac (sliceInCube K i t) * sqNorm (m_i t - b - t • v)) =
          (volFrac (sliceInCube K i t) / volFrac K) * sqNorm (m_i t - b - t • v) := by field_simp [hp_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (hdens_bounds i t ht).2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hopt_lhs] at hopt
    calc (∫ y, sqNorm (R_i (y i)) ∂(law (unif K)))
        ≤ 2 * (2048000 * C₃ * Real.sqrt τ * Δ i) := by linarith [hopt, hopt_rhs_le, haff_unif]
      _ = C_id * Real.sqrt τ * Δ i := by dsimp only [C_id]; ring
  -- (B) Bound `∫ p, sqNorm (m_i p.1 - m_i p.2) ∂μ₃` using `hreg_id`!
  have hmdiff_mu3 : ∀ i : Fin (d + 2),
      let m_i : ℝ → Space (d + 1) := fun t => retainedCentroid (sliceInCube K i t)
      (∫ p, sqNorm (m_i p.1 - m_i p.2) ∂μ₃) ≤
        192 * (∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) + 12 * C_id * Real.sqrt τ * Δ i := by
    intro i m_i
    let vStar : Space (d + 1) := fun j => covY K i (i.succAbove j) / varY K i
    let R_i : ℝ → Space (d + 1) := fun t j =>
      m_i t j - meanY K (i.succAbove j) - (t - meanY K i) * vStar j
    have hm_meas : Measurable m_i := measurable_retainedCentroid_slice_vec hKm hsub i
    have hRm : Measurable (fun t => sqNorm (R_i t)) := by
      unfold sqNorm R_i
      exact Finset.measurable_sum Finset.univ fun j _ =>
        ((((measurable_pi_apply j).comp hm_meas).sub measurable_const).sub
          ((measurable_id.sub measurable_const).mul measurable_const)).pow_const 2
    have hRbd : ∃ MR : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, |sqNorm (R_i t)| ≤ MR := by
      refine ⟨∑ j : Fin (d + 1), (1 + |meanY K (i.succAbove j)| + 3 * |vStar j|) ^ 2, fun t ht => ?_⟩
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [R_i]; rw [← sq_abs]
      have h1 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i t).measurableSet
        (sliceInCube_subset_cube hsub i t) j
      have hm := abs_le.mp (hmarg_law.2.2.2.2.1 i)
      have htm : |t - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h3 : |m_i t j - meanY K (i.succAbove j) - (t - meanY K i) * vStar j| ≤
          1 + |meanY K (i.succAbove j)| + 3 * |vStar j| := by
        have htv : |(t - meanY K i) * vStar j| ≤ 3 * |vStar j| := by rw [abs_mul]; nlinarith [abs_nonneg (vStar j)]
        linarith [abs_sub (m_i t j - meanY K (i.succAbove j)) ((t - meanY K i) * vStar j),
          abs_sub (m_i t j) (meanY K (i.succAbove j))]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    obtain ⟨MR, hMR⟩ := hRbd
    have hR_unif : (∫ t, sqNorm (R_i t) ∂Inputs.unifInterval) ≤ 2 * C_id * Real.sqrt τ * Δ i := by
      have hlaw := hreg_id i
      dsimp only at hlaw
      rw [integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht))
        (fun t => sqNorm (R_i t)) hRm ⟨MR, hMR⟩, ← integral_const_mul] at hlaw
      have hi1 : Integrable (fun t => (1 / 2 : ℝ) * sqNorm (R_i t)) Inputs.unifInterval :=
        (Integrable.of_bound hRm.aestronglyMeasurable (max MR 0) (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs]; exact (hMR t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _))).const_mul _
      have hi2 : Integrable (fun t => (volFrac K)⁻¹ * (volFrac (sliceInCube K i t) * sqNorm (R_i t))) Inputs.unifInterval :=
        Integrable.of_bound
          ((measurable_const.mul ((measurable_volFrac_slice hKm hsub i).mul hRm)).aestronglyMeasurable) (2 * max MR 0)
          (ae_unifInterval_mem.mono fun t ht => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp_pos), abs_of_nonneg (volFrac_nonneg _)]
            have h1 : (volFrac K)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp_pos (by norm_num)]; linarith
            have h2 := volFrac_le_one (sliceInCube_subset_cube hsub i t)
            have h3 : |sqNorm (R_i t)| ≤ max MR 0 :=
              (hMR t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left MR 0)
            have h4 : volFrac (sliceInCube K i t) * |sqNorm (R_i t)| ≤ max MR 0 :=
              (mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
            exact mul_le_mul h1 h4 (mul_nonneg (volFrac_nonneg _) (abs_nonneg _)) (by norm_num))
      have hle : (1 / 2 : ℝ) * (∫ t, sqNorm (R_i t) ∂Inputs.unifInterval) ≤
          ∫ t, (volFrac K)⁻¹ * (volFrac (sliceInCube K i t) * sqNorm (R_i t)) ∂Inputs.unifInterval := by
        rw [← integral_const_mul]
        refine integral_mono_ae hi1 hi2 (ae_unifInterval_mem.mono fun t ht => ?_)
        dsimp only
        have hrew : (volFrac K)⁻¹ * (volFrac (sliceInCube K i t) * sqNorm (R_i t)) =
            (volFrac (sliceInCube K i t) / volFrac K) * sqNorm (R_i t) := by field_simp [hp_pos.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (hdens_bounds i t ht).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    have hμ₃_pts : ∀ᵐ p ∂μ₃, p.1 ∈ Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1 := by
      filter_upwards [hμ₃_ext] with p hp
      exact ⟨by simpa using hp 0 (by norm_num), by have := hp 1 (by norm_num); convert this using 1; ring⟩
    have hi_diff : Integrable (fun p : ℝ × ℝ => sqNorm (m_i p.1 - m_i p.2)) μ₃ :=
      Integrable.of_bound
        ((continuous_sqNorm (d + 1)).measurable.comp
          ((hm_meas.comp measurable_fst).sub (hm_meas.comp measurable_snd))).aestronglyMeasurable
        (4 * ((d + 1 : ℕ) : ℝ)) (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          calc sqNorm (m_i p.1 - m_i p.2) ≤ ∑ _j : Fin (d + 1), (4 : ℝ) := Finset.sum_le_sum fun j _ => by
                have h1 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i p.1).measurableSet
                  (sliceInCube_subset_cube hsub i p.1) j
                have h2 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i p.2).measurableSet
                  (sliceInCube_subset_cube hsub i p.2) j
                simp only [Pi.sub_apply]; rw [← sq_abs]
                have hd : |m_i p.1 j - m_i p.2 j| ≤ 2 := (abs_sub _ _).trans (by linarith)
                nlinarith [abs_nonneg (m_i p.1 j - m_i p.2 j)]
            _ = 4 * ((d + 1 : ℕ) : ℝ) := by simp [mul_comm])
    have hi_R1 : Integrable (fun p : ℝ × ℝ => sqNorm (R_i p.1)) μ₃ :=
      Integrable.of_bound (hRm.comp measurable_fst).aestronglyMeasurable (max MR 0)
        (hμ₃_pts.mono fun p ⟨hp1, _⟩ => by rw [Real.norm_eq_abs]; exact (hMR p.1 ⟨hp1.1.le, hp1.2.le⟩).trans (le_max_left _ _))
    have hi_R2 : Integrable (fun p : ℝ × ℝ => sqNorm (R_i p.2)) μ₃ :=
      Integrable.of_bound (hRm.comp measurable_snd).aestronglyMeasurable (max MR 0)
        (hμ₃_pts.mono fun p ⟨_, hp2⟩ => by rw [Real.norm_eq_abs]; exact (hMR p.2 ⟨hp2.1.le, hp2.2.le⟩).trans (le_max_left _ _))
    have hpt : ∀ᵐ p ∂μ₃, sqNorm (m_i p.1 - m_i p.2) ≤
        12 * sqNorm vStar + 3 * sqNorm (R_i p.1) + 3 * sqNorm (R_i p.2) := by
      filter_upwards [hμ₃_pts] with p ⟨hp1, hp2⟩
      have hst : (p.1 - p.2) ^ 2 ≤ 4 := by
        rw [← sq_abs]; have h : |p.1 - p.2| ≤ 2 := abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
        nlinarith [abs_nonneg (p.1 - p.2)]
      unfold sqNorm; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have heq : (m_i p.1 - m_i p.2) j = (p.1 - p.2) * vStar j + R_i p.1 j - R_i p.2 j := by
        simp only [Pi.sub_apply, R_i]; ring
      rw [heq]
      have h3 : ((p.1 - p.2) * vStar j + R_i p.1 j - R_i p.2 j) ^ 2 ≤
          3 * ((p.1 - p.2) * vStar j) ^ 2 + 3 * (R_i p.1 j) ^ 2 + 3 * (R_i p.2 j) ^ 2 := by
        nlinarith [sq_nonneg ((p.1 - p.2) * vStar j - R_i p.1 j),
          sq_nonneg ((p.1 - p.2) * vStar j + R_i p.2 j), sq_nonneg (R_i p.1 j + R_i p.2 j)]
      have h4 : ((p.1 - p.2) * vStar j) ^ 2 ≤ 4 * (vStar j) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hst (sq_nonneg _)
      linarith
    have hI1 : (∫ p, sqNorm (R_i p.1) ∂μ₃) = ∫ t, sqNorm (R_i t) ∂Inputs.unifInterval := by
      rw [← hμ₃_fst, integral_map measurable_fst.aemeasurable hRm.aestronglyMeasurable]
    have hI2 : (∫ p, sqNorm (R_i p.2) ∂μ₃) = ∫ t, sqNorm (R_i t) ∂Inputs.unifInterval := by
      rw [← hμ₃_snd, integral_map measurable_snd.aemeasurable hRm.aestronglyMeasurable]
    have hi_cR1 : Integrable (fun p : ℝ × ℝ => 12 * sqNorm vStar + 3 * sqNorm (R_i p.1)) μ₃ :=
      (integrable_const _).add (hi_R1.const_mul 3)
    have hi_tot : Integrable (fun p : ℝ × ℝ => (12 * sqNorm vStar + 3 * sqNorm (R_i p.1)) + 3 * sqNorm (R_i p.2)) μ₃ :=
      hi_cR1.add (hi_R2.const_mul 3)
    have hmono := integral_mono_ae hi_diff hi_tot hpt
    rw [integral_add hi_cR1 (hi_R2.const_mul 3),
      integral_add (integrable_const _) (hi_R1.const_mul 3), integral_const_mul, integral_const_mul,
      integral_const_mul, hI1, hI2] at hmono
    have huniv : μ₃.real Set.univ = 1 := by simp [Measure.real]
    simp only [integral_const, smul_eq_mul, huniv, one_mul] at hmono
    have hv_sq : sqNorm vStar ≤ 16 * ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2 := by
      unfold sqNorm; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [vStar]; rw [div_pow]
      have hv1 : (1 / 4 : ℝ) ≤ varY K i := (hmarg_law.2.2.2.2.2.2.1 i).1
      have hv2 : (1 / 16 : ℝ) ≤ (varY K i) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (covY K i (i.succAbove j))]
    linarith
  -- (C) Optimal affine regression for `h_i` (`testH`) on every coordinate `i`:
  have hreg_h : ∀ i : Fin (d + 2),
      let R_hi : ℝ → Space (d + 1) := fun t j =>
        sliceTestVec testH (sliceInCube K i t) j - meanH K (i.succAbove j) -
          (t - meanY K i) * (covHY K (i.succAbove j) i / varY K i)
      (∫ y, sqNorm (R_hi (y i)) ∂(law (unif K))) ≤
        C_h * Real.sqrt τ * (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) := by
    intro i R_hi
    let m_i : ℝ → Space (d + 1) := fun t => retainedCentroid (sliceInCube K i t)
    let h_i : ℝ → Space (d + 1) := fun t => sliceTestVec testH (sliceInCube K i t)
    have hh_meas : Measurable h_i := measurable_sliceTestVec hKm hsub i testH_continuous
    have hm_meas : Measurable m_i := measurable_retainedCentroid_slice_vec hKm hsub i
    have hh_sq_bd : ∀ t ∈ Ioo (-1 : ℝ) 1, sqNorm (h_i t) ≤ 1600 * τ := fun t ht => by
      have h1 := sliceTestVec_sqNorm_le (sliceInCube_isClosed hKcl i t).measurableSet
        (sliceInCube_subset_cube hsub i t) hτ0 (by linarith) (by norm_num : (0 : ℝ) < 20) (hge i t ht)
        testH_continuous testH_odd (fun x _ => testH_abs_le x)
      linarith
    have hh_sq_int : Integrable (fun t => sqNorm (h_i t)) Inputs.unifInterval :=
      Integrable.of_bound ((continuous_sqNorm (d + 1)).measurable.comp hh_meas).aestronglyMeasurable
        (1600 * τ) (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact hh_sq_bd t ht)
    obtain ⟨b, v, haff⟩ := hμ₃_aff (d + 1) h_i hh_meas.aestronglyMeasurable hh_sq_int
    let V : ℝ → ℝ := fun r => -Real.log (volFrac (sliceInCube K i r))
    have hV_m : Measurable V := (measurable_volFrac_slice hKm hsub i).log.neg
    have hμ₃_pts : ∀ᵐ p ∂μ₃, p.1 ∈ Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1 ∧ (p.1 + p.2) / 2 ∈ Ioo (-1 : ℝ) 1 ∧
        (∀ u ∈ Icc (-1 : ℝ) 2, p.1 + u * (p.2 - p.1) ∈ Ioo (-1 : ℝ) 1) := by
      filter_upwards [hμ₃_ext] with p hp
      exact ⟨by simpa using hp 0 (by norm_num),
        by have := hp 1 (by norm_num); convert this using 1; ring,
        by have := hp (1 / 2) (by norm_num); convert this using 1; ring, hp⟩
    have hmid_int_lhs : Integrable (fun p : ℝ × ℝ => sqNorm (h_i p.1 + h_i p.2 - (2 : ℝ) • h_i ((p.1 + p.2) / 2))) μ₃ := by
      have hmeas : Measurable (fun p : ℝ × ℝ => sqNorm (h_i p.1 + h_i p.2 - (2 : ℝ) • h_i ((p.1 + p.2) / 2))) :=
        (continuous_sqNorm (d + 1)).measurable.comp
          (((hh_meas.comp measurable_fst).add (hh_meas.comp measurable_snd)).sub
            (Measurable.const_smul (hh_meas.comp ((measurable_fst.add measurable_snd).div_const 2)) (2 : ℝ)))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (28800 * τ) (hμ₃_pts.mono fun p ⟨hp1, hp2, hpo, _⟩ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h1 : sqNorm (h_i p.1 + h_i p.2 - (2 : ℝ) • h_i ((p.1 + p.2) / 2)) ≤
          3 * sqNorm (h_i p.1) + 3 * sqNorm (h_i p.2) + 12 * sqNorm (h_i ((p.1 + p.2) / 2)) := by
        unfold sqNorm; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg (h_i p.1 j - h_i p.2 j), sq_nonneg (h_i p.1 j + 2 * h_i ((p.1 + p.2) / 2) j),
          sq_nonneg (h_i p.2 j + 2 * h_i ((p.1 + p.2) / 2) j)]
      linarith [hh_sq_bd p.1 hp1, hh_sq_bd p.2 hp2, hh_sq_bd ((p.1 + p.2) / 2) hpo]
    have hγ_int : Integrable (fun p : ℝ × ℝ => (V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2)) μ₃ := by
      have hmeas : Measurable (fun p : ℝ × ℝ => (V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2)) :=
        (((hV_m.comp measurable_fst).add (hV_m.comp measurable_snd)).div_const 2).sub
          (hV_m.comp ((measurable_fst.add measurable_snd).div_const 2))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * τ) (hμ₃_pts.mono fun p ⟨hp1, hp2, _, _⟩ => ?_)
      have h := hmid_bds hKcl hKcv hsub hτ0 hτ1 hge i hp1 hp2
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2.1
    have hmd_int : Integrable (fun p : ℝ × ℝ => sqNorm (m_i p.1 - m_i p.2)) μ₃ :=
      Integrable.of_bound
        ((continuous_sqNorm (d + 1)).measurable.comp
          ((hm_meas.comp measurable_fst).sub (hm_meas.comp measurable_snd))).aestronglyMeasurable
        (4 * ((d + 1 : ℕ) : ℝ)) (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          calc sqNorm (m_i p.1 - m_i p.2) ≤ ∑ _j : Fin (d + 1), (4 : ℝ) := Finset.sum_le_sum fun j _ => by
                have h1 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i p.1).measurableSet
                  (sliceInCube_subset_cube hsub i p.1) j
                have h2 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i p.2).measurableSet
                  (sliceInCube_subset_cube hsub i p.2) j
                simp only [Pi.sub_apply]; rw [← sq_abs]
                have hd : |m_i p.1 j - m_i p.2 j| ≤ 2 := (abs_sub _ _).trans (by linarith)
                nlinarith [abs_nonneg (m_i p.1 j - m_i p.2 j)]
            _ = 4 * ((d + 1 : ℕ) : ℝ) := by simp [mul_comm])
    have haff_unif : (∫ t, sqNorm (h_i t - b - t • v) ∂Inputs.unifInterval) ≤
        (C_h / 2) * Real.sqrt τ * (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) := by
      have h1 : (∫ p, sqNorm (h_i p.1 + h_i p.2 - (2 : ℝ) • h_i ((p.1 + p.2) / 2)) ∂μ₃) ≤
          (10 ^ 8 * τ) * (∫ p, sqNorm (m_i p.1 - m_i p.2) ∂μ₃) +
          (C_mid * Real.sqrt τ) * (∫ p, ((V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2)) ∂μ₃) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hmd_int.const_mul _) (hγ_int.const_mul _)]
        refine integral_mono_ae hmid_int_lhs ((hmd_int.const_mul _).add (hγ_int.const_mul _))
          (hμ₃_pts.mono fun p ⟨hp1, hp2, _, hext⟩ => ?_)
        have h := (hmid_bds hKcl hKcv hsub hτ0 hτ1 hge i hp1 hp2).2.2.2.2 hext
        linarith
      have hτ_le_sqrt : τ ≤ Real.sqrt τ := by
        have h1 : τ ≤ 1 := by linarith
        have h2 : τ ^ 2 ≤ τ := by nlinarith
        exact le_of_sq_le_sq (by rw [Real.sq_sqrt hτ0.le]; exact h2) (Real.sqrt_nonneg τ)
      have h2 := hmdiff_mu3 i
      have h3 := hEγ_le i
      set S_i := ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2
      have hSi_nn : 0 ≤ S_i := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hΔi_nn : 0 ≤ Δ i := (hmarg_curv.2.2.1 i).1
      have hterm1 : (10 ^ 8 * τ) * (∫ p, sqNorm (m_i p.1 - m_i p.2) ∂μ₃) ≤
          (10 ^ 8 * 192 + 10 ^ 8 * 12 * C_id) * Real.sqrt τ * (Δ i + S_i) := by
        have hmd_le : (∫ p, sqNorm (m_i p.1 - m_i p.2) ∂μ₃) ≤ 192 * S_i + 12 * C_id * Δ i := by
          have hsq1 : Real.sqrt τ ≤ 1 := by rw [Real.sqrt_le_one]; linarith
          have h4 : 12 * C_id * Real.sqrt τ * Δ i ≤ 12 * C_id * Δ i := by
            have : 0 ≤ 12 * C_id * Δ i := by positivity
            nlinarith
          linarith
        have hnn : 0 ≤ 192 * S_i + 12 * C_id * Δ i := by positivity
        calc (10 ^ 8 * τ) * (∫ p, sqNorm (m_i p.1 - m_i p.2) ∂μ₃)
            ≤ (10 ^ 8 * τ) * (192 * S_i + 12 * C_id * Δ i) := mul_le_mul_of_nonneg_left hmd_le (by positivity)
          _ ≤ (10 ^ 8 * Real.sqrt τ) * (192 * S_i + 12 * C_id * Δ i) :=
              mul_le_mul_of_nonneg_right (by linarith) hnn
          _ = 10 ^ 8 * 192 * (Real.sqrt τ * S_i) + 10 ^ 8 * 12 * C_id * (Real.sqrt τ * Δ i) := by ring
          _ ≤ (10 ^ 8 * 192 + 10 ^ 8 * 12 * C_id) * (Real.sqrt τ * (Δ i + S_i)) := by
              have : 0 ≤ Real.sqrt τ * Δ i := by positivity
              have : 0 ≤ Real.sqrt τ * S_i := by positivity
              have : 0 ≤ C_id := by positivity
              nlinarith
          _ = (10 ^ 8 * 192 + 10 ^ 8 * 12 * C_id) * Real.sqrt τ * (Δ i + S_i) := by ring
      have hterm2 : (C_mid * Real.sqrt τ) * (∫ p, ((V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2)) ∂μ₃) ≤
          (2 * C_mid) * Real.sqrt τ * (Δ i + S_i) := by
        calc (C_mid * Real.sqrt τ) * (∫ p, ((V p.1 + V p.2) / 2 - V ((p.1 + p.2) / 2)) ∂μ₃)
            ≤ (C_mid * Real.sqrt τ) * (2 * Δ i) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ (2 * C_mid) * Real.sqrt τ * (Δ i + S_i) := by
              have : 0 ≤ 2 * C_mid * Real.sqrt τ * S_i := by positivity
              linarith
      calc (∫ t, sqNorm (h_i t - b - t • v) ∂Inputs.unifInterval)
          ≤ C₃ * ((10 ^ 8 * 192 + 10 ^ 8 * 12 * C_id + 2 * C_mid) * Real.sqrt τ * (Δ i + S_i)) := by
            have htot : (∫ p, sqNorm (h_i p.1 + h_i p.2 - (2 : ℝ) • h_i ((p.1 + p.2) / 2)) ∂μ₃) ≤
                (10 ^ 8 * 192 + 10 ^ 8 * 12 * C_id + 2 * C_mid) * Real.sqrt τ * (Δ i + S_i) := by linarith
            exact haff.trans (mul_le_mul_of_nonneg_left htot hC₃pos.le)
        _ ≤ (C_h / 2) * Real.sqrt τ * (Δ i + S_i) := by
            dsimp only [C_h]
            have hnn : 0 ≤ Real.sqrt τ * (Δ i + S_i) := by positivity
            have hc_le : C₃ * (10 ^ 8 * 192 + 10 ^ 8 * 12 * C_id + 2 * C_mid) ≤
                2 * C₃ * (2 * 10 ^ 8 * 192 + 2 * C_mid + 2 * 10 ^ 8 * 12 * C_id) / 2 := by
              have : 0 ≤ C_id := by positivity
              nlinarith
            calc C₃ * ((10 ^ 8 * 192 + 10 ^ 8 * 12 * C_id + 2 * C_mid) * Real.sqrt τ * (Δ i + S_i))
                = (C₃ * (10 ^ 8 * 192 + 10 ^ 8 * 12 * C_id + 2 * C_mid)) * (Real.sqrt τ * (Δ i + S_i)) := by ring
              _ ≤ (2 * C₃ * (2 * 10 ^ 8 * 192 + 2 * C_mid + 2 * 10 ^ 8 * 12 * C_id) / 2) * (Real.sqrt τ * (Δ i + S_i)) :=
                  mul_le_mul_of_nonneg_right hc_le hnn
              _ = _ := by ring
    -- Apply optimal regression to `h_i` under `ρ = (law (unif K)).map (· i)`!
    let ρ : Measure ℝ := (law (unif K)).map (fun y : Space (d + 2) => y i)
    have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_map_local (measurable_pi_apply i)
    have hae_Q : ∀ᵐ y ∂(law (unif K)), y ∈ cube (d + 2) := (ae_law_unif_mem hKm).mono fun y hy => hsub hy
    have hρ_supp : ∀ᵐ t ∂ρ, t ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; change ρ (Icc (-1 : ℝ) 1)ᶜ = 0
      rw [Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl]
      exact measure_mono_null (fun y hy => fun hyQ => hy ((Witnesses.cube_eq_pi (d + 2) ▸ hyQ) i (mem_univ i)))
        (ae_iff.mp hae_Q)
    have hh_coord_bd : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j : Fin (d + 1), |h_i t j| ≤ 20 := fun t _ j =>
      sliceTestVec_coord_abs_le (sliceInCube_isClosed hKcl i t).measurableSet
        (sliceInCube_subset_cube hsub i t) (by norm_num) testH_continuous (fun x _ => testH_abs_le x) j
    have hρ_mean : (∫ t, t ∂ρ) = meanY K i := by
      have h1 := hpush_eval i id 1 measurable_id (fun t ht => abs_le.mpr ht)
      simp only [id_eq] at h1; rw [h1]
      change sliceTestVec id K i = retainedCentroid K i
      exact congrFun (sliceTestVec_id_eq_retainedCentroid hKm hsub) i
    have hρ_var : (∫ t, (t - meanY K i) ^ 2 ∂ρ) = varY K i := by
      rw [hpush_eval i (fun t => (t - meanY K i) ^ 2) 9 ((measurable_id.sub measurable_const).pow_const 2)
        (fun t ht => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i)
          have h2 : |t - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          nlinarith [abs_nonneg (t - meanY K i)])]
      unfold varY covY; congr 1; ext y; ring
    have hρ_bStar : ∀ j : Fin (d + 1), (∫ t, h_i t j ∂ρ) = meanH K (i.succAbove j) := by
      intro j
      rw [hpush_eval i (fun t => h_i t j) 20 ((measurable_pi_apply j).comp hh_meas) (fun t ht => hh_coord_bd t ht j)]
      have hc := hcond_moment i testH 20 testH_continuous (fun t _ => testH_abs_le t)
        (fun _ => 1) 1 measurable_const (fun _ _ => by norm_num) j
      simp only [one_mul] at hc; rw [← hc]; rfl
    have hρ_vStar : ∀ j : Fin (d + 1), (∫ t, (t - meanY K i) * h_i t j ∂ρ) = covHY K (i.succAbove j) i := by
      intro j
      rw [hpush_eval i (fun t => (t - meanY K i) * h_i t j) 60
        ((measurable_id.sub measurable_const).mul ((measurable_pi_apply j).comp hh_meas))
        (fun t ht => by
          rw [abs_mul]
          have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i)
          have h2 : |t - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have h3 := hh_coord_bd t ht j
          nlinarith [abs_nonneg (t - meanY K i), abs_nonneg (h_i t j)])]
      have hc := hcond_moment i testH 20 testH_continuous (fun t _ => testH_abs_le t)
        (fun t => t - meanY K i) 3 (measurable_id.sub measurable_const)
        (fun t ht => by have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i); exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) j
      rw [← hc]
      unfold covHY
      have hi1 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * testH (y (i.succAbove j))) (law (unif K)) :=
        Integrable.of_bound (((continuous_apply i).sub continuous_const).mul
          (testH_continuous.comp (continuous_apply _))).aestronglyMeasurable 60
          (hae_Q.mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i)
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            have ha1 : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩
            have ha2 := testH_abs_le (y (i.succAbove j))
            nlinarith [abs_nonneg (y i - meanY K i), abs_nonneg (testH (y (i.succAbove j)))])
      have hi2 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * meanH K (i.succAbove j)) (law (unif K)) :=
        (Integrable.of_bound ((continuous_apply i).sub continuous_const).aestronglyMeasurable 3
          (hae_Q.mono fun y hy => by
            change |y i - meanY K i| ≤ 3
            have h1 := abs_le.mp (hmarg_law.2.2.2.2.1 i)
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            exact abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩)).mul_const _
      have hrew : (fun y : Space (d + 2) => (testH (y (i.succAbove j)) - meanH K (i.succAbove j)) * (y i - meanY K i)) =
          fun y => (y i - meanY K i) * testH (y (i.succAbove j)) - (y i - meanY K i) * meanH K (i.succAbove j) := by
        ext y; ring
      have hmean0 : (∫ y, (y i - meanY K i) ∂(law (unif K))) = 0 := by
        have hiy : Integrable (fun y : Space (d + 2) => y i) (law (unif K)) :=
          Integrable.of_bound (continuous_apply i).aestronglyMeasurable 1
            (hae_Q.mono fun y hy => by rw [Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)))
        rw [integral_sub hiy (integrable_const _)]
        have huniv : (law (unif K)).real Set.univ = 1 := by simp [Measure.real]
        have hme : (∫ y, y i ∂(law (unif K))) = meanY K i := congrFun (sliceTestVec_id_eq_retainedCentroid hKm hsub) i
        simp only [integral_const, smul_eq_mul, huniv, one_mul, hme, sub_self]
      rw [hrew, integral_sub hi1 hi2, integral_mul_const, hmean0, zero_mul, sub_zero]
    have hopt := optimal_affine_regression_le hρ_supp hh_meas ⟨20, hh_coord_bd⟩ b v
      (by rw [hρ_mean, hρ_var]; linarith [(hmarg_law.2.2.2.2.2.2.1 i).1])
    simp only [hρ_mean, hρ_var] at hopt
    have hopt_lhs : (∫ t, sqNorm (h_i t - (fun j => ∫ s, h_i s j ∂ρ) -
        (t - meanY K i) • (fun j => (∫ s, (s - meanY K i) * h_i s j ∂ρ) / varY K i)) ∂ρ) =
        ∫ y, sqNorm (R_hi (y i)) ∂(law (unif K)) := by
      have hfun : (fun t => sqNorm (h_i t - (fun j => ∫ s, h_i s j ∂ρ) -
          (t - meanY K i) • (fun j => (∫ s, (s - meanY K i) * h_i s j ∂ρ) / varY K i))) =
          fun t => sqNorm (R_hi t) := by
        ext t; unfold sqNorm; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hρ_bStar j, hρ_vStar j, R_hi]; rfl
      rw [hfun]
      have hRm : Measurable (fun t => sqNorm (R_hi t)) := by
        unfold sqNorm R_hi
        exact Finset.measurable_sum Finset.univ fun j _ =>
          ((((measurable_pi_apply j).comp hh_meas).sub measurable_const).sub
            ((measurable_id.sub measurable_const).mul measurable_const)).pow_const 2
      dsimp only [ρ]
      exact integral_map (measurable_pi_apply i).aemeasurable hRm.aestronglyMeasurable
    have hopt_rhs_le : (∫ t, sqNorm (h_i t - b - t • v) ∂ρ) ≤
        2 * ∫ t, sqNorm (h_i t - b - t • v) ∂Inputs.unifInterval := by
      have hΦm : Measurable (fun t => sqNorm (h_i t - b - t • v)) :=
        (continuous_sqNorm (d + 1)).measurable.comp
          ((hh_meas.sub measurable_const).sub (measurable_id.smul measurable_const))
      have hΦbd : ∃ M : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, |sqNorm (h_i t - b - t • v)| ≤ M := by
        refine ⟨∑ j : Fin (d + 1), (20 + |b j| + |v j|) ^ 2, fun t ht => ?_⟩
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [← sq_abs]
        have h1 := hh_coord_bd t ht j
        have h2 : |t| ≤ 1 := abs_le.mpr ht
        have h3 : |h_i t j - b j - t * v j| ≤ 20 + |b j| + |v j| := by
          have htv : |t * v j| ≤ |v j| := by rw [abs_mul]; nlinarith [abs_nonneg (v j)]
          linarith [abs_sub (h_i t j - b j) (t * v j), abs_sub (h_i t j) (b j)]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      obtain ⟨MΦ, hMΦ⟩ := hΦbd
      rw [hpush_eval i _ MΦ hΦm hMΦ,
        integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht)) _ hΦm ⟨MΦ, hMΦ⟩,
        ← integral_const_mul, ← integral_const_mul]
      have hi1 : Integrable (fun t => (volFrac K)⁻¹ * (volFrac (sliceInCube K i t) * sqNorm (h_i t - b - t • v)))
          Inputs.unifInterval :=
        Integrable.of_bound
          ((measurable_const.mul ((measurable_volFrac_slice hKm hsub i).mul hΦm)).aestronglyMeasurable) (2 * max MΦ 0)
          (ae_unifInterval_mem.mono fun t ht => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp_pos), abs_of_nonneg (volFrac_nonneg _)]
            have h1 : (volFrac K)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp_pos (by norm_num)]; linarith
            have h2 := volFrac_le_one (sliceInCube_subset_cube hsub i t)
            have h3 : |sqNorm (h_i t - b - t • v)| ≤ max MΦ 0 :=
              (hMΦ t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left MΦ 0)
            have h4 : volFrac (sliceInCube K i t) * |sqNorm (h_i t - b - t • v)| ≤ max MΦ 0 :=
              (mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
            exact mul_le_mul h1 h4 (mul_nonneg (volFrac_nonneg _) (abs_nonneg _)) (by norm_num))
      have hi2 : Integrable (fun t => 2 * sqNorm (h_i t - b - t • v)) Inputs.unifInterval :=
        (Integrable.of_bound hΦm.aestronglyMeasurable (max MΦ 0)
          (ae_unifInterval_mem.mono fun t ht => by
            rw [Real.norm_eq_abs]; exact (hMΦ t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _))).const_mul 2
      refine integral_mono_ae hi1 hi2 (ae_unifInterval_mem.mono fun t ht => ?_)
      dsimp only
      have hrew : (volFrac K)⁻¹ * (volFrac (sliceInCube K i t) * sqNorm (h_i t - b - t • v)) =
          (volFrac (sliceInCube K i t) / volFrac K) * sqNorm (h_i t - b - t • v) := by field_simp [hp_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (hdens_bounds i t ht).2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hopt_lhs] at hopt
    calc (∫ y, sqNorm (R_hi (y i)) ∂(law (unif K)))
        ≤ 2 * ((C_h / 2) * Real.sqrt τ * (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2)) := by
          linarith [hopt, hopt_rhs_le, haff_unif]
      _ = C_h * Real.sqrt τ * (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) := by ring
  -- (D) Centroid movement bound in terms of `offSq` and `correctedTrace B K`!
  have hcent_move : (∑ i : Fin (d + 2), ∫ t, volFrac (sliceInCube K i t) *
      sqNorm (retainedCentroid (sliceInCube K i t) - fun j => retainedCentroid K (i.succAbove j))
      ∂Inputs.unifInterval) ≤ 8 * offSq + (4 * C_id) * Real.sqrt τ * correctedTrace B K := by
    have hper_i : ∀ i : Fin (d + 2),
        (∫ t, volFrac (sliceInCube K i t) *
          sqNorm (retainedCentroid (sliceInCube K i t) - fun j => retainedCentroid K (i.succAbove j))
          ∂Inputs.unifInterval) ≤
        8 * (∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) + 2 * C_id * Real.sqrt τ * Δ i := by
      intro i
      let m_i : ℝ → Space (d + 1) := fun t => retainedCentroid (sliceInCube K i t)
      let vStar : Space (d + 1) := fun j => covY K i (i.succAbove j) / varY K i
      let R_i : ℝ → Space (d + 1) := fun t j =>
        m_i t j - meanY K (i.succAbove j) - (t - meanY K i) * vStar j
      have hm_meas : Measurable m_i := measurable_retainedCentroid_slice_vec hKm hsub i
      have hΦm : Measurable (fun t => sqNorm (m_i t - fun j => retainedCentroid K (i.succAbove j))) :=
        (continuous_sqNorm (d + 1)).measurable.comp (hm_meas.sub measurable_const)
      have hΦbd : ∃ M : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, |sqNorm (m_i t - fun j => retainedCentroid K (i.succAbove j))| ≤ M := by
        refine ⟨4 * ((d + 1 : ℕ) : ℝ), fun t _ => ?_⟩
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc sqNorm (m_i t - fun j => retainedCentroid K (i.succAbove j))
            ≤ ∑ _j : Fin (d + 1), (4 : ℝ) := Finset.sum_le_sum fun j _ => by
              simp only [Pi.sub_apply]; rw [← sq_abs]
              have h1 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i t).measurableSet
                (sliceInCube_subset_cube hsub i t) j
              have h2 := retainedCentroid_coord_abs_le_one hKm hsub (i.succAbove j)
              have hd : |m_i t j - retainedCentroid K (i.succAbove j)| ≤ 2 := (abs_sub _ _).trans (by linarith)
              nlinarith [abs_nonneg (m_i t j - retainedCentroid K (i.succAbove j))]
          _ = 4 * ((d + 1 : ℕ) : ℝ) := by simp [mul_comm]
      have hlaw_eq : (∫ t, volFrac (sliceInCube K i t) *
          sqNorm (m_i t - fun j => retainedCentroid K (i.succAbove j)) ∂Inputs.unifInterval) =
          volFrac K * ∫ y, sqNorm (m_i (y i) - fun j => retainedCentroid K (i.succAbove j)) ∂(law (unif K)) := by
        rw [integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht)) _ hΦm hΦbd,
          ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
      rw [hlaw_eq]
      have hae_Q : ∀ᵐ y ∂(law (unif K)), y ∈ cube (d + 2) := (ae_law_unif_mem hKm).mono fun y hy => hsub hy
      have hI1 : Integrable (fun y : Space (d + 2) => sqNorm (m_i (y i) - fun j => retainedCentroid K (i.succAbove j)))
          (law (unif K)) := by
        obtain ⟨M, hM⟩ := hΦbd
        exact Integrable.of_bound (hΦm.comp (measurable_pi_apply i)).aestronglyMeasurable (max M 0)
          (hae_Q.mono fun y hy => by
            rw [Real.norm_eq_abs]
            exact (hM (y i) ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i))).trans (le_max_left _ _))
      have hI_var : Integrable (fun y : Space (d + 2) => 2 * (y i - meanY K i) ^ 2 * sqNorm vStar) (law (unif K)) :=
        Integrable.of_bound ((((continuous_apply i).sub continuous_const).pow 2).const_mul 2 |>.mul continuous_const).aestronglyMeasurable
          (2 * 9 * sqNorm vStar) (hae_Q.mono fun y hy => by
            have hnn_v : 0 ≤ sqNorm vStar := Finset.sum_nonneg fun _ _ => sq_nonneg _
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hnn_v)]
            have hm := abs_le.mp (hmarg_law.2.2.2.2.1 i)
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            have htm : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
            have hsq : (y i - meanY K i) ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg (y i - meanY K i)]
            exact mul_le_mul_of_nonneg_right (by linarith) hnn_v)
      have hRm : Measurable (fun t => sqNorm (R_i t)) := by
        unfold sqNorm R_i
        exact Finset.measurable_sum Finset.univ fun j _ =>
          ((((measurable_pi_apply j).comp hm_meas).sub measurable_const).sub
            ((measurable_id.sub measurable_const).mul measurable_const)).pow_const 2
      have hI_R : Integrable (fun y : Space (d + 2) => 2 * sqNorm (R_i (y i))) (law (unif K)) := by
        refine (Integrable.of_bound (hRm.comp (measurable_pi_apply i)).aestronglyMeasurable
          (∑ j : Fin (d + 1), (1 + |meanY K (i.succAbove j)| + 3 * |vStar j|) ^ 2)
          (hae_Q.mono fun y hy => ?_)).const_mul 2
        change |sqNorm (R_i (y i))| ≤ _
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [R_i]; rw [← sq_abs]
        have h1 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i (y i)).measurableSet
          (sliceInCube_subset_cube hsub i (y i)) j
        have hm := abs_le.mp (hmarg_law.2.2.2.2.1 i)
        have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
        have htm : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
        have h3 : |m_i (y i) j - meanY K (i.succAbove j) - (y i - meanY K i) * vStar j| ≤
            1 + |meanY K (i.succAbove j)| + 3 * |vStar j| := by
          have htv : |(y i - meanY K i) * vStar j| ≤ 3 * |vStar j| := by rw [abs_mul]; nlinarith [abs_nonneg (vStar j)]
          linarith [abs_sub (m_i (y i) j - meanY K (i.succAbove j)) ((y i - meanY K i) * vStar j),
            abs_sub (m_i (y i) j) (meanY K (i.succAbove j))]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have hpt : ∀ y : Space (d + 2),
          sqNorm (m_i (y i) - fun j => retainedCentroid K (i.succAbove j)) ≤
          2 * (y i - meanY K i) ^ 2 * sqNorm vStar + 2 * sqNorm (R_i (y i)) := fun y => by
        unfold sqNorm; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have heq : (m_i (y i) - fun j => retainedCentroid K (i.succAbove j)) j =
            (y i - meanY K i) * vStar j + R_i (y i) j := by
          simp only [Pi.sub_apply, R_i, meanY]; ring
        rw [heq]; linarith [sq_nonneg ((y i - meanY K i) * vStar j - R_i (y i) j)]
      have hle_law : (∫ y, sqNorm (m_i (y i) - fun j => retainedCentroid K (i.succAbove j)) ∂(law (unif K))) ≤
          2 * varY K i * sqNorm vStar + 2 * (∫ y, sqNorm (R_i (y i)) ∂(law (unif K))) := by
        have hI_sum : Integrable (fun y : Space (d + 2) => 2 * (y i - meanY K i) ^ 2 * sqNorm vStar + 2 * sqNorm (R_i (y i)))
            (law (unif K)) := hI_var.add hI_R
        have h1 := integral_mono hI1 hI_sum hpt
        rw [integral_add hI_var hI_R, integral_mul_const, integral_const_mul, integral_const_mul] at h1
        have hveq : (∫ y, (y i - meanY K i) ^ 2 ∂(law (unif K))) = varY K i := by
          unfold varY covY; congr 1; ext y; ring
        rw [hveq] at h1; linarith
      have hv_term : 2 * varY K i * sqNorm vStar ≤ 8 * ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2 := by
        unfold sqNorm; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [vStar]; rw [div_pow]
        have hv1 : (1 / 4 : ℝ) ≤ varY K i := (hmarg_law.2.2.2.2.2.2.1 i).1
        have hvpos : 0 < varY K i := by linarith
        have heq : 2 * varY K i * ((covY K i (i.succAbove j)) ^ 2 / (varY K i) ^ 2) =
            (2 / varY K i) * (covY K i (i.succAbove j)) ^ 2 := by field_simp [hvpos.ne']
        rw [heq]
        have h2v : 2 / varY K i ≤ 8 := by rw [div_le_iff₀ hvpos]; linarith
        exact mul_le_mul_of_nonneg_right h2v (sq_nonneg _)
      have hreg := hreg_id i
      calc volFrac K * ∫ y, sqNorm (m_i (y i) - fun j => retainedCentroid K (i.succAbove j)) ∂(law (unif K))
          ≤ 1 * (8 * ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2 + 2 * C_id * Real.sqrt τ * Δ i) :=
            mul_le_mul hp_le1 (by linarith) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by norm_num)
        _ = 8 * ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2 + 2 * C_id * Real.sqrt τ * Δ i := one_mul _
    calc (∑ i : Fin (d + 2), ∫ t, volFrac (sliceInCube K i t) *
          sqNorm (retainedCentroid (sliceInCube K i t) - fun j => retainedCentroid K (i.succAbove j))
          ∂Inputs.unifInterval)
        ≤ ∑ i : Fin (d + 2), (8 * (∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) +
            2 * C_id * Real.sqrt τ * Δ i) := Finset.sum_le_sum fun i _ => hper_i i
      _ = 8 * offSq + (2 * C_id * Real.sqrt τ) * ∑ i : Fin (d + 2), Δ i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 8 * offSq + (2 * C_id * Real.sqrt τ) * (2 * correctedTrace B K) := by
          linarith [mul_le_mul_of_nonneg_left hsum_Δ_le (by positivity : (0 : ℝ) ≤ 2 * C_id * Real.sqrt τ)]
      _ = 8 * offSq + (4 * C_id) * Real.sqrt τ * correctedTrace B K := by ring
  -- (E) Row replacement helper for any test function `g` (`id` or `testH`)!
  have hrow_replace : ∀ (i : Fin (d + 2)) (g : ℝ → ℝ) (Mg : ℝ), 0 ≤ Mg → Continuous g →
      (∀ t ∈ Icc (-1 : ℝ) 1, |g t| ≤ Mg) →
      let m_g : Fin (d + 2) → ℝ := fun k => ∫ y, g (y k) ∂(law (unif K))
      let cov_ig : Fin (d + 1) → ℝ := fun j =>
        ∫ y, (y i - meanY K i) * (g (y (i.succAbove j)) - m_g (i.succAbove j)) ∂(law (unif K))
      let cov_hg : Fin (d + 1) → ℝ := fun j =>
        ∫ y, (testH (y i) - meanH K i) * (g (y (i.succAbove j)) - m_g (i.succAbove j)) ∂(law (unif K))
      let R_g : ℝ → Space (d + 1) := fun t j =>
        sliceTestVec g (sliceInCube K i t) j - m_g (i.succAbove j) - (t - meanY K i) * (cov_ig j / varY K i)
      (∑ j : Fin (d + 1), (cov_hg j - cov_ig j) ^ 2) ≤
        2 * (176 * τ) ^ 2 * (∑ j : Fin (d + 1), (cov_ig j) ^ 2) +
        1800 * (∫ y, sqNorm (R_g (y i)) ∂(law (unif K))) := by
    intro i g Mg hMg0 hg hMg m_g cov_ig cov_hg R_g
    have hae_Q : ∀ᵐ y ∂(law (unif K)), y ∈ cube (d + 2) := (ae_law_unif_mem hKm).mono fun y hy => hsub hy
    have hm_g_bd : ∀ k : Fin (d + 2), |m_g k| ≤ Mg := fun k => by
      have hI : Integrable (fun y : Space (d + 2) => g (y k)) (law (unif K)) :=
        Integrable.of_bound (hg.comp (continuous_apply k)).aestronglyMeasurable Mg
          (hae_Q.mono fun y hy => by rw [Real.norm_eq_abs]; exact hMg (y k) ((Witnesses.cube_eq_pi (d + 2) ▸ hy) k (mem_univ k)))
      calc |m_g k| ≤ ∫ y, |g (y k)| ∂(law (unif K)) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := law (unif K)) (fun y => g (y k))
        _ ≤ ∫ _y, Mg ∂(law (unif K)) := integral_mono_ae hI.abs (integrable_const Mg)
            (hae_Q.mono fun y hy => hMg (y k) ((Witnesses.cube_eq_pi (d + 2) ▸ hy) k (mem_univ k)))
        _ = Mg := by simp
    have hst_bd : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j : Fin (d + 1), |sliceTestVec g (sliceInCube K i t) j| ≤ Mg := fun t _ j =>
      sliceTestVec_coord_abs_le (sliceInCube_isClosed hKcl i t).measurableSet
        (sliceInCube_subset_cube hsub i t) hMg0 hg hMg j
    have hmeanH0 : (∫ y, (testH (y i) - meanH K i) ∂(law (unif K))) = 0 := by
      have hiH : Integrable (fun y : Space (d + 2) => testH (y i)) (law (unif K)) :=
        Integrable.of_bound (testH_continuous.comp (continuous_apply i)).aestronglyMeasurable 20
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact testH_abs_le _)
      rw [integral_sub hiH (integrable_const _)]
      have huniv : (law (unif K)).real Set.univ = 1 := by simp [Measure.real]
      simp [meanH, huniv]
    have hcoord_id : ∀ j : Fin (d + 1),
        cov_hg j - cov_ig j = (covHY K i i / varY K i - 1) * cov_ig j +
          ∫ y, (testH (y i) - meanH K i) * R_g (y i) j ∂(law (unif K)) := by
      intro j
      have hth_bd : ∀ t ∈ Icc (-1 : ℝ) 1, |testH t - meanH K i| ≤ 30 := fun t _ => by
        have h1 := abs_le.mp (testH_abs_le t); have h2 := abs_le.mp (hmarg_law.2.2.2.2.2.1 i)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : cov_hg j = ∫ y, (testH (y i) - meanH K i) * sliceTestVec g (sliceInCube K i (y i)) j ∂(law (unif K)) := by
        have hc := hcond_moment i g Mg hg hMg (fun t => testH t - meanH K i) 30
          (testH_continuous.measurable.sub measurable_const) hth_bd j
        rw [← hc]
        dsimp only [cov_hg]
        have hi1 : Integrable (fun y : Space (d + 2) => (testH (y i) - meanH K i) * g (y (i.succAbove j))) (law (unif K)) :=
          Integrable.of_bound (((testH_continuous.comp (continuous_apply i)).sub continuous_const).mul
            (hg.comp (continuous_apply _))).aestronglyMeasurable (30 * Mg) (hae_Q.mono fun y hy => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hth_bd (y i) ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)))
                (hMg (y (i.succAbove j)) ((Witnesses.cube_eq_pi (d + 2) ▸ hy) (i.succAbove j) (mem_univ _)))
                (abs_nonneg _) (by norm_num))
        have hi2 : Integrable (fun y : Space (d + 2) => (testH (y i) - meanH K i) * m_g (i.succAbove j)) (law (unif K)) :=
          (Integrable.of_bound ((testH_continuous.comp (continuous_apply i)).sub continuous_const).aestronglyMeasurable
            30 (hae_Q.mono fun y hy => by rw [Real.norm_eq_abs]; exact hth_bd (y i) ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)))).mul_const _
        have hrew : (fun y : Space (d + 2) => (testH (y i) - meanH K i) * (g (y (i.succAbove j)) - m_g (i.succAbove j))) =
            fun y => (testH (y i) - meanH K i) * g (y (i.succAbove j)) - (testH (y i) - meanH K i) * m_g (i.succAbove j) := by
          ext y; ring
        rw [hrew, integral_sub hi1 hi2, integral_mul_const, hmeanH0, zero_mul, sub_zero]
      have hst_m := (measurable_pi_apply j).comp (measurable_sliceTestVec hKm hsub i hg)
      have hR_m : Measurable (fun t => R_g t j) :=
        (hst_m.sub measurable_const).sub ((measurable_id.sub measurable_const).mul measurable_const)
      have hi_c1 : Integrable (fun y : Space (d + 2) => (testH (y i) - meanH K i) * m_g (i.succAbove j)) (law (unif K)) :=
        (Integrable.of_bound ((testH_continuous.comp (continuous_apply i)).sub continuous_const).aestronglyMeasurable
          30 (hae_Q.mono fun y hy => by rw [Real.norm_eq_abs]; exact hth_bd (y i) ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)))).mul_const _
      have hi_c2 : Integrable (fun y : Space (d + 2) => (testH (y i) - meanH K i) * ((y i - meanY K i) * (cov_ig j / varY K i))) (law (unif K)) := by
        have hbase : Integrable (fun y : Space (d + 2) => (testH (y i) - meanH K i) * (y i - meanY K i)) (law (unif K)) :=
          Integrable.of_bound (((testH_continuous.comp (continuous_apply i)).sub continuous_const).mul
            ((continuous_apply i).sub continuous_const)).aestronglyMeasurable 90 (hae_Q.mono fun y hy => by
              rw [Real.norm_eq_abs, abs_mul]
              have hm := abs_le.mp (hmarg_law.2.2.2.2.1 i)
              have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
              have htm : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
              exact (mul_le_mul (hth_bd (y i) hy1) htm (abs_nonneg _) (by norm_num)).trans (by norm_num))
        exact (hbase.mul_const (cov_ig j / varY K i)).congr (Eventually.of_forall fun y => by ring)
      have hi_c3 : Integrable (fun y : Space (d + 2) => (testH (y i) - meanH K i) * R_g (y i) j) (law (unif K)) :=
        Integrable.of_bound ((((testH_continuous.comp (continuous_apply i)).sub continuous_const).measurable.mul
          (hR_m.comp (measurable_pi_apply i))).aestronglyMeasurable) (30 * (2 * Mg + 3 * |cov_ig j / varY K i|))
          (hae_Q.mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            have hm := abs_le.mp (hmarg_law.2.2.2.2.1 i)
            have htm : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
            have hRbd : |R_g (y i) j| ≤ 2 * Mg + 3 * |cov_ig j / varY K i| := by
              dsimp only [R_g]
              have h1 := hst_bd (y i) hy1 j; have h2 := hm_g_bd (i.succAbove j)
              have h3 : |(y i - meanY K i) * (cov_ig j / varY K i)| ≤ 3 * |cov_ig j / varY K i| := by
                rw [abs_mul]; nlinarith [abs_nonneg (cov_ig j / varY K i)]
              linarith [abs_sub (sliceTestVec g (sliceInCube K i (y i)) j - m_g (i.succAbove j))
                ((y i - meanY K i) * (cov_ig j / varY K i)),
                abs_sub (sliceTestVec g (sliceInCube K i (y i)) j) (m_g (i.succAbove j))]
            exact mul_le_mul (hth_bd (y i) hy1) hRbd (abs_nonneg _) (by norm_num))
      have hi_c12 : Integrable (fun y : Space (d + 2) =>
          (testH (y i) - meanH K i) * m_g (i.succAbove j) +
          (testH (y i) - meanH K i) * ((y i - meanY K i) * (cov_ig j / varY K i))) (law (unif K)) :=
        hi_c1.add hi_c2
      have hrew : (fun y : Space (d + 2) => (testH (y i) - meanH K i) * sliceTestVec g (sliceInCube K i (y i)) j) =
          fun y => ((testH (y i) - meanH K i) * m_g (i.succAbove j) +
            (testH (y i) - meanH K i) * ((y i - meanY K i) * (cov_ig j / varY K i))) +
            (testH (y i) - meanH K i) * R_g (y i) j := by
        ext y; dsimp only [R_g]; ring
      rw [h1, hrew, integral_add hi_c12 hi_c3, integral_add hi_c1 hi_c2,
        integral_mul_const, hmeanH0, zero_mul, zero_add]
      have h2 : (∫ y, (testH (y i) - meanH K i) * ((y i - meanY K i) * (cov_ig j / varY K i)) ∂(law (unif K))) =
          covHY K i i * (cov_ig j / varY K i) := by
        have hr : (fun y : Space (d + 2) => (testH (y i) - meanH K i) * ((y i - meanY K i) * (cov_ig j / varY K i))) =
            fun y => ((testH (y i) - meanH K i) * (y i - meanY K i)) * (cov_ig j / varY K i) := by ext y; ring
        rw [hr, integral_mul_const]; rfl
      rw [h2]; ring
    have hcs_j : ∀ j : Fin (d + 1),
        (∫ y, (testH (y i) - meanH K i) * R_g (y i) j ∂(law (unif K))) ^ 2 ≤
        900 * ∫ y, (R_g (y i) j) ^ 2 ∂(law (unif K)) := by
      intro j
      have hst_m := (measurable_pi_apply j).comp (measurable_sliceTestVec hKm hsub i hg)
      have hR_m : Measurable (fun t => R_g t j) :=
        (hst_m.sub measurable_const).sub ((measurable_id.sub measurable_const).mul measurable_const)
      have hR_bd : ∀ y ∈ cube (d + 2), |R_g (y i) j| ≤ 2 * Mg + 3 * |cov_ig j / varY K i| := fun y hy => by
        dsimp only [R_g]
        have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
        have hm := abs_le.mp (hmarg_law.2.2.2.2.1 i)
        have htm : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
        have h1 := hst_bd (y i) hy1 j; have h2 := hm_g_bd (i.succAbove j)
        have h3 : |(y i - meanY K i) * (cov_ig j / varY K i)| ≤ 3 * |cov_ig j / varY K i| := by
          rw [abs_mul]; nlinarith [abs_nonneg (cov_ig j / varY K i)]
        linarith [abs_sub (sliceTestVec g (sliceInCube K i (y i)) j - m_g (i.succAbove j))
          ((y i - meanY K i) * (cov_ig j / varY K i)),
          abs_sub (sliceTestVec g (sliceInCube K i (y i)) j) (m_g (i.succAbove j))]
      set B_R := 2 * Mg + 3 * |cov_ig j / varY K i|
      have hI_H2 : Integrable (fun y : Space (d + 2) => (testH (y i) - meanH K i) ^ 2) (law (unif K)) :=
        Integrable.of_bound (((testH_continuous.comp (continuous_apply i)).sub continuous_const).pow 2).aestronglyMeasurable
          900 (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 := abs_le.mp (testH_abs_le (y i)); have h2 := abs_le.mp (hmarg_law.2.2.2.2.2.1 i)
            have h3 : |testH (y i) - meanH K i| ≤ 30 := abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith [abs_nonneg (testH (y i) - meanH K i)])
      have hI_R2 : Integrable (fun y : Space (d + 2) => (R_g (y i) j) ^ 2) (law (unif K)) :=
        Integrable.of_bound ((hR_m.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable (B_R ^ 2)
          (hae_Q.mono fun y hy => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hR_bd y hy) 2)
      have hI_HR : Integrable (fun y : Space (d + 2) => (testH (y i) - meanH K i) * R_g (y i) j) (law (unif K)) :=
        Integrable.of_bound ((((testH_continuous.comp (continuous_apply i)).sub continuous_const).measurable.mul
          (hR_m.comp (measurable_pi_apply i))).aestronglyMeasurable) (30 * B_R) (hae_Q.mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := abs_le.mp (testH_abs_le (y i)); have h2 := abs_le.mp (hmarg_law.2.2.2.2.2.1 i)
            have h3 : |testH (y i) - meanH K i| ≤ 30 := abs_le.mpr ⟨by linarith, by linarith⟩
            exact mul_le_mul h3 (hR_bd y hy) (abs_nonneg _) (by norm_num))
      set a := ∫ y, (testH (y i) - meanH K i) ^ 2 ∂(law (unif K))
      set b := ∫ y, (R_g (y i) j) ^ 2 ∂(law (unif K))
      set c := ∫ y, (testH (y i) - meanH K i) * R_g (y i) j ∂(law (unif K))
      have ha_le : a ≤ 900 := hmarg_law.2.2.2.2.2.2.2.2 i
      have hb_nn : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * c + b := fun t => by
        have hnn : 0 ≤ ∫ y, (t * (testH (y i) - meanH K i) + R_g (y i) j) ^ 2 ∂(law (unif K)) :=
          integral_nonneg fun _ => sq_nonneg _
        have hi12 : Integrable (fun y : Space (d + 2) =>
            t ^ 2 * (testH (y i) - meanH K i) ^ 2 + (2 * t) * ((testH (y i) - meanH K i) * R_g (y i) j))
            (law (unif K)) := (hI_H2.const_mul _).add (hI_HR.const_mul _)
        have hrew : (fun y : Space (d + 2) => (t * (testH (y i) - meanH K i) + R_g (y i) j) ^ 2) =
            fun y => (t ^ 2 * (testH (y i) - meanH K i) ^ 2 + (2 * t) * ((testH (y i) - meanH K i) * R_g (y i) j)) +
              (R_g (y i) j) ^ 2 := by ext y; ring
        rw [hrew, integral_add hi12 hI_R2,
          integral_add (hI_H2.const_mul _) (hI_HR.const_mul _), integral_const_mul, integral_const_mul] at hnn
        linarith
      have hc2_le : c ^ 2 ≤ 900 * b := by
        have h1 := hquad (-c / 900)
        have h2 : (-c / 900) ^ 2 * a ≤ (-c / 900) ^ 2 * 900 :=
          mul_le_mul_of_nonneg_left ha_le (sq_nonneg _)
        nlinarith
      exact hc2_le
    have hsum_R2 : (∑ j : Fin (d + 1), ∫ y, (R_g (y i) j) ^ 2 ∂(law (unif K))) =
        ∫ y, sqNorm (R_g (y i)) ∂(law (unif K)) := by
      unfold sqNorm
      exact (integral_finset_sum_local Finset.univ (fun (j : Fin (d + 1)) (y : Space (d + 2)) => (R_g (y i) j) ^ 2)
        (fun j _ => by
          have hst_m := (measurable_pi_apply j).comp (measurable_sliceTestVec hKm hsub i hg)
          have hR_m : Measurable (fun t => R_g t j) :=
            (hst_m.sub measurable_const).sub ((measurable_id.sub measurable_const).mul measurable_const)
          set B_R := 2 * Mg + 3 * |cov_ig j / varY K i|
          exact Integrable.of_bound ((hR_m.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable (B_R ^ 2)
            (hae_Q.mono fun y hy => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
              have hm := abs_le.mp (hmarg_law.2.2.2.2.1 i)
              have htm : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
              have h1 := hst_bd (y i) hy1 j; have h2 := hm_g_bd (i.succAbove j)
              have h3 : |(y i - meanY K i) * (cov_ig j / varY K i)| ≤ 3 * |cov_ig j / varY K i| := by
                rw [abs_mul]; nlinarith [abs_nonneg (cov_ig j / varY K i)]
              have h4 : |R_g (y i) j| ≤ B_R := by
                dsimp only [R_g, B_R]
                linarith [abs_sub (sliceTestVec g (sliceInCube K i (y i)) j - m_g (i.succAbove j))
                  ((y i - meanY K i) * (cov_ig j / varY K i)),
                  abs_sub (sliceTestVec g (sliceInCube K i (y i)) j) (m_g (i.succAbove j))]
              exact pow_le_pow_left₀ (abs_nonneg _) h4 2))).symm
    have hratio2 : (covHY K i i / varY K i - 1) ^ 2 ≤ (176 * τ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmarg_law.2.2.2.2.2.2.2.1 i) 2
    calc (∑ j : Fin (d + 1), (cov_hg j - cov_ig j) ^ 2)
        ≤ ∑ j : Fin (d + 1), (2 * ((covHY K i i / varY K i - 1) * cov_ig j) ^ 2 +
            2 * (∫ y, (testH (y i) - meanH K i) * R_g (y i) j ∂(law (unif K))) ^ 2) :=
          Finset.sum_le_sum fun j _ => by
            rw [hcoord_id j]
            linarith [sq_nonneg ((covHY K i i / varY K i - 1) * cov_ig j -
              ∫ y, (testH (y i) - meanH K i) * R_g (y i) j ∂(law (unif K)))]
      _ ≤ ∑ j : Fin (d + 1), (2 * (176 * τ) ^ 2 * (cov_ig j) ^ 2 +
            1800 * ∫ y, (R_g (y i) j) ^ 2 ∂(law (unif K))) :=
          Finset.sum_le_sum fun j _ => by
            have h1 : 2 * ((covHY K i i / varY K i - 1) * cov_ig j) ^ 2 ≤
                2 * (176 * τ) ^ 2 * (cov_ig j) ^ 2 := by
              rw [mul_pow]; have := mul_le_mul_of_nonneg_right hratio2 (sq_nonneg (cov_ig j)); linarith
            linarith [hcs_j j]
      _ = 2 * (176 * τ) ^ 2 * (∑ j : Fin (d + 1), (cov_ig j) ^ 2) +
            1800 * (∑ j : Fin (d + 1), ∫ y, (R_g (y i) j) ^ 2 ∂(law (unif K))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (176 * τ) ^ 2 * (∑ j : Fin (d + 1), (cov_ig j) ^ 2) +
            1800 * ∫ y, sqNorm (R_g (y i)) ∂(law (unif K)) := by rw [hsum_R2]
  -- (F) Step 1 replacement: `∑_{i, j} (covHY i (i.succAbove j) - covY i (i.succAbove j))^2`!
  have hτ2_le_sqrt : τ ^ 2 ≤ Real.sqrt τ := by
    have h1 : τ ≤ 1 := by linarith
    have h2 : τ ^ 2 ≤ τ := by nlinarith
    have h3 : τ ≤ Real.sqrt τ := by
      have : τ ^ 2 ≤ Real.sqrt τ ^ 2 := by rw [Real.sq_sqrt hτ0.le]; exact h2
      exact le_of_sq_le_sq this (Real.sqrt_nonneg τ)
    linarith
  have hrep1 : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
      (covHY K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) ≤
      C_rep1 * Real.sqrt τ * (correctedTrace B K + offSq) := by
    have hper_i : ∀ i : Fin (d + 2),
        (∑ j : Fin (d + 1), (covHY K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) ≤
          2 * (176 * τ) ^ 2 * (∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) +
          1800 * (C_id * Real.sqrt τ * Δ i) := by
      intro i
      have hr := hrow_replace i id 1 (by norm_num) continuous_id (fun t ht => abs_le.mpr ht)
      dsimp only at hr
      have hm_eq : ∀ k : Fin (d + 2), (∫ y, y k ∂(law (unif K))) = meanY K k := fun k => by
        change sliceTestVec id K k = retainedCentroid K k
        exact congrFun (sliceTestVec_id_eq_retainedCentroid hKm hsub) k
      have hst_eq : ∀ t : ℝ, sliceTestVec id (sliceInCube K i t) = retainedCentroid (sliceInCube K i t) := fun t =>
        sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i t).measurableSet
          (sliceInCube_subset_cube hsub i t)
      simp only [id_eq, hm_eq, hst_eq] at hr
      have hri := hreg_id i; dsimp only at hri
      change _ ≤ 2 * (176 * τ) ^ 2 * _ + _ at hr
      have hcov_eq : ∀ j : Fin (d + 1),
          (∫ y, (y i - meanY K i) * (y (i.succAbove j) - meanY K (i.succAbove j)) ∂(law (unif K))) =
            covY K i (i.succAbove j) := fun _ => rfl
      have hcovh_eq : ∀ j : Fin (d + 1),
          (∫ y, (testH (y i) - meanH K i) * (y (i.succAbove j) - meanY K (i.succAbove j)) ∂(law (unif K))) =
            covHY K i (i.succAbove j) := fun _ => rfl
      simp only [hcov_eq, hcovh_eq] at hr
      exact hr.trans (by linarith [hri])
    calc (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHY K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2)
        ≤ ∑ i : Fin (d + 2), (2 * (176 * τ) ^ 2 * (∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) +
            1800 * (C_id * Real.sqrt τ * Δ i)) := Finset.sum_le_sum fun i _ => hper_i i
      _ = 2 * 176 ^ 2 * τ ^ 2 * offSq + (1800 * C_id * Real.sqrt τ) * ∑ i : Fin (d + 2), Δ i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : (∑ i : Fin (d + 2), 1800 * (C_id * Real.sqrt τ * Δ i)) =
              (1800 * C_id * Real.sqrt τ) * ∑ i : Fin (d + 2), Δ i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1]; congr 1; ring
      _ ≤ 2 * 176 ^ 2 * Real.sqrt τ * offSq + (1800 * C_id * Real.sqrt τ) * (2 * correctedTrace B K) := by
          have h1 : 2 * 176 ^ 2 * τ ^ 2 * offSq ≤ 2 * 176 ^ 2 * Real.sqrt τ * offSq :=
            mul_le_mul_of_nonneg_right (by linarith) hoffSq_nn
          have h2 : (1800 * C_id * Real.sqrt τ) * (∑ i : Fin (d + 2), Δ i) ≤
              (1800 * C_id * Real.sqrt τ) * (2 * correctedTrace B K) :=
            mul_le_mul_of_nonneg_left hsum_Δ_le (by positivity)
          linarith
      _ ≤ C_rep1 * Real.sqrt τ * (correctedTrace B K + offSq) := by
          dsimp only [C_rep1]
          have : 0 ≤ Real.sqrt τ * correctedTrace B K := by positivity
          have : 0 ≤ Real.sqrt τ * offSq := by positivity
          have : 0 ≤ C_id := by positivity
          nlinarith
  -- (G) Step 2 replacement: `∑_{i, j} (covHH i (i.succAbove j) - covY i (i.succAbove j))^2`!
  have hrep2 : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
      (covHH K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) ≤
      C_rep2 * Real.sqrt τ * (correctedTrace B K + offSq) := by
    have hper_i : ∀ i : Fin (d + 2),
        (∑ j : Fin (d + 1), (covHH K i (i.succAbove j) - covHY K (i.succAbove j) i) ^ 2) ≤
          2 * (176 * τ) ^ 2 * (∑ j : Fin (d + 1), (covHY K (i.succAbove j) i) ^ 2) +
          1800 * (C_h * Real.sqrt τ * (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2)) := by
      intro i
      have hr := hrow_replace i testH 20 (by norm_num) testH_continuous (fun t _ => testH_abs_le t)
      dsimp only at hr
      have hm_eq : ∀ k : Fin (d + 2), (∫ y, testH (y k) ∂(law (unif K))) = meanH K k := fun _ => rfl
      have hcov_comm : ∀ j : Fin (d + 1),
          (∫ y, (y i - meanY K i) * (testH (y (i.succAbove j)) - meanH K (i.succAbove j)) ∂(law (unif K))) =
          covHY K (i.succAbove j) i := fun j => by
        unfold covHY; congr 1; ext y; ring
      have hcovhh_eq : ∀ j : Fin (d + 1),
          (∫ y, (testH (y i) - meanH K i) * (testH (y (i.succAbove j)) - meanH K (i.succAbove j)) ∂(law (unif K))) =
          covHH K i (i.succAbove j) := fun _ => rfl
      simp only [hm_eq, hcov_comm, hcovhh_eq] at hr
      have hrh := hreg_h i; dsimp only at hrh
      exact hr.trans (by linarith [hrh])
    have hsum_covHYT : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHY K (i.succAbove j) i) ^ 2) ≤
        (2 + 2 * C_rep1) * (correctedTrace B K + offSq) := by
      rw [offdiag_sum_symm (fun a b => (covHY K a b) ^ 2)]
      have h1 : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHY K i (i.succAbove j)) ^ 2) ≤
          2 * offSq + 2 * ∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
            (covHY K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => by
          linarith [sq_nonneg (covHY K i (i.succAbove j) - 2 * covY K i (i.succAbove j))]
      have hsq1 : Real.sqrt τ ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      have hrep1_le : C_rep1 * Real.sqrt τ * (correctedTrace B K + offSq) ≤
          C_rep1 * (correctedTrace B K + offSq) := by
        have : 0 ≤ C_rep1 * (correctedTrace B K + offSq) := by
          have : 0 ≤ C_rep1 := by dsimp only [C_rep1, C_id]; positivity
          positivity
        nlinarith
      linarith [hrep1]
    have hcovY_symm : ∀ a b : Fin (d + 2), covY K a b = covY K b a := fun a b => by
      unfold covY; congr 1; ext y; ring
    have hsum_diff1 : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1),
        (covHH K i (i.succAbove j) - covHY K (i.succAbove j) i) ^ 2) ≤
        (2 * 176 ^ 2 * (2 + 2 * C_rep1) + 1800 * (2 * C_h)) * Real.sqrt τ * (correctedTrace B K + offSq) := by
      calc (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHH K i (i.succAbove j) - covHY K (i.succAbove j) i) ^ 2)
          ≤ ∑ i : Fin (d + 2), (2 * (176 * τ) ^ 2 * (∑ j : Fin (d + 1), (covHY K (i.succAbove j) i) ^ 2) +
              1800 * (C_h * Real.sqrt τ * (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2))) :=
            Finset.sum_le_sum fun i _ => hper_i i
        _ = 2 * 176 ^ 2 * τ ^ 2 * (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHY K (i.succAbove j) i) ^ 2) +
              1800 * C_h * Real.sqrt τ * ((∑ i : Fin (d + 2), Δ i) + offSq) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 : (∑ i : Fin (d + 2), 1800 * (C_h * Real.sqrt τ * (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2))) =
                1800 * C_h * Real.sqrt τ * ((∑ i : Fin (d + 2), Δ i) + offSq) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [h1]; congr 1; ring
        _ ≤ 2 * 176 ^ 2 * Real.sqrt τ * ((2 + 2 * C_rep1) * (correctedTrace B K + offSq)) +
              1800 * C_h * Real.sqrt τ * (2 * correctedTrace B K + offSq) := by
            have h1 : 2 * 176 ^ 2 * τ ^ 2 * (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHY K (i.succAbove j) i) ^ 2) ≤
                2 * 176 ^ 2 * Real.sqrt τ * ((2 + 2 * C_rep1) * (correctedTrace B K + offSq)) :=
              mul_le_mul (by linarith) hsum_covHYT (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (by positivity)
            have h2 : 1800 * C_h * Real.sqrt τ * ((∑ i : Fin (d + 2), Δ i) + offSq) ≤
                1800 * C_h * Real.sqrt τ * (2 * correctedTrace B K + offSq) :=
              mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [C_h, C_id]; positivity)
            linarith
        _ ≤ (2 * 176 ^ 2 * (2 + 2 * C_rep1) + 1800 * (2 * C_h)) * Real.sqrt τ * (correctedTrace B K + offSq) := by
            have hC_h_nn : 0 ≤ C_h := by dsimp only [C_h, C_id]; positivity
            have : 0 ≤ Real.sqrt τ * offSq := by positivity
            have : 0 ≤ Real.sqrt τ * correctedTrace B K := by positivity
            nlinarith
    have htri : (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHH K i (i.succAbove j) - covY K i (i.succAbove j)) ^ 2) ≤
        2 * (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHH K i (i.succAbove j) - covHY K (i.succAbove j) i) ^ 2) +
        2 * (∑ i : Fin (d + 2), ∑ j : Fin (d + 1), (covHY K (i.succAbove j) i - covY K (i.succAbove j) i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hcovY_symm (i.succAbove j) i]
      linarith [sq_nonneg ((covHH K i (i.succAbove j) - covHY K (i.succAbove j) i) -
        (covHY K (i.succAbove j) i - covY K i (i.succAbove j)))]
    rw [offdiag_sum_symm (fun a b => (covHY K a b - covY K a b) ^ 2)] at htri
    dsimp only [C_rep2]
    linarith [htri, hsum_diff1, hrep1]
  -- Combine all 5 conclusions using `C_aff ≥ max ...`!
  have hC1 : C_id ≤ C_aff := by
    dsimp only [C_aff]
    linarith [le_max_left (max (max (max C_id C_h) (4 * C_id)) C_rep1) C_rep2,
      le_max_left (max (max C_id C_h) (4 * C_id)) C_rep1, le_max_left (max C_id C_h) (4 * C_id),
      le_max_left C_id C_h]
  have hC2 : C_h ≤ C_aff := by
    dsimp only [C_aff]
    linarith [le_max_left (max (max (max C_id C_h) (4 * C_id)) C_rep1) C_rep2,
      le_max_left (max (max C_id C_h) (4 * C_id)) C_rep1, le_max_left (max C_id C_h) (4 * C_id),
      le_max_right C_id C_h]
  have hC3 : 4 * C_id ≤ C_aff := by
    dsimp only [C_aff]
    linarith [le_max_left (max (max (max C_id C_h) (4 * C_id)) C_rep1) C_rep2,
      le_max_left (max (max C_id C_h) (4 * C_id)) C_rep1, le_max_right (max C_id C_h) (4 * C_id)]
  have hC4 : C_rep1 ≤ C_aff := by
    dsimp only [C_aff]
    linarith [le_max_left (max (max (max C_id C_h) (4 * C_id)) C_rep1) C_rep2,
      le_max_right (max (max C_id C_h) (4 * C_id)) C_rep1]
  have hC5 : C_rep2 ≤ C_aff := by
    dsimp only [C_aff]; linarith [le_max_right (max (max (max C_id C_h) (4 * C_id)) C_rep1) C_rep2]
  refine ⟨fun i => (hreg_id i).trans ?_, fun i => (hreg_h i).trans ?_, hcent_move.trans ?_,
    hrep1.trans ?_, hrep2.trans ?_⟩
  · have : 0 ≤ Real.sqrt τ * Δ i := mul_nonneg (Real.sqrt_nonneg τ) (hmarg_curv.2.2.1 i).1
    nlinarith
  · have : 0 ≤ Real.sqrt τ * (Δ i + ∑ j : Fin (d + 1), (covY K i (i.succAbove j)) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg τ) (add_nonneg (hmarg_curv.2.2.1 i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    nlinarith
  · have : 0 ≤ Real.sqrt τ * correctedTrace B K := mul_nonneg (Real.sqrt_nonneg τ) hH_nn
    nlinarith
  · have : 0 ≤ Real.sqrt τ * (correctedTrace B K + offSq) := mul_nonneg (Real.sqrt_nonneg τ) (add_nonneg hH_nn hoffSq_nn)
    nlinarith
  · have : 0 ≤ Real.sqrt τ * (correctedTrace B K + offSq) := mul_nonneg (Real.sqrt_nonneg τ) (add_nonneg hH_nn hoffSq_nn)
    nlinarith

/-! ### Module 6: 2D Interior Curvature via Explicit `C^2` Mollifier -/

lemma pairRetained_logConcave {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hKc : Convex ℝ K) (hsub : K ⊆ cube (d + 2)) (i : Fin (d + 2)) (j : Fin (d + 1))
    {x₁ y₁ x₂ y₂ θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    pairRetained K i j x₁ y₁ ^ (1 - θ) * pairRetained K i j x₂ y₂ ^ θ ≤
      pairRetained K i j ((1 - θ) * x₁ + θ * x₂) ((1 - θ) * y₁ + θ * y₂) := by
  have h1θ : 0 < 1 - θ := by linarith
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
  have hSm : ∀ s t : ℝ, MeasurableSet (slice2 K i j s t) := fun s t => by
    have h1 : MeasurableSet (sliceInCube K i s) := by
      rw [sliceInCube_eq_piFinSuccAbove]
      exact (e1.symm.measurable.comp (measurable_const.prodMk measurable_id)) hKm
    rw [slice2, sliceInCube_eq_piFinSuccAbove]
    exact (e2.symm.measurable.comp (measurable_const.prodMk measurable_id)) h1
  set xm := (1 - θ) * x₁ + θ * x₂
  set ym := (1 - θ) * y₁ + θ * y₂
  have hPL := PDE.PrekopaLeindlerProof.ennreal_vec d h1θ (by linarith : 1 - θ < 1)
    (f := (slice2 K i j x₁ y₁).indicator (1 : Space d → ℝ≥0∞))
    (g := (slice2 K i j x₂ y₂).indicator (1 : Space d → ℝ≥0∞))
    (k := (slice2 K i j xm ym).indicator (1 : Space d → ℝ≥0∞))
    (measurable_const.indicator (hSm x₁ y₁))
    (measurable_const.indicator (hSm x₂ y₂))
    (measurable_const.indicator (hSm xm ym))
    (fun z₁ z₂ => by
      have h11 : 1 - (1 - θ) = θ := by ring
      rw [h11]
      by_cases hz₁ : z₁ ∈ slice2 K i j x₁ y₁
      · by_cases hz₂ : z₂ ∈ slice2 K i j x₂ y₂
        · have hlin2 : Fin.insertNth (α := fun _ => ℝ) j ym ((1 - θ) • z₁ + θ • z₂) =
              (1 - θ) • Fin.insertNth (α := fun _ => ℝ) j y₁ z₁ + θ • Fin.insertNth (α := fun _ => ℝ) j y₂ z₂ := by
            ext k; by_cases hk : k = j
            · subst hk; simp [ym]
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk; simp [Fin.insertNth_apply_succAbove]
          have hlin1 : Fin.insertNth (α := fun _ => ℝ) i xm ((1 - θ) • Fin.insertNth (α := fun _ => ℝ) j y₁ z₁ +
                θ • Fin.insertNth (α := fun _ => ℝ) j y₂ z₂) =
              (1 - θ) • Fin.insertNth (α := fun _ => ℝ) i x₁ (Fin.insertNth (α := fun _ => ℝ) j y₁ z₁) +
                θ • Fin.insertNth (α := fun _ => ℝ) i x₂ (Fin.insertNth (α := fun _ => ℝ) j y₂ z₂) := by
            ext k; by_cases hk : k = i
            · subst hk; simp [xm]
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk; simp [Fin.insertNth_apply_succAbove]
          have hmem : (1 - θ) • z₁ + θ • z₂ ∈ slice2 K i j xm ym := by
            change Fin.insertNth (α := fun _ => ℝ) i xm (Fin.insertNth (α := fun _ => ℝ) j ym ((1 - θ) • z₁ + θ • z₂)) ∈ K
            rw [hlin2, hlin1]; exact hKc hz₁ hz₂ h1θ.le hθ0.le (by ring)
          simp [hz₁, hz₂, hmem]
        · simp [hz₂, ENNReal.zero_rpow_of_pos hθ0]
      · simp [hz₁, ENNReal.zero_rpow_of_pos h1θ])
  have h11 : 1 - (1 - θ) = θ := by ring
  rw [h11] at hPL
  simp_rw [lintegral_indicator_one (hSm _ _)] at hPL
  have hfin : ∀ s t, volume (slice2 K i j s t) ≠ ⊤ := fun s t =>
    ((measure_mono (sliceInCube_subset_cube (sliceInCube_subset_cube hsub i s) j t)).trans_lt
      (Witnesses.cube_symmBody d).compact.measure_lt_top).ne
  have hPL_real : volume.real (slice2 K i j x₁ y₁) ^ (1 - θ) *
      volume.real (slice2 K i j x₂ y₂) ^ θ ≤ volume.real (slice2 K i j xm ym) := by
    rw [← ENNReal.ofReal_toReal (hfin x₁ y₁), ← ENNReal.ofReal_toReal (hfin x₂ y₂),
      ← ENNReal.ofReal_toReal (hfin xm ym)] at hPL
    change ENNReal.ofReal (volume.real (slice2 K i j x₁ y₁)) ^ (1 - θ) *
      ENNReal.ofReal (volume.real (slice2 K i j x₂ y₂)) ^ θ ≤
      ENNReal.ofReal (volume.real (slice2 K i j xm ym)) at hPL
    rw [ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg h1θ.le,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hθ0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at hPL
    exact hPL
  unfold pairRetained volFrac vol
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [Real.div_rpow measureReal_nonneg h2pos.le, Real.div_rpow measureReal_nonneg h2pos.le,
    div_mul_div_comm, ← Real.rpow_add h2pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
  exact div_le_div_of_nonneg_right hPL_real h2pos.le

lemma pairRetained_interior_ge {d : ℕ} {K : Set (Space (d + 2))} (hKm : MeasurableSet K)
    (hKc : Convex ℝ K) (hsub : K ⊆ cube (d + 2)) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t))
    (i : Fin (d + 2)) (j : Fin (d + 1)) {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Icc (-(15 / 16 : ℝ)) (15 / 16)) :
    1 - 32 * τ ≤ pairRetained K i j x y := by
  have := unifInterval_isProbabilityMeasure
  let f : ℝ → ℝ := fun t => pairRetained K i j x t
  have hf_bd : ∀ t, 0 ≤ f t ∧ f t ≤ 1 := fun t => pairRetained_bounds hsub i j x t
  have hf_m : Measurable f := by
    have hcomp : f = (fun p : ℝ × ℝ => pairRetained K i j p.1 p.2) ∘ (fun t : ℝ => (x, t)) := rfl
    rw [hcomp]
    exact (measurable_pairRetained hKm hsub i j).comp (measurable_const.prodMk measurable_id)
  have hf_int : IntegrableOn (fun t => 1 - f t) (Icc (-1 : ℝ) 1) volume :=
    Integrable.of_bound (measurable_const.sub hf_m).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hf_bd t).2])]; linarith [(hf_bd t).1])
  have htot : (∫ t in Icc (-1 : ℝ) 1, (1 - f t)) ≤ 2 * τ := by
    have h1 := integral_pairRetained_snd hKm hsub i j x
    rw [integral_unifInterval_eq] at h1
    have h2 : (∫ t in Icc (-1 : ℝ) 1, f t) = 2 * volFrac (sliceInCube K i x) := by linarith
    have hf_i : IntegrableOn f (Icc (-1 : ℝ) 1) volume :=
      Integrable.of_bound hf_m.aestronglyMeasurable 1 (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bd t).1]; exact (hf_bd t).2)
    rw [integral_sub (integrableOn_const (hs := by simp)) hf_i, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Icc, h2]
    norm_num; linarith [hge i x hx]
  have hside : (∀ t ∈ Icc (-1 : ℝ) y, f t ≤ f y) ∨ (∀ t ∈ Icc y 1, f t ≤ f y) := by
    by_contra h; push Not at h
    obtain ⟨⟨t₁, ht₁, hgt₁⟩, ⟨t₂, ht₂, hgt₂⟩⟩ := h
    have hlt₁ : t₁ < y := lt_of_le_of_ne ht₁.2 (fun he => by rw [he] at hgt₁; exact lt_irrefl _ hgt₁)
    have hlt₂ : y < t₂ := lt_of_le_of_ne ht₂.1 (fun he => by rw [he] at hgt₂; exact lt_irrefl _ hgt₂)
    set θ := (y - t₁) / (t₂ - t₁)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hlc := pairRetained_logConcave hKm hKc hsub i j (x₁ := x) (x₂ := x) (y₁ := t₁) (y₂ := t₂) hθ0 hθ1
    have hx_eq : (1 - θ) * x + θ * x = x := by ring
    have hy_eq : (1 - θ) * t₁ + θ * t₂ = y := by dsimp only [θ]; field_simp [(by linarith : t₂ - t₁ ≠ 0)]; ring
    rw [hx_eq, hy_eq] at hlc
    have hmin_gt : f y < min (f t₁) (f t₂) := lt_min hgt₁ hgt₂
    have hmin_pos : 0 < min (f t₁) (f t₂) := lt_of_le_of_lt (hf_bd y).1 hmin_gt
    have hrpow : min (f t₁) (f t₂) ≤ f t₁ ^ (1 - θ) * f t₂ ^ θ := by
      calc min (f t₁) (f t₂) = min (f t₁) (f t₂) ^ (1 - θ) * min (f t₁) (f t₂) ^ θ := by
            rw [← Real.rpow_add hmin_pos]; simp
        _ ≤ f t₁ ^ (1 - θ) * f t₂ ^ θ :=
            mul_le_mul (Real.rpow_le_rpow hmin_pos.le (min_le_left _ _) (by linarith))
              (Real.rpow_le_rpow hmin_pos.le (min_le_right _ _) hθ0.le)
              (Real.rpow_nonneg hmin_pos.le _) (Real.rpow_nonneg (hf_bd t₁).1 _)
    exact not_lt_of_ge (hrpow.trans hlc) hmin_gt
  have hyl : (-1 : ℝ) ≤ y := by linarith [hy.1]
  have hyr : y ≤ 1 := by linarith [hy.2]
  rcases hside with hL | hR
  · have hle : (y - (-1)) * (1 - f y) ≤ ∫ t in Icc (-1 : ℝ) y, (1 - f t) := by
      have h1 : (∫ _t in Icc (-1 : ℝ) y, (1 - f y)) ≤ ∫ t in Icc (-1 : ℝ) y, (1 - f t) :=
        setIntegral_mono_on (integrableOn_const (hs := by simp))
          (hf_int.mono_set (Icc_subset_Icc le_rfl hyr)) measurableSet_Icc
          fun t ht => by linarith [hL t ht]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith : (0 : ℝ) ≤ y - (-1))] at h1
      exact h1
    have hmono : (∫ t in Icc (-1 : ℝ) y, (1 - f t)) ≤ ∫ t in Icc (-1 : ℝ) 1, (1 - f t) :=
      setIntegral_mono_set hf_int (Eventually.of_forall fun t => by show 0 ≤ 1 - f t; linarith [(hf_bd t).2])
        (Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hyr⟩)
    nlinarith [hy.1, (hf_bd y).2]
  · have hle : (1 - y) * (1 - f y) ≤ ∫ t in Icc y 1, (1 - f t) := by
      have h1 : (∫ _t in Icc y 1, (1 - f y)) ≤ ∫ t in Icc y 1, (1 - f t) :=
        setIntegral_mono_on (integrableOn_const (hs := by simp))
          (hf_int.mono_set (Icc_subset_Icc hyl le_rfl)) measurableSet_Icc
          fun t ht => by linarith [hR t ht]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - y)] at h1
      exact h1
    have hmono : (∫ t in Icc y 1, (1 - f t)) ≤ ∫ t in Icc (-1 : ℝ) 1, (1 - f t) :=
      setIntegral_mono_set hf_int (Eventually.of_forall fun t => by show 0 ≤ 1 - f t; linarith [(hf_bd t).2])
        (Eventually.of_forall fun t ht => ⟨hyl.trans ht.1, ht.2⟩)
    nlinarith [hy.2, (hf_bd y).2]

lemma convexOn_of_midpoint_bounded {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ Ioo (-1 : ℝ) 1, |g x| ≤ M)
    (hmid : ∀ a ∈ Ioo (-1 : ℝ) 1, ∀ b ∈ Ioo (-1 : ℝ) 1, g ((a + b) / 2) ≤ (g a + g b) / 2) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) g := by
  have hstep : ∀ (n : ℕ) {x y : ℝ}, x ∈ Ioo (-1 : ℝ) 1 → y ∈ Ioo (-1 : ℝ) 1 →
      x + (2 : ℝ) ^ n * (y - x) ∈ Ioo (-1 : ℝ) 1 →
      g y - g x ≤ (g (x + (2 : ℝ) ^ n * (y - x)) - g x) / (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => intro x y _ _ _; simp
    | succ k ih =>
      intro x y hx hy hmem
      have hmid_pt : x + (2 : ℝ) ^ k * (y - x) = (x + (x + (2 : ℝ) ^ (k + 1) * (y - x))) / 2 := by
        rw [pow_succ]; ring
      have hmem_k : x + (2 : ℝ) ^ k * (y - x) ∈ Ioo (-1 : ℝ) 1 := by
        rw [hmid_pt]; exact ⟨by linarith [hx.1, hmem.1], by linarith [hx.2, hmem.2]⟩
      have h1 := ih hx hy hmem_k
      have h2 := hmid x hx (x + (2 : ℝ) ^ (k + 1) * (y - x)) hmem
      rw [← hmid_pt] at h2
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc g y - g x ≤ (g (x + (2 : ℝ) ^ k * (y - x)) - g x) / (2 : ℝ) ^ k := h1
        _ ≤ ((g (x + (2 : ℝ) ^ (k + 1) * (y - x)) - g x) / 2) / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_right (by linarith) h2k.le
        _ = (g (x + (2 : ℝ) ^ (k + 1) * (y - x)) - g x) / (2 : ℝ) ^ (k + 1) := by
            rw [div_div, pow_succ, mul_comm (2 : ℝ)]
  have hcont : ContinuousOn g (Ioo (-1 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0 : ℝ) < 2 * M + 1)) (by norm_num : (1 / 2 : ℝ) < 1)
    set r := min (1 - x) (x + 1) / (2 * (2 : ℝ) ^ n)
    have hr : 0 < r := div_pos (lt_min (by linarith [hx.2]) (by linarith [hx.1])) (by positivity)
    refine ⟨r, hr, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul_lt : (2 : ℝ) ^ n * |y - x| < min (1 - x) (x + 1) / 2 := by
      have h1 : (2 : ℝ) ^ n * |y - x| < (2 : ℝ) ^ n * r := mul_lt_mul_of_pos_left hdist h2n_pos
      have h2 : (2 : ℝ) ^ n * r = min (1 - x) (x + 1) / 2 := by dsimp only [r]; field_simp [h2n_pos.ne']
      linarith
    have hmem_pos : x + (2 : ℝ) ^ n * (y - x) ∈ Ioo (-1 : ℝ) 1 := by
      have h1 := le_abs_self (y - x); have h2 := neg_le_abs (y - x)
      have hmin1 := min_le_left (1 - x) (x + 1); have hmin2 := min_le_right (1 - x) (x + 1)
      have ha1 : (2 : ℝ) ^ n * (y - x) ≤ (2 : ℝ) ^ n * |y - x| := mul_le_mul_of_nonneg_left h1 h2n_pos.le
      have ha2 : -(2 : ℝ) ^ n * |y - x| ≤ (2 : ℝ) ^ n * (y - x) := by nlinarith
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmem_neg : x + (2 : ℝ) ^ n * (x - y) ∈ Ioo (-1 : ℝ) 1 := by
      have h1 := le_abs_self (y - x); have h2 := neg_le_abs (y - x)
      have hmin1 := min_le_left (1 - x) (x + 1); have hmin2 := min_le_right (1 - x) (x + 1)
      have ha1 : (2 : ℝ) ^ n * (x - y) ≤ (2 : ℝ) ^ n * |y - x| := by nlinarith
      have ha2 : -(2 : ℝ) ^ n * |y - x| ≤ (2 : ℝ) ^ n * (x - y) := by nlinarith
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2xy : 2 * x - y ∈ Ioo (-1 : ℝ) 1 := by
      have h1 : |y - x| ≤ (2 : ℝ) ^ n * |y - x| := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); nlinarith [abs_nonneg (y - x)]
      have hmin1 := min_le_left (1 - x) (x + 1); have hmin2 := min_le_right (1 - x) (x + 1)
      have hab := abs_le.mp (h1.trans hmul_lt.le)
      exact ⟨by linarith [hx.1, hab.1, hab.2], by linarith [hx.2, hab.1, hab.2]⟩
    have hub1 : g y - g x ≤ 2 * M / (2 : ℝ) ^ n := by
      have h1 := hstep n hx hy hmem_pos
      have h2 := abs_le.mp (hbd _ hmem_pos); have h3 := abs_le.mp (hbd x hx)
      exact h1.trans (div_le_div_of_nonneg_right (by linarith [h2.2, h3.1]) h2n_pos.le)
    have hub2 : g x - g y ≤ 2 * M / (2 : ℝ) ^ n := by
      have h0 := hmid y hy (2 * x - y) h2xy
      rw [show (y + (2 * x - y)) / 2 = x by ring] at h0
      have hpt : x + (2 : ℝ) ^ n * (2 * x - y - x) = x + (2 : ℝ) ^ n * (x - y) := by ring
      have h1 := hstep n hx h2xy (hpt ▸ hmem_neg)
      rw [hpt] at h1
      have h2 := abs_le.mp (hbd _ hmem_neg); have h3 := abs_le.mp (hbd x hx)
      have h4 : g (2 * x - y) - g x ≤ 2 * M / (2 : ℝ) ^ n :=
        h1.trans (div_le_div_of_nonneg_right (by linarith [h2.2, h3.1]) h2n_pos.le)
      linarith
    have hltε : 2 * M / (2 : ℝ) ^ n < ε := by
      rw [one_div_pow] at hn
      have h1 : (2 * M + 1) * ((2 : ℝ) ^ n)⁻¹ < ε := by
        have hpos : (0 : ℝ) < 2 * M + 1 := by linarith
        have h2 := (lt_div_iff₀ hpos).mp hn
        rw [one_div] at h2
        rwa [mul_comm] at h2
      have h2 : 2 * M / (2 : ℝ) ^ n ≤ (2 * M + 1) * ((2 : ℝ) ^ n)⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h2n_pos.le)
      linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdyad : ∀ (k m : ℕ), m ≤ 2 ^ k → ∀ a ∈ Ioo (-1 : ℝ) 1, ∀ b ∈ Ioo (-1 : ℝ) 1,
      let θ : ℝ := (m : ℝ) / (2 : ℝ) ^ k
      g ((1 - θ) * a + θ * b) ≤ (1 - θ) * g a + θ * g b := by
    intro k; induction k with
    | zero =>
      intro m hm a _ b _
      interval_cases m <;> simp
    | succ r ih =>
      intro m hm a ha b hb
      dsimp only
      by_cases heven : Even m
      · obtain ⟨q, rfl⟩ := heven
        have hq : q ≤ 2 ^ r := by rw [pow_succ'] at hm; omega
        have hθ : ((q + q : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) = (q : ℝ) / (2 : ℝ) ^ r := by
          push_cast; rw [pow_succ]; ring
        rw [hθ]; exact ih q hq a ha b hb
      · obtain ⟨q, rfl⟩ := Nat.not_even_iff_odd.mp heven
        have hq1 : q ≤ 2 ^ r := by rw [pow_succ'] at hm; omega
        have hq2 : q + 1 ≤ 2 ^ r := by rw [pow_succ'] at hm; omega
        set θ₁ : ℝ := (q : ℝ) / (2 : ℝ) ^ r
        set θ₂ : ℝ := ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r
        set θ : ℝ := ((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)
        have hθ_eq : θ = (θ₁ + θ₂) / 2 := by dsimp only [θ, θ₁, θ₂]; push_cast; rw [pow_succ]; ring
        have hp1 : (1 - θ₁) * a + θ₁ * b ∈ Ioo (-1 : ℝ) 1 := by
          have h0 : 0 ≤ θ₁ := by positivity
          have h1 : θ₁ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hq1)
          have h1' : 0 ≤ 1 - θ₁ := by linarith
          exact ⟨by rcases eq_or_lt_of_le h0 with h00 | h0' <;> nlinarith [ha.1, hb.1, h1'],
            by rcases eq_or_lt_of_le h0 with h00 | h0' <;> nlinarith [ha.2, hb.2, h1']⟩
        have hp2 : (1 - θ₂) * a + θ₂ * b ∈ Ioo (-1 : ℝ) 1 := by
          have h0 : 0 ≤ θ₂ := by positivity
          have h1 : θ₂ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hq2)
          have h1' : 0 ≤ 1 - θ₂ := by linarith
          exact ⟨by rcases eq_or_lt_of_le h0 with h00 | h0' <;> nlinarith [ha.1, hb.1, h1'],
            by rcases eq_or_lt_of_le h0 with h00 | h0' <;> nlinarith [ha.2, hb.2, h1']⟩
        have hm1 := hmid _ hp1 _ hp2
        have harg : (((1 - θ₁) * a + θ₁ * b) + ((1 - θ₂) * a + θ₂ * b)) / 2 = (1 - θ) * a + θ * b := by
          rw [hθ_eq]; ring
        rw [harg] at hm1
        have hi1 := ih q hq1 a ha b hb
        have hi2 := ih (q + 1) hq2 a ha b hb
        dsimp only at hi1 hi2
        calc g ((1 - θ) * a + θ * b) ≤ (g ((1 - θ₁) * a + θ₁ * b) + g ((1 - θ₂) * a + θ₂ * b)) / 2 := hm1
          _ ≤ (((1 - θ₁) * g a + θ₁ * g b) + ((1 - θ₂) * g a + θ₂ * g b)) / 2 := by linarith
          _ = (1 - θ) * g a + θ * g b := by rw [hθ_eq]; ring
  refine ⟨convex_Ioo (-1) 1, fun a ha b hb c d hc hd hcd => ?_⟩
  have hc_eq : c = 1 - d := by linarith
  subst hc_eq; simp only [smul_eq_mul]
  let θ_seq : ℕ → ℝ := fun k => (Nat.floor (d * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k
  have hθ_tend : Tendsto θ_seq atTop (𝓝 d) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hfl1 : (Nat.floor (d * (2 : ℝ) ^ k) : ℝ) ≤ d * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hfl2 : d * (2 : ℝ) ^ k < (Nat.floor (d * (2 : ℝ) ^ k) : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs : |θ_seq k - d| ≤ ((2 : ℝ) ^ k)⁻¹ := by
      dsimp only [θ_seq]; rw [abs_le]; constructor
      · have h1 : d * (2 : ℝ) ^ k - 1 ≤ (Nat.floor (d * (2 : ℝ) ^ k) : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr h2k.le)
        rw [sub_mul, mul_assoc, mul_inv_cancel₀ h2k.ne', mul_one, one_mul, ← div_eq_mul_inv] at hmul; linarith
      · have hmul := mul_le_mul_of_nonneg_right hfl1 (inv_nonneg.mpr h2k.le)
        rw [mul_assoc, mul_inv_cancel₀ h2k.ne', mul_one, ← div_eq_mul_inv] at hmul
        linarith [inv_nonneg.mpr h2k.le]
    have hpow_le : ((2 : ℝ) ^ k)⁻¹ ≤ (1 / 2 : ℝ) ^ N := by
      rw [one_div_pow, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    linarith
  have hd1 : 0 ≤ 1 - d := by linarith
  have hmem_d : (1 - d) * a + d * b ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by rcases eq_or_lt_of_le hd with rfl | hd' <;> nlinarith [ha.1, hb.1, hd1],
     by rcases eq_or_lt_of_le hd with rfl | hd' <;> nlinarith [ha.2, hb.2, hd1]⟩
  have h1 : Tendsto (fun k => g ((1 - θ_seq k) * a + θ_seq k * b)) atTop (𝓝 (g ((1 - d) * a + d * b))) := by
    refine (hcont.continuousAt (isOpen_Ioo.mem_nhds hmem_d)).tendsto.comp ?_
    exact (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hθ_tend).mul_const a).add
      (hθ_tend.mul_const b)
  have h2 : Tendsto (fun k => (1 - θ_seq k) * g a + θ_seq k * g b) atTop (𝓝 ((1 - d) * g a + d * g b)) :=
    (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hθ_tend).mul_const (g a)).add
      (hθ_tend.mul_const (g b))
  refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => ?_)
  have hle : Nat.floor (d * (2 : ℝ) ^ k) ≤ 2 ^ k := by
    refine Nat.floor_le_of_le ?_
    have : d * (2 : ℝ) ^ k ≤ 1 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    simpa using this
  exact hdyad k (Nat.floor (d * (2 : ℝ) ^ k)) hle a ha b hb

lemma slice_mean_diff_bound (hG : Inputs.Goel278G) {d : ℕ} {K : Set (Space (d + 2))}
    (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hsub : K ⊆ cube (d + 2)) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t))
    (i : Fin (d + 2)) (j : Fin (d + 1)) :
    let Δ_i := ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K i t))) ∂Inputs.unifInterval
    |retainedCentroid (sliceInCube K i (2 / 3)) j - retainedCentroid (sliceInCube K i (-(2 / 3))) j| ≤
      6 * |covY K i (i.succAbove j)| + 600 * Δ_i := by
  dsimp only
  have := unifInterval_isProbabilityMeasure
  obtain ⟨_C_mid, _, hmid_bds⟩ := slice_midpoint_bounds hG
  have hKm : MeasurableSet K := hKcl.measurableSet
  have hmarg := marginal_law_unif_estimates hKcl hsub hτ0 hτ1 hge
  have hp_pos : 0 < volFrac K := by linarith [hmarg.1]
  have := law_unif_isProbabilityMeasure hKm hsub hp_pos
  let V : ℝ → ℝ := fun r => -Real.log (volFrac (sliceInCube K i r))
  let u : ℝ → ℝ := fun r => retainedCentroid (sliceInCube K i r) j
  have hVcv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) V := negLogSlice_convexOn hKm hKcv hsub i (by linarith) (hge i)
  have hVbd : ∀ r ∈ Ioo (-1 : ℝ) 1, 0 ≤ V r ∧ V r ≤ 2 * τ := fun r hr => by
    have hq_pos : 0 < volFrac (sliceInCube K i r) := lt_of_lt_of_le (by linarith) (hge i r hr)
    have hq_le1 : volFrac (sliceInCube K i r) ≤ 1 := volFrac_le_one (sliceInCube_subset_cube hsub i r)
    exact ⟨neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_le1),
      (neg_log_one_sub_le (by linarith) (by linarith)).trans'
        (neg_le_neg (Real.log_le_log (by linarith) (hge i r hr)))⟩
  have hu_bd : ∀ r ∈ Ioo (-1 : ℝ) 1, |u r| ≤ 1 := fun r _ =>
    retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i r).measurableSet
      (sliceInCube_subset_cube hsub i r) j
  let gp : ℝ → ℝ := fun r => 6 * V r + u r
  let gm : ℝ → ℝ := fun r => 6 * V r - u r
  have hgp_cv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) gp := by
    refine convexOn_of_midpoint_bounded (M := 2) (by norm_num) (fun r hr => ?_) (fun a ha b hb => ?_)
    · have h1 := hVbd r hr; have h2 := abs_le.mp (hu_bd r hr); rw [abs_le]; dsimp only [gp]; constructor <;> linarith
    · have h := (hmid_bds hKcl hKcv hsub hτ0 hτ1 hge i ha hb).2.2.1 j
      have h1 := (abs_le.mp h).1; dsimp only [gp, V, u] at *; linarith
  have hgm_cv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) gm := by
    refine convexOn_of_midpoint_bounded (M := 2) (by norm_num) (fun r hr => ?_) (fun a ha b hb => ?_)
    · have h1 := hVbd r hr; have h2 := abs_le.mp (hu_bd r hr); rw [abs_le]; dsimp only [gm]; constructor <;> linarith
    · have h := (hmid_bds hKcl hKcv hsub hτ0 hτ1 hge i ha hb).2.2.1 j
      have h2 := (abs_le.mp h).2; dsimp only [gm, V, u] at *; linarith
  have hhinge := convexOn_hinge_bounds (M := 2 * τ) (by linarith) hVcv hVbd
  set sV := derivWithin V (Ioi 0) 0
  set sp := derivWithin gp (Ioi 0) 0
  set sm := derivWithin gm (Ioi 0) 0
  have hsum_s : sp + sm = 12 * sV := by
    have h0 : (0 : ℝ) ∈ interior (Ioo (-1 : ℝ) 1) := by rw [interior_Ioo]; norm_num
    have hdp : HasDerivWithinAt gp sp (Ioi 0) 0 := (hgp_cv.differentiableWithinAt_Ioi_of_mem_interior h0).hasDerivWithinAt
    have hdm : HasDerivWithinAt gm sm (Ioi 0) 0 := (hgm_cv.differentiableWithinAt_Ioi_of_mem_interior h0).hasDerivWithinAt
    have hdV : HasDerivWithinAt V sV (Ioi 0) 0 := (hVcv.differentiableWithinAt_Ioi_of_mem_interior h0).hasDerivWithinAt
    have h1 : HasDerivWithinAt (fun r => gp r + gm r) (sp + sm) (Ioi 0) 0 := hdp.add hdm
    have h2 : HasDerivWithinAt (fun r => 12 * V r) (12 * sV) (Ioi 0) 0 := hdV.const_mul 12
    have heq : (fun r => gp r + gm r) = fun r => 12 * V r := by ext r; dsimp only [gp, gm]; ring
    rw [heq] at h1
    rw [← h1.derivWithin (uniqueDiffWithinAt_Ioi 0), h2.derivWithin (uniqueDiffWithinAt_Ioi 0)]
  let WV : ℝ → ℝ := fun r => V r - V 0 - sV * r
  let au : ℝ := (sp - sm) / 2
  have hu_err : ∀ r ∈ Ioo (-1 : ℝ) 1, |u r - u 0 - au * r| ≤ 6 * WV r := by
    intro r hr
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have hWp : 0 ≤ gp r - gp 0 - sp * r := by
      have := convexOn_sub_ge_rightDeriv_mul hgp_cv h0 hr; simp only [sub_zero] at this; linarith
    have hWm : 0 ≤ gm r - gm 0 - sm * r := by
      have := convexOn_sub_ge_rightDeriv_mul hgm_cv h0 hr; simp only [sub_zero] at this; linarith
    have hadd : (gp r - gp 0 - sp * r) + (gm r - gm 0 - sm * r) = 12 * WV r := by
      dsimp only [gp, gm, WV]; linear_combination -r * hsum_s
    have hsub_eq : (gp r - gp 0 - sp * r) - (gm r - gm 0 - sm * r) = 2 * (u r - u 0 - au * r) := by
      dsimp only [gp, gm, au]; ring
    rw [abs_le]; constructor <;> linarith
  -- Integrate `(y i - meanY K i) * (u (y i) - u 0 - au * y i)` under `law (unif K)`!
  set Δ_i := ∫ t, (3 * t ^ 2 - 1) * V t ∂Inputs.unifInterval
  have hcov_err : |covY K i (i.succAbove j) - au * varY K i| ≤ 72 * Δ_i := by
    have hae_Q : ∀ᵐ y ∂(law (unif K)), y ∈ cube (d + 2) := (ae_law_unif_mem hKm).mono fun y hy => hsub hy
    have hmean0 : (∫ y, (y i - meanY K i) ∂(law (unif K))) = 0 := by
      have hiy : Integrable (fun y : Space (d + 2) => y i) (law (unif K)) :=
        Integrable.of_bound (continuous_apply i).aestronglyMeasurable 1
          (hae_Q.mono fun y hy => by rw [Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)))
      rw [integral_sub hiy (integrable_const _)]
      have huniv : (law (unif K)).real Set.univ = 1 := by simp [Measure.real]
      have hme : (∫ y, y i ∂(law (unif K))) = meanY K i := congrFun (sliceTestVec_id_eq_retainedCentroid hKm hsub) i
      simp only [integral_const, smul_eq_mul, huniv, one_mul, hme, sub_self]
    have hcov_eq : covY K i (i.succAbove j) = ∫ y, (y i - meanY K i) * u (y i) ∂(law (unif K)) := by
      have := cubeProb_isProbabilityMeasure (d + 2)
      have hF1 : Integrable (K.indicator (fun y : Space (d + 2) => (y i - meanY K i) * y (i.succAbove j))) (cubeProb (d + 2)) :=
        Integrable.of_bound ((((continuous_apply i).sub continuous_const).mul (continuous_apply (i.succAbove j))).measurable.indicator hKm).aestronglyMeasurable
          3 (ae_cubeProb_mem (d + 2) |>.mono fun y hy => by
            by_cases hyK : y ∈ K
            · rw [indicator_of_mem hyK, Real.norm_eq_abs, abs_mul]
              have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
              have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
              have hy2 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) (i.succAbove j) (mem_univ _)
              have ha1 : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩
              have ha2 : |y (i.succAbove j)| ≤ 1 := abs_le.mpr hy2
              nlinarith [abs_nonneg (y i - meanY K i), abs_nonneg (y (i.succAbove j))]
            · rw [indicator_of_notMem hyK, norm_zero]; norm_num)
      have h1 : covY K i (i.succAbove j) = ∫ y, (y i - meanY K i) * y (i.succAbove j) ∂(law (unif K)) := by
        unfold covY
        have hi1 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * y (i.succAbove j)) (law (unif K)) :=
          Integrable.of_bound (((continuous_apply i).sub continuous_const).mul (continuous_apply (i.succAbove j))).aestronglyMeasurable
            3 (hae_Q.mono fun y hy => by
              rw [Real.norm_eq_abs, abs_mul]
              have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
              have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
              have hy2 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) (i.succAbove j) (mem_univ _)
              have ha1 : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩
              have ha2 : |y (i.succAbove j)| ≤ 1 := abs_le.mpr hy2
              nlinarith [abs_nonneg (y i - meanY K i), abs_nonneg (y (i.succAbove j))])
        have hi2 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * meanY K (i.succAbove j)) (law (unif K)) :=
          (Integrable.of_bound ((continuous_apply i).sub continuous_const).aestronglyMeasurable 3
            (hae_Q.mono fun y hy => by
              change |y i - meanY K i| ≤ 3
              have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
              have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
              exact abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩)).mul_const _
        have hrew : (fun y : Space (d + 2) => (y i - meanY K i) * (y (i.succAbove j) - meanY K (i.succAbove j))) =
            fun y => (y i - meanY K i) * y (i.succAbove j) - (y i - meanY K i) * meanY K (i.succAbove j) := by ext y; ring
        rw [hrew, integral_sub hi1 hi2, integral_mul_const, hmean0, zero_mul, sub_zero]
      rw [h1, integral_law_unif_slice_fubini hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht)) _ hF1,
        integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht))
          (fun t => (t - meanY K i) * u t)
          ((measurable_id.sub measurable_const).mul (measurable_retainedCentroid_slice hKm hsub i j))
          ⟨3, fun t ht => by
            rw [abs_mul]
            have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
            have ha1 : |t - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1, h1.1, h1.2, hτ1], by linarith [ht.2, h1.1, h1.2, hτ1]⟩
            have ha2 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i t).measurableSet
              (sliceInCube_subset_cube hsub i t) j
            nlinarith [abs_nonneg (t - meanY K i), abs_nonneg (u t)]⟩]
      congr 1; refine integral_congr_ae (ae_unifInterval_mem.mono fun t ht => ?_)
      dsimp only
      have hin : (∫ z, (Fin.insertNth (α := fun _ => ℝ) i t z i - meanY K i) *
          Fin.insertNth (α := fun _ => ℝ) i t z (i.succAbove j) ∂(law (unif (sliceInCube K i t)))) =
          (t - meanY K i) * u t := by
        simp_rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, integral_const_mul]
        congr 1; exact congrFun (sliceTestVec_id_eq_retainedCentroid (sliceInCube_isClosed hKcl i t).measurableSet
          (sliceInCube_subset_cube hsub i t)) j
      rw [hin]
    have hvar_eq : au * varY K i = ∫ y, (y i - meanY K i) * (u 0 + au * y i) ∂(law (unif K)) := by
      have hi1 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * u 0) (law (unif K)) :=
        (Integrable.of_bound ((continuous_apply i).sub continuous_const).aestronglyMeasurable 3
          (hae_Q.mono fun y hy => by
            change |y i - meanY K i| ≤ 3
            have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            exact abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩)).mul_const _
      have hi2 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * (au * (y i - meanY K i))) (law (unif K)) := by
        have hbase : Integrable (fun y : Space (d + 2) => (y i - meanY K i) ^ 2) (law (unif K)) :=
          Integrable.of_bound (((continuous_apply i).sub continuous_const).pow 2).aestronglyMeasurable 9
            (hae_Q.mono fun y hy => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              have h1 := abs_le.mp (hmarg.2.2.2.2.1 i); have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
              have ha : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩
              nlinarith [abs_nonneg (y i - meanY K i)])
        exact (hbase.const_mul au).congr (Eventually.of_forall fun y => by ring)
      have hi3 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * (au * meanY K i)) (law (unif K)) :=
        (Integrable.of_bound ((continuous_apply i).sub continuous_const).aestronglyMeasurable 3
          (hae_Q.mono fun y hy => by
            change |y i - meanY K i| ≤ 3
            have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            exact abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩)).mul_const _
      have hi12 : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * u 0 + (y i - meanY K i) * (au * (y i - meanY K i))) (law (unif K)) :=
        hi1.add hi2
      have hrew : (fun y : Space (d + 2) => (y i - meanY K i) * (u 0 + au * y i)) =
          fun y => ((y i - meanY K i) * u 0 + (y i - meanY K i) * (au * (y i - meanY K i))) +
            (y i - meanY K i) * (au * meanY K i) := by ext y; ring
      rw [hrew, integral_add hi12 hi3, integral_add hi1 hi2, integral_mul_const, integral_mul_const,
        hmean0, zero_mul, zero_mul, zero_add, add_zero]
      have h2 : (fun y : Space (d + 2) => (y i - meanY K i) * (au * (y i - meanY K i))) =
          fun y => au * ((y i - meanY K i) * (y i - meanY K i)) := by ext y; ring
      rw [h2, integral_const_mul]; rfl
    have hdiff_eq : covY K i (i.succAbove j) - au * varY K i =
        (volFrac K)⁻¹ * ∫ t, volFrac (sliceInCube K i t) * ((t - meanY K i) * (u t - u 0 - au * t)) ∂Inputs.unifInterval := by
      rw [hcov_eq, hvar_eq]
      have hi_l : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * u (y i)) (law (unif K)) :=
        Integrable.of_bound ((((continuous_apply i).sub continuous_const).measurable.mul
          ((measurable_retainedCentroid_slice hKm hsub i j).comp (measurable_pi_apply i))).aestronglyMeasurable) 3
          (hae_Q.mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]; have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            have ha1 : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩
            have ha2 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i (y i)).measurableSet
              (sliceInCube_subset_cube hsub i (y i)) j
            nlinarith [abs_nonneg (y i - meanY K i), abs_nonneg (u (y i))])
      have hi_r : Integrable (fun y : Space (d + 2) => (y i - meanY K i) * (u 0 + au * y i)) (law (unif K)) :=
        Integrable.of_bound ((((continuous_apply i).sub continuous_const).mul
          (continuous_const.add (continuous_const.mul (continuous_apply i)))).aestronglyMeasurable) (3 * (|u 0| + |au|))
          (hae_Q.mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]; have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
            have hy1 := (Witnesses.cube_eq_pi (d + 2) ▸ hy) i (mem_univ i)
            have ha1 : |y i - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [hy1.1, h1.1, h1.2, hτ0, hτ1], by linarith [hy1.2, h1.1, h1.2, hτ0, hτ1]⟩
            have ha2 : |u 0 + au * y i| ≤ |u 0| + |au| := (abs_add_le _ _).trans (by
              rw [abs_mul]; have : |y i| ≤ 1 := abs_le.mpr hy1; nlinarith [abs_nonneg au])
            exact mul_le_mul ha1 ha2 (abs_nonneg _) (by norm_num))
      rw [← integral_sub hi_l hi_r]
      have hrew : (fun y : Space (d + 2) => (y i - meanY K i) * u (y i) - (y i - meanY K i) * (u 0 + au * y i)) =
          fun y => (y i - meanY K i) * (u (y i) - u 0 - au * y i) := by ext y; ring
      rw [hrew]
      exact integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht))
        (fun t => (t - meanY K i) * (u t - u 0 - au * t))
        ((measurable_id.sub measurable_const).mul
          (((measurable_retainedCentroid_slice hKm hsub i j).sub measurable_const).sub (measurable_const.mul measurable_id)))
        ⟨3 * (2 + |au|), fun t ht => by
          rw [abs_mul]; have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
          have ha1 : |t - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1, h1.1, h1.2, hτ1], by linarith [ht.2, h1.1, h1.2, hτ1]⟩
          have ha2 : |u t - u 0 - au * t| ≤ 2 + |au| := by
            have hu1 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i t).measurableSet
              (sliceInCube_subset_cube hsub i t) j
            have hu0 := retainedCentroid_coord_abs_le_one (sliceInCube_isClosed hKcl i 0).measurableSet
              (sliceInCube_subset_cube hsub i 0) j
            have hta : |au * t| ≤ |au| := by rw [abs_mul]; have : |t| ≤ 1 := abs_le.mpr ht; nlinarith [abs_nonneg au]
            linarith [abs_sub (u t - u 0) (au * t), abs_sub (u t) (u 0)]
          exact mul_le_mul ha1 ha2 (abs_nonneg _) (by norm_num)⟩
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
    have hW_int : Integrable WV Inputs.unifInterval :=
      Integrable.of_bound ((((measurable_volFrac_slice hKm hsub i).log.neg).sub measurable_const).sub
        (measurable_const.mul measurable_id)).aestronglyMeasurable (6 * τ) (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hhinge.2.1 t ht).1]; linarith [(hhinge.2.1 t ht).2])
    have hI_int : Integrable (fun t => volFrac (sliceInCube K i t) * ((t - meanY K i) * (u t - u 0 - au * t))) Inputs.unifInterval :=
      Integrable.of_bound ((measurable_volFrac_slice hKm hsub i).mul ((measurable_id.sub measurable_const).mul
        (((measurable_retainedCentroid_slice hKm hsub i j).sub measurable_const).sub (measurable_const.mul measurable_id)))).aestronglyMeasurable
        (3 * (2 + |au|)) (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (volFrac_nonneg _), abs_mul]
          have h1 := abs_le.mp (hmarg.2.2.2.2.1 i); have hq1 := volFrac_le_one (sliceInCube_subset_cube hsub i t)
          have ha1 : |t - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1, h1.1, h1.2, hτ1], by linarith [ht.2, h1.1, h1.2, hτ1]⟩
          have ha2 : |u t - u 0 - au * t| ≤ 2 + |au| := by
            have hu1 := hu_bd t ht; have hu0 := hu_bd 0 (by norm_num)
            have hta : |au * t| ≤ |au| := by rw [abs_mul]; have : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩; nlinarith [abs_nonneg au]
            linarith [abs_sub (u t - u 0) (au * t), abs_sub (u t) (u 0)]
          have h3 : |t - meanY K i| * |u t - u 0 - au * t| ≤ 3 * (2 + |au|) := mul_le_mul ha1 ha2 (abs_nonneg _) (by norm_num)
          exact (mul_le_mul hq1 h3 (by positivity) (by norm_num)).trans (by rw [one_mul]))
    have hI_le : |∫ t, volFrac (sliceInCube K i t) * ((t - meanY K i) * (u t - u 0 - au * t)) ∂Inputs.unifInterval| ≤
        36 * Δ_i := by
      calc |∫ t, volFrac (sliceInCube K i t) * ((t - meanY K i) * (u t - u 0 - au * t)) ∂Inputs.unifInterval|
          ≤ ∫ t, |volFrac (sliceInCube K i t) * ((t - meanY K i) * (u t - u 0 - au * t))| ∂Inputs.unifInterval := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := Inputs.unifInterval) (fun t => volFrac (sliceInCube K i t) * ((t - meanY K i) * (u t - u 0 - au * t)))
        _ ≤ ∫ t, 18 * WV t ∂Inputs.unifInterval := by
            refine integral_mono_ae hI_int.abs (hW_int.const_mul 18) (ae_unifInterval_mem.mono fun t ht => ?_)
            dsimp only; rw [abs_mul, abs_mul, abs_of_nonneg (volFrac_nonneg _)]
            have hq1 := volFrac_le_one (sliceInCube_subset_cube hsub i t)
            have h1 := abs_le.mp (hmarg.2.2.2.2.1 i)
            have ha1 : |t - meanY K i| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1, h1.1, h1.2, hτ1], by linarith [ht.2, h1.1, h1.2, hτ1]⟩
            have ha2 := hu_err t ht
            have h3 : |t - meanY K i| * |u t - u 0 - au * t| ≤ 18 * WV t := by
              have := mul_le_mul ha1 ha2 (abs_nonneg _) (by norm_num); linarith
            exact (mul_le_mul hq1 h3 (by positivity) (by norm_num)).trans (by rw [one_mul])
        _ = 18 * ∫ t, WV t ∂Inputs.unifInterval := integral_const_mul 18 _
        _ ≤ 18 * (2 * Δ_i) := mul_le_mul_of_nonneg_left hhinge.2.2.2.2.1 (by norm_num)
        _ = 36 * Δ_i := by ring
    have hinv2 : (volFrac K)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp_pos (by norm_num)]; linarith [hmarg.1]
    exact (mul_le_mul hinv2 hI_le (abs_nonneg _) (by norm_num)).trans (by ring_nf; rfl)
  have hau_le : |au| ≤ 4 * (|covY K i (i.succAbove j)| + 72 * Δ_i) := by
    have hv1 : (1 / 4 : ℝ) ≤ varY K i := (hmarg.2.2.2.2.2.2.1 i).1
    have h1 : |au| * varY K i ≤ |covY K i (i.succAbove j)| + 72 * Δ_i := by
      have h2 := abs_le.mp hcov_err
      have h3 : |au * varY K i| ≤ |covY K i (i.succAbove j)| + 72 * Δ_i := by
        have hsub := abs_sub_abs_le_abs_sub (au * varY K i) (covY K i (i.succAbove j))
        rw [abs_sub_comm] at hsub; linarith
      rwa [abs_mul, abs_of_pos (show 0 < varY K i by linarith)] at h3
    nlinarith [abs_nonneg au]
  have hΔ0 : 0 ≤ Δ_i := hhinge.2.2.1
  have hW_p : WV (2 / 3) ≤ 15 * Δ_i := by
    have h1 := hhinge.2.2.2.2.2 (2 / 3) (by norm_num)
    have h72 : (8 : ℝ) / (1 - (2 / 3 : ℝ) ^ 2) = 72 / 5 := by norm_num
    change WV (2 / 3) ≤ (8 : ℝ) / (1 - (2 / 3 : ℝ) ^ 2) * Δ_i at h1
    rw [h72] at h1; linarith
  have hW_m : WV (-(2 / 3)) ≤ 15 * Δ_i := by
    have h1 := hhinge.2.2.2.2.2 (-(2 / 3)) (by norm_num)
    have h72 : (8 : ℝ) / (1 - (-(2 / 3 : ℝ)) ^ 2) = 72 / 5 := by norm_num
    change WV (-(2 / 3)) ≤ (8 : ℝ) / (1 - (-(2 / 3 : ℝ)) ^ 2) * Δ_i at h1
    rw [h72] at h1; linarith
  have hp := abs_le.mp ((hu_err (2 / 3) (by norm_num)).trans (show 6 * WV (2 / 3) ≤ 90 * Δ_i by linarith))
  have hm := abs_le.mp ((hu_err (-(2 / 3)) (by norm_num)).trans (show 6 * WV (-(2 / 3)) ≤ 90 * Δ_i by linarith))
  have habs_au := abs_le.mp hau_le
  change |u (2 / 3) - u (-(2 / 3))| ≤ _
  rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hm.1, hm.2, habs_au.1, habs_au.2, hΔ0, abs_nonneg (covY K i (i.succAbove j))]

/-! ### Quantile Maps and Interior `C^2` Mollifier -/

lemma intervalIntegral_comp_mul_deriv_local {a b : ℝ} (hab : a ≤ b)
    {Q Q' g : ℝ → ℝ}
    (hQ_deriv : ∀ s ∈ Icc a b, HasDerivAt Q (Q' s) s)
    (hQ'_cont : ContinuousOn Q' (Icc a b))
    (hQ_mono : MonotoneOn Q (Icc a b))
    (hg_cont : ContinuousOn g (Icc (Q a) (Q b))) :
    (∫ s in a..b, g (Q s) * Q' s) = ∫ y in Q a..Q b, g y := by
  let gext : ℝ → ℝ := fun y => g (max (Q a) (min (Q b) y))
  have hgext_cont : Continuous gext :=
    hg_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun y =>
      ⟨le_max_left _ _, max_le (hQ_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab) (min_le_left _ _)⟩
  let H : ℝ → ℝ := fun s => ∫ y in Q a..Q s, gext y
  have hQ_cont : ContinuousOn Q (Icc a b) := fun s hs => (hQ_deriv s hs).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (f' := fun s => gext (Q s) * Q' s) (a := a) (b := b)
    (fun s hs => by
      have hsI : s ∈ Icc a b := by rwa [uIcc_of_le hab] at hs
      exact (intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable (Q a) (Q s))
        hgext_cont.stronglyMeasurable.stronglyMeasurableAtFilter hgext_cont.continuousAt).comp s (hQ_deriv s hsI))
    (IntegrableOn.intervalIntegrable (by
      rw [uIcc_of_le hab]; exact ((hgext_cont.comp_continuousOn hQ_cont).mul hQ'_cont).integrableOn_compact isCompact_Icc))
  have hlhs : (∫ s in a..b, g (Q s) * Q' s) = ∫ s in a..b, gext (Q s) * Q' s :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hab] at hs
      have hmem : Q s ∈ Icc (Q a) (Q b) := ⟨hQ_mono ⟨le_rfl, hab⟩ hs hs.1, hQ_mono hs ⟨hab, le_rfl⟩ hs.2⟩
      simp [gext, min_eq_right hmem.2, max_eq_right hmem.1]
  have hrhs : (∫ y in Q a..Q b, gext y) = ∫ y in Q a..Q b, g y :=
    intervalIntegral.integral_congr fun y hy => by
      rw [uIcc_of_le (hQ_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)] at hy
      simp [gext, min_eq_right hy.2, max_eq_right hy.1]
  rw [hlhs, hftc]; simp [H, hrhs]

lemma logConcave_quantile_exists {f : ℝ → ℝ} {q τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hf_m : Measurable f) (hf_bd : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_int : (∫ y in Icc (-1 : ℝ) 1, f y) = 2 * q) (hq_ge : 1 - τ ≤ q) (hq_le : q ≤ 1)
    (hf_int_ge : ∀ y ∈ Icc (-(15 / 16 : ℝ)) (15 / 16), 1 - 32 * τ ≤ f y)
    (hf_lc : ∀ y₁ y₂ θ : ℝ, 0 < θ → θ < 1 → f y₁ ^ (1 - θ) * f y₂ ^ θ ≤ f ((1 - θ) * y₁ + θ * y₂)) :
    ∃ Q Q' : ℝ → ℝ,
      (∀ s ∈ Ioo (0 : ℝ) 1, Q s ∈ Ioo (-1 : ℝ) 1 ∧ 0 < f (Q s) ∧
        Q' s = 2 * q / f (Q s) ∧ 0 < Q' s ∧ HasDerivAt Q (Q' s) s ∧
        min s (1 - s) * Q' s ≤ 2 ∧ |Q s - (2 * s - 1)| ≤ 8 * τ) ∧
      StrictMonoOn Q (Ioo (0 : ℝ) 1) ∧
      ContinuousOn Q' (Ioo (0 : ℝ) 1) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
        (∫ s in a..b, Q s) = ∫ y in Q a..Q b, y * (f y / (2 * q))) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
        |(∫ s in ε..(1 - ε), Q s) - (∫ y in (-1 : ℝ)..1, y * (f y / (2 * q)))| ≤ 2 * ε) := by
  have hq_pos : 0 < q := by linarith
  let p : ℝ → ℝ := fun y => f y / (2 * q)
  have hp_bd : ∀ y, 0 ≤ p y ∧ p y ≤ 1 := fun y =>
    ⟨div_nonneg (hf_bd y).1 (by linarith), (div_le_one (by linarith)).mpr (by linarith [(hf_bd y).2])⟩
  have hp_int1 : (∫ y in Icc (-1 : ℝ) 1, p y) = 1 := by
    dsimp only [p]; rw [integral_div, hf_int, div_self (by linarith)]
  let S : Set ℝ := {y ∈ Icc (-1 : ℝ) 1 | 0 < f y}
  have hS_ne : S.Nonempty := ⟨0, by norm_num, by linarith [hf_int_ge 0 (by norm_num)]⟩
  have hS_bddB : BddBelow S := ⟨-1, fun _ h => h.1.1⟩
  have hS_bddA : BddAbove S := ⟨1, fun _ h => h.1.2⟩
  set a₀ := sInf S
  set b₀ := sSup S
  have ha₀_le : -1 ≤ a₀ := le_csInf hS_ne fun _ h => h.1.1
  have ha₀_int : a₀ ≤ -(15 / 16 : ℝ) := csInf_le hS_bddB ⟨by norm_num, by linarith [hf_int_ge (-(15 / 16)) (by norm_num)]⟩
  have hb₀_int : (15 / 16 : ℝ) ≤ b₀ := le_csSup hS_bddA ⟨by norm_num, by linarith [hf_int_ge (15 / 16) (by norm_num)]⟩
  have hb₀_le : b₀ ≤ 1 := csSup_le hS_ne fun _ h => h.1.2
  have hf_pos_oo : ∀ y ∈ Ioo a₀ b₀, 0 < f y := by
    intro y hy
    obtain ⟨y₁, hy₁S, hy₁⟩ := exists_lt_of_csInf_lt hS_ne hy.1
    obtain ⟨y₂, hy₂S, hy₂⟩ := exists_lt_of_lt_csSup hS_ne hy.2
    set θ := (y - y₁) / (y₂ - y₁)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hlc := hf_lc y₁ y₂ θ hθ0 hθ1
    rw [show (1 - θ) * y₁ + θ * y₂ = y by dsimp only [θ]; field_simp [(by linarith : y₂ - y₁ ≠ 0)]; ring] at hlc
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hy₁S.2 _) (Real.rpow_pos_of_pos hy₂S.2 _)) hlc
  have hf_zero_out : ∀ y ∈ Icc (-1 : ℝ) 1, y < a₀ ∨ b₀ < y → f y = 0 := by
    intro y hy hout; by_contra hne
    have hpos : 0 < f y := lt_of_le_of_ne (hf_bd y).1 (Ne.symm hne)
    rcases hout with hL | hR
    · exact not_lt_of_ge (csInf_le hS_bddB ⟨hy, hpos⟩) hL
    · exact not_lt_of_ge (le_csSup hS_bddA ⟨hy, hpos⟩) hR
  have hV_cv : ConvexOn ℝ (Ioo a₀ b₀) (fun y => -Real.log (f y)) := by
    refine ⟨convex_Ioo a₀ b₀, fun y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12 => ?_⟩
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁0; · simp [show c₂ = 1 by linarith]
    rcases eq_or_lt_of_le hc₂ with rfl | hc₂0; · simp [show c₁ = 1 by linarith]
    have hc1_eq : c₁ = 1 - c₂ := by linarith
    subst hc1_eq; simp only [smul_eq_mul]
    have hlc := hf_lc y₁ y₂ c₂ hc₂0 (by linarith)
    have h1 := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hf_pos_oo y₁ hy₁) _)
      (Real.rpow_pos_of_pos (hf_pos_oo y₂ hy₂) _)) hlc
    rw [Real.log_mul (Real.rpow_pos_of_pos (hf_pos_oo y₁ hy₁) _).ne' (Real.rpow_pos_of_pos (hf_pos_oo y₂ hy₂) _).ne',
      Real.log_rpow (hf_pos_oo y₁ hy₁), Real.log_rpow (hf_pos_oo y₂ hy₂)] at h1
    linarith
  have hf_cont_oo : ContinuousOn f (Ioo a₀ b₀) := by
    have hV_cont : ContinuousOn (fun y => -Real.log (f y)) (Ioo a₀ b₀) := convexOn_continuousOn_Ioo hV_cv
    refine (Real.continuous_exp.comp_continuousOn hV_cont.neg).congr fun y hy => ?_
    simp [Real.exp_log (hf_pos_oo y hy)]
  have hp_cont_oo : ContinuousOn p (Ioo a₀ b₀) := hf_cont_oo.div_const (2 * q)
  have hp_int_ab : ∀ u v : ℝ, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 → IntervalIntegrable p volume u v := fun u v hu hv => by
    have hI : IntegrableOn p (Icc (-1 : ℝ) 1) volume :=
      Integrable.of_bound (hf_m.div_const _).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hp_bd y).1]; exact (hp_bd y).2)
    exact (hI.mono_set (by
      rcases le_total u v with h | h
      · rw [uIcc_of_le h]; exact Icc_subset_Icc hu.1 hv.2
      · rw [uIcc_of_ge h]; exact Icc_subset_Icc hv.1 hu.2)).intervalIntegrable
  let F : ℝ → ℝ := fun y => ∫ t in (-1 : ℝ)..y, p t
  have hF_deriv : ∀ y ∈ Ioo a₀ b₀, HasDerivAt F (p y) y := fun y hy => by
    have hyI : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact intervalIntegral.integral_hasDerivAt_right (hp_int_ab (-1) y (by norm_num) hyI)
      (hf_m.div_const (2 * q)).stronglyMeasurable.stronglyMeasurableAtFilter
      (hp_cont_oo.continuousAt (isOpen_Ioo.mem_nhds hy))
  have hF_cont : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have hI : IntegrableOn p (Icc (-1 : ℝ) 1) volume :=
      Integrable.of_bound (hf_m.div_const _).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hp_bd y).1]; exact (hp_bd y).2)
    have hc := intervalIntegral.continuousOn_primitive_interval (a := (-1 : ℝ)) (b := 1)
      (by rw [uIcc_of_le (by norm_num)]; exact hI)
    rwa [uIcc_of_le (by norm_num)] at hc
  have hF_a0 : F a₀ = 0 := by
    dsimp only [F]; rw [intervalIntegral.integral_of_le ha₀_le, ← integral_Icc_eq_integral_Ioc,
      ← setIntegral_congr_set Ioo_ae_eq_Icc]
    exact (setIntegral_congr_fun measurableSet_Ioo fun y hy => by
      dsimp only [p]; rw [hf_zero_out y ⟨hy.1.le, by linarith [hy.2]⟩ (Or.inl hy.2), zero_div]).trans (integral_zero _ _)
  have hF_b0 : F b₀ = 1 := by
    have h1 : F 1 = 1 := by
      dsimp only [F]; rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]; exact hp_int1
    have h2 : (∫ t in b₀..1, p t) = 0 := by
      rw [intervalIntegral.integral_of_le hb₀_le, ← integral_Icc_eq_integral_Ioc,
        ← setIntegral_congr_set Ioo_ae_eq_Icc]
      exact (setIntegral_congr_fun measurableSet_Ioo fun y hy => by
        dsimp only [p]; rw [hf_zero_out y ⟨by linarith [hy.1], hy.2.le⟩ (Or.inr hy.1), zero_div]).trans (integral_zero _ _)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hp_int_ab (-1) b₀ (by norm_num) ⟨by linarith, hb₀_le⟩)
      (hp_int_ab b₀ 1 ⟨by linarith, hb₀_le⟩ (by norm_num))
    dsimp only [F] at h1 ⊢; linarith
  have hF_smono : StrictMonoOn F (Icc a₀ b₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a₀ b₀)
      (hF_cont.mono (Icc_subset_Icc ha₀_le hb₀_le)) fun y hy => ?_
    rw [interior_Icc] at hy; rw [(hF_deriv y hy).deriv]; exact div_pos (hf_pos_oo y hy) (by linarith)
  have hF_surj : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo a₀ b₀, F y = s := by
    intro s hs
    have hivt := intermediate_value_Icc (by linarith : a₀ ≤ b₀) (hF_cont.mono (Icc_subset_Icc ha₀_le hb₀_le))
    rw [hF_a0, hF_b0] at hivt
    obtain ⟨y, hy, hFy⟩ := hivt ⟨hs.1.le, hs.2.le⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 (fun he => by rw [← he, hF_a0] at hFy; linarith [hs.1]),
      lt_of_le_of_ne hy.2 (fun he => by rw [he, hF_b0] at hFy; linarith [hs.2])⟩, hFy⟩
  let Q : ℝ → ℝ := fun s => if hs : s ∈ Ioo (0 : ℝ) 1 then (hF_surj s hs).choose else 0
  let Q' : ℝ → ℝ := fun s => 2 * q / f (Q s)
  have hQ_spec : ∀ s ∈ Ioo (0 : ℝ) 1, Q s ∈ Ioo a₀ b₀ ∧ F (Q s) = s := fun s hs => by
    dsimp only [Q]; rw [dite_eq_left hs]; exact (hF_surj s hs).choose_spec
  have hQ_smono : StrictMonoOn Q (Ioo (0 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    by_contra hgeQ; push Not at hgeQ
    have h1 := hF_smono.monotoneOn (Ioo_subset_Icc_self (hQ_spec s₂ hs₂).1)
      (Ioo_subset_Icc_self (hQ_spec s₁ hs₁).1) hgeQ
    rw [(hQ_spec s₁ hs₁).2, (hQ_spec s₂ hs₂).2] at h1; linarith
  have hQ_cont : ContinuousOn Q (Ioo (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    set y := Q s
    have hy : y ∈ Ioo a₀ b₀ := (hQ_spec s hs).1
    set y₁ := max (a₀ + (y - a₀) / 2) (y - ε / 2)
    set y₂ := min (b₀ - (b₀ - y) / 2) (y + ε / 2)
    have hy₁_mem : y₁ ∈ Ioo a₀ b₀ := ⟨lt_max_of_lt_left (by linarith [hy.1]), max_lt (by linarith [hy.1, hy.2]) (by linarith [hy.2])⟩
    have hy₂_mem : y₂ ∈ Ioo a₀ b₀ := ⟨lt_min (by linarith [hy.1, hy.2]) (by linarith [hy.1]), min_lt_of_left_lt (by linarith [hy.2])⟩
    have hlt1 : y₁ < y := max_lt (by linarith [hy.1]) (by linarith)
    have hlt2 : y < y₂ := lt_min (by linarith [hy.2]) (by linarith)
    have hs1 : F y₁ < s := by rw [← (hQ_spec s hs).2]; exact hF_smono (Ioo_subset_Icc_self hy₁_mem) (Ioo_subset_Icc_self hy) hlt1
    have hs2 : s < F y₂ := by rw [← (hQ_spec s hs).2]; exact hF_smono (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hy₂_mem) hlt2
    refine ⟨min (s - F y₁) (F y₂ - s), lt_min (by linarith) (by linarith), fun t ht hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have ht1 : F y₁ < t := by have := (abs_lt.mp hdist).1; linarith [min_le_left (s - F y₁) (F y₂ - s)]
    have ht2 : t < F y₂ := by have := (abs_lt.mp hdist).2; linarith [min_le_right (s - F y₁) (F y₂ - s)]
    have hQt1 : y₁ < Q t := by
      by_contra hle; push Not at hle
      have := hF_smono.monotoneOn (Ioo_subset_Icc_self (hQ_spec t ht).1) (Ioo_subset_Icc_self hy₁_mem) hle
      rw [(hQ_spec t ht).2] at this; linarith
    have hQt2 : Q t < y₂ := by
      by_contra hge; push Not at hge
      have := hF_smono.monotoneOn (Ioo_subset_Icc_self hy₂_mem) (Ioo_subset_Icc_self (hQ_spec t ht).1) hge
      rw [(hQ_spec t ht).2] at this; linarith
    have h1 : y - ε / 2 ≤ y₁ := le_max_right _ _
    have h2 : y₂ ≤ y + ε / 2 := min_le_right _ _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hQ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (Q' s) s := by
    intro s hs
    have hy : Q s ∈ Ioo a₀ b₀ := (hQ_spec s hs).1
    have hpy : 0 < p (Q s) := div_pos (hf_pos_oo _ hy) (by linarith)
    have hQ'eq : Q' s = (p (Q s))⁻¹ := by dsimp only [Q', p]; field_simp [(hf_pos_oo _ hy).ne']
    rw [hQ'eq, hasDerivAt_iff_tendsto_slope]
    have hFd := hasDerivAt_iff_tendsto_slope.mp (hF_deriv (Q s) hy)
    have hinv : Tendsto (fun t => (slope F (Q s) (Q t))⁻¹) (𝓝[≠] s) (𝓝 (p (Q s))⁻¹) := by
      refine (hFd.inv₀ hpy.ne').comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hQ_cont.continuousAt (isOpen_Ioo.mem_nhds hs)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs), self_mem_nhdsWithin] with t ht hne
      exact fun hEq => hne (by have h1 := (hQ_spec t ht).2; rw [hEq, (hQ_spec s hs).2] at h1; exact h1.symm)
    refine hinv.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs), self_mem_nhdsWithin] with t ht hne
    have hQt_ne : Q t ≠ Q s := fun hEq => hne (by have h1 := (hQ_spec t ht).2; rw [hEq, (hQ_spec s hs).2] at h1; exact h1.symm)
    simp only [slope_def_field, (hQ_spec t ht).2, (hQ_spec s hs).2, inv_div]
  have hQ'_cont : ContinuousOn Q' (Ioo (0 : ℝ) 1) := by
    refine continuousOn_const.div (hf_cont_oo.comp hQ_cont fun s hs => (hQ_spec s hs).1)
      fun s hs => (hf_pos_oo _ (hQ_spec s hs).1).ne'
  have htail : ∀ s ∈ Ioo (0 : ℝ) 1, min s (1 - s) * Q' s ≤ 2 := by
    intro s hs
    set y := Q s
    have hy : y ∈ Ioo a₀ b₀ := (hQ_spec s hs).1
    have hpy : 0 < p y := div_pos (hf_pos_oo y hy) (by linarith)
    have hside : (∀ t ∈ Ioo a₀ y, p t ≤ p y) ∨ (∀ t ∈ Ioo y b₀, p t ≤ p y) := by
      by_contra h; push Not at h
      obtain ⟨⟨t₁, ht₁, hgt₁⟩, ⟨t₂, ht₂, hgt₂⟩⟩ := h
      set θ := (y - t₁) / (t₂ - t₁)
      have hθ0 : 0 < θ := div_pos (by linarith [ht₁.2]) (by linarith [ht₁.2, ht₂.1])
      have hθ1 : θ < 1 := (div_lt_one (by linarith [ht₁.2, ht₂.1])).mpr (by linarith [ht₂.1])
      have hlc := hf_lc t₁ t₂ θ hθ0 hθ1
      rw [show (1 - θ) * t₁ + θ * t₂ = y by dsimp only [θ]; field_simp [(by linarith [ht₁.2, ht₂.1] : t₂ - t₁ ≠ 0)]; ring] at hlc
      have h1 : f y < f t₁ := (div_lt_div_iff_of_pos_right (by linarith)).mp hgt₁
      have h2 : f y < f t₂ := (div_lt_div_iff_of_pos_right (by linarith)).mp hgt₂
      have hm := lt_min h1 h2
      have hm0 : 0 < min (f t₁) (f t₂) := lt_trans (hf_pos_oo y hy) hm
      have hr : min (f t₁) (f t₂) ≤ f t₁ ^ (1 - θ) * f t₂ ^ θ := by
        calc min (f t₁) (f t₂) = min (f t₁) (f t₂) ^ (1 - θ) * min (f t₁) (f t₂) ^ θ := by rw [← Real.rpow_add hm0]; simp
          _ ≤ f t₁ ^ (1 - θ) * f t₂ ^ θ := mul_le_mul (Real.rpow_le_rpow hm0.le (min_le_left _ _) (by linarith))
              (Real.rpow_le_rpow hm0.le (min_le_right _ _) hθ0.le) (Real.rpow_nonneg hm0.le _) (Real.rpow_nonneg (hf_bd t₁).1 _)
      exact not_lt_of_ge (hr.trans hlc) hm
    have hQ'eq : Q' s = (p y)⁻¹ := by
      dsimp only [Q', p, y]; field_simp [(hf_pos_oo _ hy).ne']
    rw [hQ'eq, ← div_eq_mul_inv, div_le_iff₀ hpy]
    rcases hside with hL | hR
    · have hs_eq : s = ∫ t in Ioo a₀ y, p t := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hp_int_ab (-1) a₀ (by norm_num) ⟨ha₀_le, by linarith⟩)
          (hp_int_ab a₀ y ⟨ha₀_le, by linarith⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        have h1 : F a₀ + ∫ t in a₀..y, p t = s := by dsimp only [F]; rw [hadd]; exact (hQ_spec s hs).2
        rw [hF_a0, zero_add, intervalIntegral.integral_of_le hy.1.le, ← integral_Icc_eq_integral_Ioc,
          ← setIntegral_congr_set Ioo_ae_eq_Icc] at h1
        exact h1.symm
      have hle : s ≤ (y - a₀) * p y := by
        rw [hs_eq]
        have h1 : (∫ t in Ioo a₀ y, p t) ≤ ∫ _t in Ioo a₀ y, p y :=
          setIntegral_mono_on
            (Integrable.of_bound (hf_m.div_const _).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hp_bd t).1]; exact (hp_bd t).2))
            (integrableOn_const (hs := by simp)) measurableSet_Ioo hL
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, max_eq_left (by linarith [hy.1])] at h1; exact h1
      calc min s (1 - s) ≤ s := min_le_left _ _
        _ ≤ (y - a₀) * p y := hle
        _ ≤ 2 * p y := mul_le_mul_of_nonneg_right (by linarith [hy.2, hb₀_le, ha₀_le]) hpy.le
    · have hs_eq : 1 - s = ∫ t in Ioo y b₀, p t := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hp_int_ab (-1) y (by norm_num) ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          (hp_int_ab y b₀ ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith, hb₀_le⟩)
        have h1 : s + ∫ t in y..b₀, p t = 1 := by
          rw [← (hQ_spec s hs).2]; dsimp only [F]; rw [hadd]; exact hF_b0
        rw [intervalIntegral.integral_of_le hy.2.le, ← integral_Icc_eq_integral_Ioc,
          ← setIntegral_congr_set Ioo_ae_eq_Icc] at h1
        linarith
      have hle : 1 - s ≤ (b₀ - y) * p y := by
        rw [hs_eq]
        have h1 : (∫ t in Ioo y b₀, p t) ≤ ∫ _t in Ioo y b₀, p y :=
          setIntegral_mono_on
            (Integrable.of_bound (hf_m.div_const _).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hp_bd t).1]; exact (hp_bd t).2))
            (integrableOn_const (hs := by simp)) measurableSet_Ioo hR
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, max_eq_left (by linarith [hy.2])] at h1; exact h1
      calc min s (1 - s) ≤ 1 - s := min_le_right _ _
        _ ≤ (b₀ - y) * p y := hle
        _ ≤ 2 * p y := mul_le_mul_of_nonneg_right (by linarith [hy.1, hb₀_le, ha₀_le]) hpy.le
  have hQ_tv : ∀ s ∈ Ioo (0 : ℝ) 1, |Q s - (2 * s - 1)| ≤ 8 * τ := by
    intro s hs
    set y := Q s
    have hyI : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(hQ_spec s hs).1.1], by linarith [(hQ_spec s hs).1.2]⟩
    have hdiff : s - (y + 1) / 2 = ∫ t in (-1 : ℝ)..y, (p t - 1 / 2) := by
      rw [← (hQ_spec s hs).2]; dsimp only [F]
      rw [intervalIntegral.integral_sub (hp_int_ab (-1) y (by norm_num) hyI) (intervalIntegrable_const)]
      simp; ring
    have htv_tot : (∫ t in Icc (-1 : ℝ) 1, |p t - 1 / 2|) ≤ 4 * τ := by
      have hi_f : IntegrableOn (fun t => 1 - f t) (Icc (-1 : ℝ) 1) volume :=
        Integrable.of_bound (measurable_const.sub hf_m).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hf_bd t).2])]; linarith [(hf_bd t).1])
      have hi_p : IntegrableOn (fun t => |p t - 1 / 2|) (Icc (-1 : ℝ) 1) volume :=
        Integrable.of_bound (continuous_abs.measurable.comp ((hf_m.div_const _).sub measurable_const)).aestronglyMeasurable 1
          (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [(hp_bd t).1, (hp_bd t).2])
      have h1 : (∫ t in Icc (-1 : ℝ) 1, |p t - 1 / 2|) ≤
          ∫ t in Icc (-1 : ℝ) 1, ((1 - f t) + τ) := by
        refine setIntegral_mono_on hi_p (hi_f.add (integrableOn_const (hs := by simp))) measurableSet_Icc fun t _ => ?_
        have heq : p t - 1 / 2 = (f t - q) / (2 * q) := by dsimp only [p]; field_simp [hq_pos.ne']
        rw [heq, abs_div, abs_of_pos (show 0 < 2 * q by linarith), div_le_iff₀ (show 0 < 2 * q by linarith)]
        have htri : |f t - q| ≤ (1 - f t) + (1 - q) := by rw [abs_le]; constructor <;> linarith [(hf_bd t).2, hq_le]
        have h1q : 1 - q ≤ τ := by linarith
        have h1f : 0 ≤ 1 - f t := by linarith [(hf_bd t).2]
        have h2q : 1 ≤ 2 * q := by linarith
        nlinarith
      have hsub_i : IntegrableOn f (Icc (-1 : ℝ) 1) volume :=
        Integrable.of_bound hf_m.aestronglyMeasurable 1 (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_bd t).1]; exact (hf_bd t).2)
      rw [integral_add hi_f (integrableOn_const (hs := by simp)),
        integral_sub (integrableOn_const (hs := by simp)) hsub_i,
        hf_int, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Real.volume_real_Icc] at h1
      have hvol : (1 : ℝ) - (-1) = 2 := by norm_num
      rw [hvol, max_eq_left (by norm_num : (0 : ℝ) ≤ 2)] at h1; linarith
    have habs : |s - (y + 1) / 2| ≤ 4 * τ := by
      rw [hdiff]
      calc |∫ t in (-1 : ℝ)..y, (p t - 1 / 2)|
          ≤ ∫ t in (-1 : ℝ)..y, |p t - 1 / 2| := intervalIntegral.abs_integral_le_integral_abs hyI.1
        _ = ∫ t in Icc (-1 : ℝ) y, |p t - 1 / 2| := by
            rw [intervalIntegral.integral_of_le hyI.1, ← integral_Icc_eq_integral_Ioc]
        _ ≤ ∫ t in Icc (-1 : ℝ) 1, |p t - 1 / 2| :=
            setIntegral_mono_set
              (Integrable.of_bound (continuous_abs.measurable.comp ((hf_m.div_const _).sub measurable_const)).aestronglyMeasurable 1
                (Eventually.of_forall fun t => by
                  rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [(hp_bd t).1, (hp_bd t).2]))
              (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hyI.2⟩)
        _ ≤ 4 * τ := htv_tot
    have heq : y - (2 * s - 1) = -2 * (s - (y + 1) / 2) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hI_yp_all : IntegrableOn (fun y => y * p y) (Icc (-1 : ℝ) 1) volume :=
    Integrable.of_bound (measurable_id.mul (hf_m.div_const _)).aestronglyMeasurable 1
      (ae_restrict_mem measurableSet_Icc |>.mono fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_bd y).1]
        have : |y| ≤ 1 := abs_le.mpr hy; nlinarith [abs_nonneg y, (hp_bd y).1, (hp_bd y).2])
  have hi_yp : ∀ u v : ℝ, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 → IntervalIntegrable (fun y => y * p y) volume u v := fun u v hu hv =>
    (hI_yp_all.mono_set (by
      rcases le_total u v with h | h
      · rw [uIcc_of_le h]; exact Icc_subset_Icc hu.1 hv.2
      · rw [uIcc_of_ge h]; exact Icc_subset_Icc hv.1 hu.2)).intervalIntegrable
  have hcov_id : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      (∫ s in a..b, Q s) = ∫ y in Q a..Q b, y * p y := by
    intro a b ha hab hb
    let H : ℝ → ℝ := fun s => ∫ y in Q a..Q s, y * p y
    have hH_deriv : ∀ s ∈ Icc a b, HasDerivAt H (Q s) s := by
      intro s hs
      have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
      have hy : Q s ∈ Ioo a₀ b₀ := (hQ_spec s hsI).1
      have hya : Q a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(hQ_spec a ⟨ha, by linarith⟩).1.1], by linarith [(hQ_spec a ⟨ha, by linarith⟩).1.2]⟩
      have hys : Q s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hcont_yp : ContinuousAt (fun y => y * p y) (Q s) :=
        continuousAt_id.mul (hp_cont_oo.continuousAt (isOpen_Ioo.mem_nhds hy))
      have hhd := (intervalIntegral.integral_hasDerivAt_right (hi_yp (Q a) (Q s) hya hys)
        (measurable_id.mul (hf_m.div_const (2 * q))).stronglyMeasurable.stronglyMeasurableAtFilter hcont_yp).comp s
        (hQ_deriv s hsI)
      have hsimp : (Q s * p (Q s)) * Q' s = Q s := by
        dsimp only [Q', p]; field_simp [(hf_pos_oo _ hy).ne', hq_pos.ne']
      rw [hsimp] at hhd; exact hhd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (f' := Q) (a := a) (b := b)
      (fun s hs => hH_deriv s (by rwa [uIcc_of_le hab] at hs))
      (IntegrableOn.intervalIntegrable (by
        rw [uIcc_of_le hab]; exact (hQ_cont.mono (Icc_subset_Ioo ha hb)).integrableOn_compact isCompact_Icc))
    simpa [H] using hftc
  have hmean_approx : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      |(∫ s in ε..(1 - ε), Q s) - (∫ y in (-1 : ℝ)..1, y * p y)| ≤ 2 * ε := by
    intro ε hε hε4
    rw [hcov_id ε (1 - ε) hε (by linarith) (by linarith)]
    have hqa : Q ε ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(hQ_spec ε ⟨hε, by linarith⟩).1.1], by linarith [(hQ_spec ε ⟨hε, by linarith⟩).1.2]⟩
    have hqb : Q (1 - ε) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(hQ_spec (1 - ε) ⟨by linarith, by linarith⟩).1.1],
      by linarith [(hQ_spec (1 - ε) ⟨by linarith, by linarith⟩).1.2]⟩
    have hsplit : (∫ y in (-1 : ℝ)..1, y * p y) =
        (∫ y in (-1 : ℝ)..Q ε, y * p y) + (∫ y in Q ε..Q (1 - ε), y * p y) + (∫ y in Q (1 - ε)..1, y * p y) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hi_yp (-1) (Q ε) (by norm_num) hqa)
        (hi_yp (Q ε) (Q (1 - ε)) hqa hqb),
        intervalIntegral.integral_add_adjacent_intervals (hi_yp (-1) (Q (1 - ε)) (by norm_num) hqb)
        (hi_yp (Q (1 - ε)) 1 hqb (by norm_num))]
    have htail1 : |∫ y in (-1 : ℝ)..Q ε, y * p y| ≤ ε := by
      calc |∫ y in (-1 : ℝ)..Q ε, y * p y| ≤ ∫ y in (-1 : ℝ)..Q ε, |y * p y| :=
            intervalIntegral.abs_integral_le_integral_abs hqa.1
        _ ≤ ∫ y in (-1 : ℝ)..Q ε, p y := intervalIntegral.integral_mono_on hqa.1
            (hi_yp (-1) (Q ε) (by norm_num) hqa).abs (hp_int_ab (-1) (Q ε) (by norm_num) hqa) fun y hy => by
              rw [abs_mul, abs_of_nonneg (hp_bd y).1]
              have : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2.trans hqa.2⟩; nlinarith [(hp_bd y).1]
        _ = ε := (hQ_spec ε ⟨hε, by linarith⟩).2
    have htail2 : |∫ y in Q (1 - ε)..1, y * p y| ≤ ε := by
      have hrem : (∫ y in Q (1 - ε)..1, p y) = ε := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (hp_int_ab (-1) (Q (1 - ε)) (by norm_num) hqb)
          (hp_int_ab (Q (1 - ε)) 1 hqb (by norm_num))
        have h1 : (∫ y in (-1 : ℝ)..1, p y) = 1 := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]; exact hp_int1
        have h2 : F (Q (1 - ε)) = 1 - ε := (hQ_spec (1 - ε) ⟨by linarith, by linarith⟩).2
        dsimp only [F] at h2; linarith
      calc |∫ y in Q (1 - ε)..1, y * p y| ≤ ∫ y in Q (1 - ε)..1, |y * p y| :=
            intervalIntegral.abs_integral_le_integral_abs hqb.2
        _ ≤ ∫ y in Q (1 - ε)..1, p y := intervalIntegral.integral_mono_on hqb.2
            (hi_yp (Q (1 - ε)) 1 hqb (by norm_num)).abs (hp_int_ab (Q (1 - ε)) 1 hqb (by norm_num)) fun y hy => by
              rw [abs_mul, abs_of_nonneg (hp_bd y).1]
              have : |y| ≤ 1 := abs_le.mpr ⟨hqb.1.trans hy.1, hy.2⟩; nlinarith [(hp_bd y).1]
        _ = ε := hrem
    have hsub_eq : (∫ y in Q ε..Q (1 - ε), y * p y) - (∫ y in (-1 : ℝ)..1, y * p y) =
        -((∫ y in (-1 : ℝ)..Q ε, y * p y) + (∫ y in Q (1 - ε)..1, y * p y)) := by linarith [hsplit]
    rw [hsub_eq, abs_neg]; exact (abs_add_le _ _).trans (by linarith)
  refine ⟨Q, Q', fun s hs => ⟨⟨by linarith [(hQ_spec s hs).1.1], by linarith [(hQ_spec s hs).1.2]⟩,
    hf_pos_oo _ (hQ_spec s hs).1, rfl, div_pos (by linarith) (hf_pos_oo _ (hQ_spec s hs).1),
    hQ_deriv s hs, htail s hs, hQ_tv s hs⟩, hQ_smono, hQ'_cont, hcov_id, hmean_approx⟩

/-! ### Explicit `C^2` Bump Mollifier and 2D Interior Curvature Bound -/

def mollPsi (t : ℝ) : ℝ := if |t| ≤ 1 then (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 else 0
def mollPsi' (t : ℝ) : ℝ := if |t| ≤ 1 then -(105 / 16 : ℝ) * t * (1 - t ^ 2) ^ 2 else 0
def mollPsi'' (t : ℝ) : ℝ := if |t| ≤ 1 then (105 / 16 : ℝ) * (1 - t ^ 2) * (5 * t ^ 2 - 1) else 0

lemma mollPsi_props :
    (∀ t, 0 ≤ mollPsi t) ∧ (∀ t, 1 ≤ |t| → mollPsi t = 0) ∧
    (∫ t in (-1 : ℝ)..1, mollPsi t) = 1 ∧
    (∀ t, HasDerivAt mollPsi (mollPsi' t) t) ∧ (∀ t, HasDerivAt mollPsi' (mollPsi'' t) t) ∧
    Continuous mollPsi ∧ Continuous mollPsi' ∧ Continuous mollPsi'' ∧
    (∀ s t, |mollPsi' s - mollPsi' t| ≤ 40 * |s - t|) ∧
    (∀ s t, |mollPsi'' s - mollPsi'' t| ≤ 200 * |s - t|) := by
  have hnn : ∀ t, 0 ≤ mollPsi t := fun t => by
    unfold mollPsi; split_ifs with h
    · have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)
    · rfl
  have hzero : ∀ t, 1 ≤ |t| → mollPsi t = 0 := fun t ht => by
    unfold mollPsi; split_ifs with h
    · have ht2 : t ^ 2 = 1 := by rw [← sq_abs, le_antisymm h ht]; norm_num
      rw [ht2]; norm_num
    · rfl
  have hint1 : (∫ t in (-1 : ℝ)..1, mollPsi t) = 1 := by
    have hcongr : (∫ t in (-1 : ℝ)..1, mollPsi t) =
        ∫ t in (-1 : ℝ)..1, ((35 / 32 : ℝ) - (105 / 32) * t ^ 2 + (105 / 32) * t ^ 4 - (35 / 32) * t ^ 6) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num)] at ht; unfold mollPsi; rw [if_pos (abs_le.mpr ht)]; ring
    rw [hcongr, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ => (35 / 32 : ℝ) - (105 / 32) * t ^ 2 + (105 / 32) * t ^ 4).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => (35 / 32 : ℝ) * t ^ 6).intervalIntegrable _ _),
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ => (35 / 32 : ℝ) - (105 / 32) * t ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => (105 / 32 : ℝ) * t ^ 4).intervalIntegrable _ _),
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ => (105 / 32 : ℝ) * t ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
  have hpoly1 : ∀ t, HasDerivAt (fun x : ℝ => (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3) (-(105 / 16 : ℝ) * t * (1 - t ^ 2) ^ 2) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
    convert (h1.pow 3).const_mul (35 / 32 : ℝ) using 1; ring
  have hpoly2 : ∀ t, HasDerivAt (fun x : ℝ => -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2)
      ((105 / 16 : ℝ) * (1 - t ^ 2) * (5 * t ^ 2 - 1)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => -(105 / 16 : ℝ) * x) (-(105 / 16 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(105 / 16 : ℝ))
    convert h2.mul (h1.pow 2) using 1; simp only [Pi.pow_apply]; ring
  have hpoly3 : ∀ t, HasDerivAt (fun x : ℝ => (105 / 16 : ℝ) * (1 - x ^ 2) * (5 * x ^ 2 - 1))
      ((105 / 16 : ℝ) * (12 * t - 20 * t ^ 3)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => 5 * x ^ 2 - 1) (10 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul 5).sub (hasDerivAt_const t (1 : ℝ)) using 1; ring
    convert (h1.const_mul (105 / 16 : ℝ)).mul h2 using 1; ring
  have hhd1 : ∀ t, HasDerivAt mollPsi (mollPsi' t) t := fun t => by
    rcases lt_trichotomy |t| 1 with hlt | heq | hgt
    · have hev : mollPsi =ᶠ[𝓝 t] fun x => (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt)
          fun x hx => by unfold mollPsi; exact if_pos hx.le
      rw [show mollPsi' t = -(105 / 16 : ℝ) * t * (1 - t ^ 2) ^ 2 by unfold mollPsi'; exact if_pos hlt.le]
      exact (hpoly1 t).congr_of_eventuallyEq hev
    · have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      have h0 : mollPsi' t = 0 := by unfold mollPsi'; rw [if_pos heq.le, ht2]; norm_num
      rw [h0, hasDerivAt_iff_tendsto_slope]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      refine Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds t
        (lt_min (by norm_num : (0 : ℝ) < 1) (lt_min (div_pos hε (by norm_num : (0 : ℝ) < 100)) (by norm_num : (0 : ℝ) < 1))))) fun x hx => ?_
      simp only [Metric.mem_ball, Real.dist_eq] at hx
      rw [Real.dist_eq, sub_zero, slope_def_field, hzero t heq.ge, sub_zero]
      by_cases hx1 : |x| ≤ 1
      · unfold mollPsi; rw [if_pos hx1]
        have hdiff : |1 - x ^ 2| ≤ 2 * |x - t| := by
          have : 1 - x ^ 2 = (t - x) * (t + x) := by nlinarith [ht2]
          rw [this, abs_mul, abs_sub_comm]
          have htx : |t + x| ≤ 2 := (abs_add_le t x).trans (by linarith)
          exact mul_le_mul_of_nonneg_left htx (abs_nonneg _) |>.trans (by ring_nf; rfl)
        have hbd : |(35 / 32 : ℝ) * (1 - x ^ 2) ^ 3| ≤ 10 * |x - t| ^ 3 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 32), abs_pow]
          have h3 := pow_le_pow_left₀ (abs_nonneg _) hdiff 3
          have : (2 * |x - t|) ^ 3 = 8 * |x - t| ^ 3 := by ring
          nlinarith [pow_nonneg (abs_nonneg (x - t)) 3]
        have h1 : |x - t| ≤ 1 := (hx.trans_le (min_le_left _ _)).le
        have h2 : |x - t| < ε / 100 := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        by_cases hne : x - t = 0
        · simp [hne, hε]
        · rw [abs_div]
          calc |(35 / 32 : ℝ) * (1 - x ^ 2) ^ 3| / |x - t| ≤ (10 * |x - t| ^ 3) / |x - t| :=
                div_le_div_of_nonneg_right hbd (abs_nonneg _)
            _ = 10 * |x - t| ^ 2 := by field_simp [abs_ne_zero.mpr hne]
            _ ≤ 10 * |x - t| := by nlinarith [abs_nonneg (x - t)]
            _ < ε := by linarith
      · unfold mollPsi; rw [if_neg hx1, zero_div, abs_zero]; exact hε
    · have hev : mollPsi =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
          fun x hx => by unfold mollPsi; exact if_neg (not_le.mpr hx)
      rw [show mollPsi' t = 0 by unfold mollPsi'; exact if_neg (not_le.mpr hgt)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hhd2 : ∀ t, HasDerivAt mollPsi' (mollPsi'' t) t := fun t => by
    rcases lt_trichotomy |t| 1 with hlt | heq | hgt
    · have hev : mollPsi' =ᶠ[𝓝 t] fun x => -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt)
          fun x hx => by unfold mollPsi'; exact if_pos hx.le
      rw [show mollPsi'' t = (105 / 16 : ℝ) * (1 - t ^ 2) * (5 * t ^ 2 - 1) by unfold mollPsi''; exact if_pos hlt.le]
      exact (hpoly2 t).congr_of_eventuallyEq hev
    · have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      have h0 : mollPsi'' t = 0 := by unfold mollPsi''; rw [if_pos heq.le, ht2]; norm_num
      have h0' : mollPsi' t = 0 := by unfold mollPsi'; rw [if_pos heq.le, ht2]; norm_num
      rw [h0, hasDerivAt_iff_tendsto_slope]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      refine Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds t
        (lt_min (by norm_num : (0 : ℝ) < 1) (lt_min (div_pos hε (by norm_num : (0 : ℝ) < 100)) (by norm_num : (0 : ℝ) < 1))))) fun x hx => ?_
      simp only [Metric.mem_ball, Real.dist_eq] at hx
      rw [Real.dist_eq, sub_zero, slope_def_field, h0', sub_zero]
      by_cases hx1 : |x| ≤ 1
      · unfold mollPsi'; rw [if_pos hx1]
        have hdiff : |1 - x ^ 2| ≤ 2 * |x - t| := by
          have : 1 - x ^ 2 = (t - x) * (t + x) := by nlinarith [ht2]
          rw [this, abs_mul, abs_sub_comm]
          have htx : |t + x| ≤ 2 := (abs_add_le t x).trans (by linarith)
          exact mul_le_mul_of_nonneg_left htx (abs_nonneg _) |>.trans (by ring_nf; rfl)
        have hbd : |-(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2| ≤ 30 * |x - t| ^ 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16), abs_pow]
          have h2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          have : (2 * |x - t|) ^ 2 = 4 * |x - t| ^ 2 := by ring
          nlinarith [sq_nonneg |x - t|, abs_nonneg x]
        have h2 : |x - t| < ε / 100 := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        by_cases hne : x - t = 0
        · simp [hne, hε]
        · rw [abs_div]
          calc |-(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2| / |x - t| ≤ (30 * |x - t| ^ 2) / |x - t| :=
                div_le_div_of_nonneg_right hbd (abs_nonneg _)
            _ = 30 * |x - t| := by field_simp [abs_ne_zero.mpr hne]
            _ < ε := by linarith
      · unfold mollPsi'; rw [if_neg hx1, zero_div, abs_zero]; exact hε
    · have hev : mollPsi' =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
          fun x hx => by unfold mollPsi'; exact if_neg (not_le.mpr hx)
      rw [show mollPsi'' t = 0 by unfold mollPsi''; exact if_neg (not_le.mpr hgt)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hc1 : Continuous mollPsi := continuous_iff_continuousAt.mpr fun t => (hhd1 t).continuousAt
  have hc2 : Continuous mollPsi' := continuous_iff_continuousAt.mpr fun t => (hhd2 t).continuousAt
  have hc3 : Continuous mollPsi'' := by
    have hfun : mollPsi'' = fun t => (105 / 16 : ℝ) * (1 - (min 1 |t|) ^ 2) * (5 * (min 1 |t|) ^ 2 - 1) := by
      ext t; unfold mollPsi''; split_ifs with h
      · rw [min_eq_right h, sq_abs]
      · rw [min_eq_left (not_le.mp h).le]; norm_num
    rw [hfun]; fun_prop
  have hlip1 : ∀ s t, |mollPsi' s - mollPsi' t| ≤ 40 * |s - t| := by
    intro s t
    have hm2_bd : ∀ x, |mollPsi'' x| ≤ 40 := fun x => by
      unfold mollPsi''; split_ifs with h
      · have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16), abs_of_nonneg (by linarith)]
        have h5 : |5 * x ^ 2 - 1| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
        nlinarith [sq_nonneg x]
      · norm_num
    wlog hst : s ≤ t generalizing s t
    · have := this t s (le_of_not_ge hst); rwa [abs_sub_comm, abs_sub_comm t s] at this
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := mollPsi') (f' := mollPsi'')
      (fun x _ => hhd2 x) (hc3.intervalIntegrable s t)
    rw [abs_sub_comm, ← hftc, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    calc |∫ x in s..t, mollPsi'' x| ≤ ∫ x in s..t, |mollPsi'' x| := intervalIntegral.abs_integral_le_integral_abs hst
      _ ≤ ∫ _x in s..t, (40 : ℝ) := intervalIntegral.integral_mono_on hst (hc3.abs.intervalIntegrable s t)
          intervalIntegrable_const fun x _ => hm2_bd x
      _ = 40 * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hlip2 : ∀ s t, |mollPsi'' s - mollPsi'' t| ≤ 200 * |s - t| := by
    intro s t
    let clamp : ℝ → ℝ := fun x => max (-1) (min 1 x)
    have hcl_lip : ∀ a b, |clamp a - clamp b| ≤ |a - b| := by
      have h1side : ∀ a b, a ≤ b → clamp b - clamp a ≤ b - a := fun a b hab => by
        dsimp only [clamp]
        have hmin : min (1 : ℝ) b - min 1 a ≤ b - a := by
          rcases le_total 1 b with hb | hb <;> rcases le_total 1 a with ha | ha <;>
            simp only [min_eq_left, min_eq_right, hb, ha] <;> linarith
        rcases le_total (-1 : ℝ) (min 1 b) with hb | hb <;> rcases le_total (-1 : ℝ) (min 1 a) with ha | ha <;>
          simp only [max_eq_left, max_eq_right, hb, ha] <;> linarith
      intro a b; rcases le_total a b with hab | hba
      · have hle : clamp a ≤ clamp b := max_le_max_left _ (min_le_min_left _ hab)
        rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h1side a b hab
      · have hle : clamp b ≤ clamp a := max_le_max_left _ (min_le_min_left _ hba)
        rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h1side b a hba
    have heq : ∀ x, mollPsi'' x = (105 / 16 : ℝ) * (1 - (clamp x) ^ 2) * (5 * (clamp x) ^ 2 - 1) := fun x => by
      unfold mollPsi''; dsimp only [clamp]; split_ifs with h
      · rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
      · rcases lt_or_gt_of_ne (show x ≠ 0 by intro hx0; subst hx0; exact h (by norm_num)) with hn | hp
        · have hx : x ≤ -1 := by linarith [abs_of_neg hn, not_le.mp h]
          rw [min_eq_right (by linarith), max_eq_left hx]; norm_num
        · have hx : 1 ≤ x := by linarith [abs_of_pos hp, not_le.mp h]
          rw [min_eq_left hx, max_eq_right (by norm_num)]; norm_num
    rw [heq s, heq t]
    set u := clamp s; set v := clamp t
    have hu : |u| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hv : |v| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hfac : (105 / 16 : ℝ) * (1 - u ^ 2) * (5 * u ^ 2 - 1) - (105 / 16 : ℝ) * (1 - v ^ 2) * (5 * v ^ 2 - 1) =
        (105 / 16 : ℝ) * (u - v) * (u + v) * (6 - 5 * (u ^ 2 + v ^ 2)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16)]
    have huv : |u + v| ≤ 2 := (abs_add_le u v).trans (by linarith)
    have h6 : |6 - 5 * (u ^ 2 + v ^ 2)| ≤ 6 := by
      have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      have hv2 : v ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
    have h1 : |u - v| * |u + v| * |6 - 5 * (u ^ 2 + v ^ 2)| ≤ 12 * |u - v| := by
      have h2 := mul_le_mul huv h6 (abs_nonneg _) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (u - v))
      linarith
    have hcl := hcl_lip s t
    nlinarith [abs_nonneg (u - v)]
  exact ⟨hnn, hzero, hint1, hhd1, hhd2, hc1, hc2, hc3, hlip1, hlip2⟩

lemma hasDerivAt_conv_of_lipschitz_deriv {a b M L : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {F φ φ' : ℝ → ℝ} (hFm : Measurable F) (hFbd : ∀ u ∈ Icc a b, |F u| ≤ M)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ'c : Continuous φ') (hφ'lip : ∀ s t, |φ' s - φ' t| ≤ L * |s - t|) (x : ℝ) :
    HasDerivAt (fun r => ∫ u in a..b, F u * φ (r - u)) (∫ u in a..b, F u * φ' (x - u)) x := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have htaylor : ∀ t h : ℝ, |φ (t + h) - φ t - h * φ' t| ≤ L * h ^ 2 := by
    intro t h
    have h1 : φ (t + h) - φ t = ∫ s in (0 : ℝ)..h, φ' (t + s) := by
      have hd : ∀ s, HasDerivAt (fun r => φ (t + r)) (φ' (t + s)) s := fun s => by
        have h0 : HasDerivAt (fun r : ℝ => t + r) 1 s := by
          have := (hasDerivAt_const s t).add (hasDerivAt_id s); rwa [zero_add] at this
        have hc := (hφ (t + s)).comp s h0; rwa [mul_one] at hc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => φ (t + r))
        (f' := fun s => φ' (t + s)) (a := (0 : ℝ)) (b := h) (fun s _ => hd s)
        ((hφ'c.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h)
      simpa using hftc.symm
    have h2 : φ (t + h) - φ t - h * φ' t = ∫ s in (0 : ℝ)..h, (φ' (t + s) - φ' t) := by
      have hI1 : IntervalIntegrable (fun s => φ' (t + s)) volume 0 h :=
        (hφ'c.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
      rw [h1, intervalIntegral.integral_sub hI1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [h2]
    rcases le_total 0 h with hh | hh
    · calc |∫ s in (0 : ℝ)..h, (φ' (t + s) - φ' t)| ≤ ∫ s in (0 : ℝ)..h, |φ' (t + s) - φ' t| :=
            intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ _s in (0 : ℝ)..h, (L * h) := intervalIntegral.integral_mono_on hh
            (((hφ'c.comp (continuous_const.add continuous_id)).sub continuous_const).abs.intervalIntegrable 0 h)
            intervalIntegrable_const fun s hs => by
              have := hφ'lip (t + s) t; rw [add_sub_cancel_left, abs_of_nonneg hs.1] at this
              exact this.trans (mul_le_mul_of_nonneg_left hs.2 hL)
        _ = L * h ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ s in h..(0 : ℝ), (φ' (t + s) - φ' t)| ≤ ∫ s in h..(0 : ℝ), |φ' (t + s) - φ' t| :=
            intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ _s in h..(0 : ℝ), (L * (-h)) := intervalIntegral.integral_mono_on hh
            (((hφ'c.comp (continuous_const.add continuous_id)).sub continuous_const).abs.intervalIntegrable h 0)
            intervalIntegrable_const fun s hs => by
              have := hφ'lip (t + s) t; rw [add_sub_cancel_left, abs_of_nonpos hs.2] at this
              exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hL)
        _ = L * h ^ 2 := by rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul]; ring
  have hint_prod : ∀ (ψ : ℝ → ℝ), Continuous ψ → ∀ r : ℝ, IntervalIntegrable (fun u => F u * ψ (r - u)) volume a b := by
    intro ψ hψ r
    obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ.comp (continuous_const.sub continuous_id)).continuousOn
    have hI : IntegrableOn (fun u => F u * ψ (r - u)) (Icc a b) volume :=
      Integrable.of_bound (hFm.mul (hψ.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (M * max Cψ 0) (ae_restrict_mem measurableSet_Icc |>.mono fun u hu => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hFbd u hu) ((by simpa [Real.norm_eq_abs] using hCψ u hu : |ψ (r - u)| ≤ Cψ).trans (le_max_left _ _))
            (abs_nonneg _) hM)
    exact (by rwa [uIcc_of_le hab] : IntegrableOn _ (uIcc a b) volume).intervalIntegrable
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  set K := (b - a) * M * L + 1
  have hK : 0 < K := by
    dsimp only [K]; have hnn : 0 ≤ (b - a) * M * L := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hM) hL; linarith
  refine Filter.eventually_of_mem
    (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (div_pos hε hK))) self_mem_nhdsWithin)
    fun r ⟨hr, hne_mem⟩ => ?_
  simp only [Metric.mem_ball, Real.dist_eq] at hr ⊢
  have hrx : r ≠ x := hne_mem
  have hne : r - x ≠ 0 := sub_ne_zero.mpr hrx
  have hdiff : slope (fun s => ∫ u in a..b, F u * φ (s - u)) x r - ∫ u in a..b, F u * φ' (x - u) =
      (r - x)⁻¹ * ∫ u in a..b, F u * (φ (r - u) - φ (x - u) - (r - x) * φ' (x - u)) := by
    rw [slope_def_field, div_eq_inv_mul]
    have hsub1 : (∫ u in a..b, F u * φ (r - u)) - (∫ u in a..b, F u * φ (x - u)) -
        (r - x) * (∫ u in a..b, F u * φ' (x - u)) =
        ∫ u in a..b, F u * (φ (r - u) - φ (x - u) - (r - x) * φ' (x - u)) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_prod φ hφc r) (hint_prod φ hφc x),
        ← intervalIntegral.integral_sub ((hint_prod φ hφc r).sub (hint_prod φ hφc x))
          ((hint_prod φ' hφ'c x).const_mul (r - x))]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [← hsub1]; field_simp [hne]
  rw [hdiff, abs_mul, abs_inv]
  have hI_err : IntervalIntegrable (fun u => F u * (φ (r - u) - φ (x - u) - (r - x) * φ' (x - u))) volume a b := by
    have hrew : (fun u => F u * (φ (r - u) - φ (x - u) - (r - x) * φ' (x - u))) =
        fun u => (F u * φ (r - u) - F u * φ (x - u)) - (r - x) * (F u * φ' (x - u)) := by ext u; ring
    rw [hrew]; exact ((hint_prod φ hφc r).sub (hint_prod φ hφc x)).sub ((hint_prod φ' hφ'c x).const_mul _)
  have hle : |∫ u in a..b, F u * (φ (r - u) - φ (x - u) - (r - x) * φ' (x - u))| ≤
      (b - a) * M * L * (r - x) ^ 2 := by
    calc |∫ u in a..b, F u * (φ (r - u) - φ (x - u) - (r - x) * φ' (x - u))|
        ≤ ∫ u in a..b, |F u * (φ (r - u) - φ (x - u) - (r - x) * φ' (x - u))| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _u in a..b, (M * (L * (r - x) ^ 2)) := intervalIntegral.integral_mono_on hab hI_err.abs
          intervalIntegrable_const fun u hu => by
            rw [abs_mul]
            have ht := htaylor (x - u) (r - x)
            rw [show x - u + (r - x) = r - u by ring] at ht
            exact mul_le_mul (hFbd u hu) ht (abs_nonneg _) hM
      _ = (b - a) * M * L * (r - x) ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc |r - x|⁻¹ * |∫ u in a..b, F u * (φ (r - u) - φ (x - u) - (r - x) * φ' (x - u))|
      ≤ |r - x|⁻¹ * ((b - a) * M * L * (r - x) ^ 2) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg _))
    _ = (b - a) * M * L * |r - x| := by rw [← sq_abs (r - x)]; field_simp [abs_ne_zero.mpr hne]
    _ ≤ K * |r - x| := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hr hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

lemma convexOn_2d_lipschitz {V : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hVcv : ConvexOn ℝ (Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) V)
    (hVbd : ∀ p ∈ Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16), 0 ≤ V p ∧ V p ≤ M)
    {p q : ℝ × ℝ} (hp : p ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32))
    (hq : q ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32)) :
    |V q - V p| ≤ 32 * M * (|q.1 - p.1| + |q.2 - p.2|) := by
  have h1side : ∀ a b : ℝ × ℝ,
      a ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32) →
      b ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32) →
      V b - V a ≤ 32 * M * (|b.1 - a.1| + |b.2 - a.2|) := by
    intro a b ha hb
    set ρ := max |b.1 - a.1| |b.2 - a.2|
    by_cases hρ0 : ρ = 0
    · have h1 : b.1 = a.1 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hρ0 ▸ le_max_left _ _) (abs_nonneg _)))
      have h2 : b.2 = a.2 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hρ0 ▸ le_max_right _ _) (abs_nonneg _)))
      have hab : b = a := Prod.ext h1 h2; subst hab; simp
    · have hρ : 0 < ρ := lt_of_le_of_ne (le_max_of_le_left (abs_nonneg _)) (Ne.symm hρ0)
      let r : ℝ × ℝ := (b.1 + (1 / 32 : ℝ) * (b.1 - a.1) / ρ, b.2 + (1 / 32 : ℝ) * (b.2 - a.2) / ρ)
      have hr : r ∈ Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16) := by
        have h1 : |(1 / 32 : ℝ) * (b.1 - a.1) / ρ| ≤ 1 / 32 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32), abs_of_pos hρ, div_le_iff₀ hρ]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
        have h2 : |(1 / 32 : ℝ) * (b.2 - a.2) / ρ| ≤ 1 / 32 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32), abs_of_pos hρ, div_le_iff₀ hρ]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        exact ⟨⟨by linarith [(abs_le.mp h1).1, hb.1.1], by linarith [(abs_le.mp h1).2, hb.1.2]⟩,
          ⟨by linarith [(abs_le.mp h2).1, hb.2.1], by linarith [(abs_le.mp h2).2, hb.2.2]⟩⟩
      have haS : a ∈ Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16) :=
        ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, ⟨by linarith [ha.2.1], by linarith [ha.2.2]⟩⟩
      set θ := ρ / (ρ + 1 / 32)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      have hb_eq : (1 - θ) • a + θ • r = b := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, r, θ]
          field_simp [(by linarith : ρ + 1 / 32 ≠ 0), hρ.ne']; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, r, θ]
          field_simp [(by linarith : ρ + 1 / 32 ≠ 0), hρ.ne']; ring
      have hcv := hVcv.2 haS hr hθ1 hθ0 (by ring)
      rw [hb_eq] at hcv; simp only [smul_eq_mul] at hcv
      have hθ_le : θ ≤ 32 * ρ := by dsimp only [θ]; rw [div_le_iff₀ (by linarith)]; nlinarith
      have hρ_le : ρ ≤ |b.1 - a.1| + |b.2 - a.2| := max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      have hVr : V r - V a ≤ M := by linarith [(hVbd r hr).2, (hVbd a haS).1]
      calc V b - V a ≤ θ * (V r - V a) := by linarith
        _ ≤ θ * M := mul_le_mul_of_nonneg_left hVr hθ0
        _ ≤ (32 * ρ) * M := mul_le_mul_of_nonneg_right hθ_le hM
        _ ≤ 32 * M * (|b.1 - a.1| + |b.2 - a.2|) := by nlinarith
  have hqp := h1side q p hq hp
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2] at hqp
  exact abs_le.mpr ⟨by linarith, h1side p q hp hq⟩


end CubeTV.Proofs.CentroidMove
