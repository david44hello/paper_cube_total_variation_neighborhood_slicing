-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.RandomRestrict

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.AffineFit

/-! ### Section 1: Elementary and Measure Helpers on `cubeProb n` -/

private def dot {n : ℕ} (v x : Space n) : ℝ := ∑ i : Fin n, v i * x i

private lemma continuous_dot {n : ℕ} (v : Space n) : Continuous (dot v) := by
  unfold dot; fun_prop

private lemma dot_add_right {n : ℕ} (v x y : Space n) : dot v (x + y) = dot v x + dot v y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_smul_right {n : ℕ} (v : Space n) (c : ℝ) (x : Space n) :
    dot v (c • x) = c * dot v x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma dot_neg_right {n : ℕ} (v x : Space n) : dot v (-x) = -dot v x := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma dot_zero_right {n : ℕ} (v : Space n) : dot v 0 = 0 := by
  simp [dot]

private lemma dot_add_left {n : ℕ} (u v x : Space n) : dot (u + v) x = dot u x + dot v x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot_sub_left {n : ℕ} (u v x : Space n) : dot (u - v) x = dot u x - dot v x := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dot_smul_left {n : ℕ} (c : ℝ) (v x : Space n) : dot (c • v) x = c * dot v x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma dot_neg_left {n : ℕ} (v x : Space n) : dot (-v) x = -dot v x := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma dot_self {n : ℕ} (v : Space n) : dot v v = sqNorm v := by
  simp [dot, sqNorm, sq]

private lemma abs_dot_le_cube {n : ℕ} (v : Space n) {x : Space n} (hx : x ∈ cube n) :
    |dot v x| ≤ ∑ i : Fin n, |v i| := by
  calc |∑ i : Fin n, v i * x i|
      ≤ ∑ i : Fin n, |v i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, |v i| := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
        nlinarith [abs_nonneg (v i)]

private lemma abs_dot_le_norm_cube {n : ℕ} (v : Space n) {x : Space n} (hx : x ∈ cube n) :
    |dot v x| ≤ (n : ℝ) * ‖v‖ := by
  calc |dot v x| ≤ ∑ i : Fin n, |v i| := abs_dot_le_cube v hx
    _ ≤ ∑ _i : Fin n, ‖v‖ := Finset.sum_le_sum fun i _ => by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    _ = (n : ℝ) * ‖v‖ := by simp

private lemma integrable_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ μ
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a t)
    have ht_int := integrable_finset_sum_local t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int ht_int, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma ae_cubeProb_mem (n : ℕ) : ∀ᵐ x ∂(cubeProb n), x ∈ cube n := by
  rw [ae_iff, cubeProb, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have hemp : {x : Space n | x ∉ cube n} ∩ cube n = ∅ := by ext x; simp
  rw [hemp, measure_empty, mul_zero]

private lemma cubeProb_null_of_volume_null {n : ℕ} {S : Set (Space n)} (hS : volume S = 0) :
    cubeProb n S = 0 := by
  rw [cubeProb, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have h0 : volume (S ∩ cube n) = 0 := measure_mono_null inter_subset_left hS
  rw [h0, mul_zero]

private lemma integrable_of_bound_cubeProb {n : ℕ} {f : Space n → ℝ} (hf : AEStronglyMeasurable f (cubeProb n))
    (M : ℝ) (hM : ∀ x ∈ cube n, |f x| ≤ M) : Integrable f (cubeProb n) := by
  haveI := cubeProb_isProbabilityMeasure n
  exact Integrable.of_bound hf M ((ae_cubeProb_mem n).mono fun x hx => by
    rw [Real.norm_eq_abs]; exact hM x hx)

private lemma cubeProb_neg_preserving (n : ℕ) :
    MeasurePreserving (fun x : Space n => -x) (cubeProb n) (cubeProb n) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, cubeProb, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs]
  congr 1
  have hpre : (fun x : Space n => -x) ⁻¹' s ∩ cube n = (fun x : Space n => -x) ⁻¹' (s ∩ cube n) := by
    ext x
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (Witnesses.cube_symmBody n).symm x h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using (Witnesses.cube_symmBody n).symm (-x) h2⟩
  rw [hpre]
  exact Measure.measure_preimage_neg volume (s ∩ cube n)

private lemma integral_neg_cubeProb {n : ℕ} (f : Space n → ℝ) :
    (∫ x, f (-x) ∂(cubeProb n)) = ∫ x, f x ∂(cubeProb n) :=
  (cubeProb_neg_preserving n).integral_comp (MeasurableEquiv.neg (Space n)).measurableEmbedding f

private lemma cubeProb_real_eq_volFrac {n : ℕ} {S : Set (Space n)} (hS : S ⊆ cube n) :
    (cubeProb n).real S = volFrac S := by
  rw [Measure.real, cubeProb, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
    inter_eq_left.mpr hS, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, volFrac, vol, Measure.real, div_eq_inv_mul]

private lemma missingFrac_eq_compl {n : ℕ} {S : Set (Space n)}
    (hS : S ⊆ cube n) (hSm : NullMeasurableSet S volume) :
    missingFrac S = (cubeProb n).real Sᶜ := by
  haveI := cubeProb_isProbabilityMeasure n
  have hS_nm : NullMeasurableSet S (cubeProb n) := by
    rw [cubeProb]
    exact (hSm.mono_ac (Measure.restrict_le_self.absolutelyContinuous)).smul_measure _
  rw [missingFrac, ← cubeProb_real_eq_volFrac hS]
  have hadd : (cubeProb n).real S + (cubeProb n).real Sᶜ = 1 := by
    have hfin : (cubeProb n) S ≠ ∞ := measure_ne_top _ _
    have hfin' : (cubeProb n) Sᶜ ≠ ∞ := measure_ne_top _ _
    have hunion := measure_add_measure_compl₀ hS_nm
    have h1 : (cubeProb n) Set.univ = 1 := measure_univ
    rw [h1] at hunion
    have := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_add hfin hfin', ENNReal.toReal_one] at this
    exact this
  linarith

private lemma integral_coordScore_cubeProb {n : ℕ} (i : Fin n) :
    (∫ x, coordScore i x ∂(cubeProb n)) = 0 := by
  have h0 := missingTrace_eq_volFrac_mul (Witnesses.cube_symmBody n).toConvexBody (Subset.refl _)
  -- Direct 1D computation via product integral
  rw [cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul]
  suffices h : (∫ x in cube n, coordScore i x) = 0 by rw [h, mul_zero]
  have hQm : MeasurableSet (cube n) := (Witnesses.cube_symmBody n).compact.isClosed.measurableSet
  rw [← integral_indicator hQm]
  have hfun : (cube n).indicator (coordScore i) =
      fun x : Space n =>
        3 * (∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) -
        (∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) := by
    ext x
    by_cases hx : x ∈ cube n
    · have hxk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) = 1 :=
        fun k => indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) k (mem_univ k)) _
      simp [hx, coordScore, hxk, Finset.prod_ite_eq']
    · rw [indicator_of_notMem hx]
      have hx' : ∃ k, x k ∉ Icc (-1 : ℝ) 1 := by
        by_contra hall; push Not at hall
        exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => hall k)
      obtain ⟨k, hk⟩ := hx'
      have h1 : (∏ j : Fin n, (if j = i then (x j) ^ 2 else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      have h2 : (∏ j : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      rw [h1, h2]; ring
  rw [hfun]
  have hI1 : (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc]; norm_num
  have hI2 : (∫ t : ℝ, t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 2 / 3 := by
    have heq : (fun t : ℝ => t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
        (Icc (-1 : ℝ) 1).indicator (fun t : ℝ => t ^ 2) := by
      ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]; norm_num
  have hint1 : Integrable (fun x : Space n =>
      ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) *
        (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) := by
    have heq : (fun x : Space n => ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) *
        (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) =
        (cube n).indicator (fun x => (x i) ^ 2) := by
      ext x
      by_cases hx : x ∈ cube n
      · have hxk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) = 1 :=
          fun k => indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) k (mem_univ k)) _
        simp [hx, hxk, Finset.prod_ite_eq']
      · rw [indicator_of_notMem hx]
        have hx' : ∃ k, x k ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; push Not at hall
          exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => hall k)
        obtain ⟨k, hk⟩ := hx'
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [heq, integrable_indicator_iff hQm]
    exact ((continuous_apply i).pow 2).continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact
  have hint2 : Integrable (fun x : Space n =>
      ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) := by
    have heq : (fun x : Space n =>
        ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k)) =
        (cube n).indicator (fun _ => (1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ cube n
      · have hxk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) = 1 :=
          fun k => indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) k (mem_univ k)) _
        simp [hx, hxk]
      · rw [indicator_of_notMem hx]
        have hx' : ∃ k, x k ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; push Not at hall
          exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => hall k)
        obtain ⟨k, hk⟩ := hx'
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [heq, integrable_indicator_iff hQm]
    exact continuousOn_const.integrableOn_compact (Witnesses.cube_symmBody n).compact
  rw [integral_sub (hint1.const_mul 3) hint2, integral_const_mul,
    show (volume : Measure (Space n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (fun k t => (if k = i then t ^ 2 else 1) * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t),
    MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (fun _ t => (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t)]
  have hprod2 : (∏ _k : Fin n, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
      (2 : ℝ) ^ n := by simp [hI1]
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

private lemma continuous_totalScore {n : ℕ} : Continuous (totalScore (n := n)) := by
  unfold totalScore coordScore; fun_prop

private lemma abs_totalScore_le {n : ℕ} {x : Space n} (hx : x ∈ cube n) :
    |totalScore x| ≤ 2 * (n : ℝ) := by
  calc |∑ i : Fin n, (3 * (x i) ^ 2 - 1)|
      ≤ ∑ i : Fin n, |3 * (x i) ^ 2 - 1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
        have hxi := (Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i)
        have hsq : (x i) ^ 2 ≤ 1 := by nlinarith [hxi.1, hxi.2]
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i)]
    _ = 2 * (n : ℝ) := by simp [mul_comm]

private lemma integral_totalScore_cubeProb (n : ℕ) :
    (∫ x, totalScore x ∂(cubeProb n)) = 0 := by
  unfold totalScore
  rw [integral_finset_sum_local Finset.univ (fun i x => coordScore i x)]
  · simp [integral_coordScore_cubeProb]
  · intro i _
    refine integrable_of_bound_cubeProb
      ((by unfold coordScore; fun_prop : Continuous (coordScore i)).aestronglyMeasurable) 2 ?_
    intro x hx
    have hxi := (Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i)
    have hsq : (x i) ^ 2 ≤ 1 := by nlinarith [hxi.1, hxi.2]
    rw [coordScore, abs_le]; constructor <;> nlinarith [sq_nonneg (x i)]

private lemma missingTrace_eq_compl_integral {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S) :
    missingTrace S = ∫ x, Sᶜ.indicator totalScore x ∂(cubeProb n) := by
  unfold missingTrace missingTraceCoord totalScore
  rw [← integral_finset_sum_local Finset.univ (fun i x => Sᶜ.indicator (coordScore i) x)]
  · congr 1; ext x; by_cases hx : x ∈ Sᶜ <;> simp [hx]
  · intro i _
    have hc : Continuous (coordScore i) := by unfold coordScore; fun_prop
    refine integrable_of_bound_cubeProb (hc.aestronglyMeasurable.indicator hSm.compl) 2 ?_
    intro x hx
    by_cases hxs : x ∈ Sᶜ
    · rw [indicator_of_mem hxs]
      have hxi := (Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i)
      have hsq : (x i) ^ 2 ≤ 1 := by nlinarith [hxi.1, hxi.2]
      rw [coordScore, abs_le]; constructor <;> nlinarith [sq_nonneg (x i)]
    · rw [indicator_of_notMem hxs]; simp

private lemma missingTrace_eq_neg_integral {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S) :
    missingTrace S = -(∫ x, S.indicator totalScore x ∂(cubeProb n)) := by
  rw [missingTrace_eq_compl_integral hSm]
  have hintS : Integrable (S.indicator totalScore) (cubeProb n) :=
    integrable_of_bound_cubeProb (continuous_totalScore.aestronglyMeasurable.indicator hSm) (2 * n)
      fun x hx => by
        by_cases h : x ∈ S
        · rw [indicator_of_mem h]; exact abs_totalScore_le hx
        · rw [indicator_of_notMem h, abs_zero]; positivity
  have hintSc : Integrable (Sᶜ.indicator totalScore) (cubeProb n) :=
    integrable_of_bound_cubeProb (continuous_totalScore.aestronglyMeasurable.indicator hSm.compl) (2 * n)
      fun x hx => by
        by_cases h : x ∈ Sᶜ
        · rw [indicator_of_mem h]; exact abs_totalScore_le hx
        · rw [indicator_of_notMem h, abs_zero]; positivity
  have hadd : (∫ x, S.indicator totalScore x ∂(cubeProb n)) +
      (∫ x, Sᶜ.indicator totalScore x ∂(cubeProb n)) = 0 := by
    rw [← integral_add hintS hintSc]
    have hfun : (fun x => S.indicator totalScore x + Sᶜ.indicator totalScore x) = totalScore := by
      ext x; by_cases h : x ∈ S <;> simp [h]
    rw [hfun, integral_totalScore_cubeProb]
  linarith

/-- Elementary Cauchy-Schwarz for integrable functions on a measure space:
`(∫ f * g)^2 ≤ (∫ f^2) * (∫ g^2)`. -/
private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  set a := ∫ x, (f x) ^ 2 ∂μ
  set b := ∫ x, f x * g x ∂μ
  set c := ∫ x, (g x) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have hint1 : Integrable (fun x => t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    have hnn : 0 ≤ ∫ x, ((t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) + (g x) ^ 2) ∂μ :=
      integral_nonneg fun x => by
        have : (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) + (g x) ^ 2 = (t * f x + g x) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
    rw [integral_add hint1 hg2, integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have ha : 0 ≤ a := integral_nonneg fun x => sq_nonneg (f x)
  by_cases ha0 : a = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * b * t + c := fun t => by
      have := hquad t; rw [ha0] at this; linarith
    have hb0 : b = 0 := by
      by_contra hb
      have h1 := hlin (-(c + 1) / (2 * b))
      have h2 : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp [hb]
      linarith
    rw [hb0, ha0]; norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmin := hquad (-b / a)
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [ha_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

private lemma sq_integral_le_integral_sq_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  have h := sq_integral_mul_le (g := fun _ => (1 : ℝ)) hf2
    (by simpa using integrable_const (1 : ℝ)) (by simpa using hf)
  simpa using h

private lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

private lemma convex_combo_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; linarith
    · have h1 := mul_lt_mul_of_pos_left hx ha_pos
      have h2 := mul_lt_mul_of_pos_left hy hb_pos
      have h3 : a * c + b * c = c := by linear_combination c * hab
      linarith

private lemma logConcave_of_concaveOn_pos {n : ℕ} {φ : Space n → ℝ} {S : Set (Space n)}
    (hφ0 : ∀ x ∈ cube n, 0 ≤ φ x)
    (hφ_conc : ConcaveOn ℝ S φ)
    (hφ_off : ∀ x ∈ cube n, x ∉ S → φ x = 0) :
    ∀ x ∈ cube n, ∀ y ∈ cube n, ∀ θ : ℝ, 0 < θ → θ < 1 →
      φ x ^ (1 - θ) * φ y ^ θ ≤ φ ((1 - θ) • x + θ • y) := by
  intro x hx y hy θ hθ0 hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hxy_cube : (1 - θ) • x + θ • y ∈ cube n :=
    (Witnesses.cube_symmBody n).convex hx hy h1θ.le hθ0.le (by ring)
  by_cases hx0 : φ x = 0
  · rw [hx0, Real.zero_rpow h1θ.ne', zero_mul]; exact hφ0 _ hxy_cube
  · by_cases hy0 : φ y = 0
    · rw [hy0, Real.zero_rpow hθ0.ne', mul_zero]; exact hφ0 _ hxy_cube
    · have hxS : x ∈ S := by by_contra h; exact hx0 (hφ_off x hx h)
      have hyS : y ∈ S := by by_contra h; exact hy0 (hφ_off y hy h)
      calc φ x ^ (1 - θ) * φ y ^ θ
          ≤ (1 - θ) * φ x + θ * φ y :=
            Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le (hφ0 x hx) (hφ0 y hy) (by ring)
        _ ≤ φ ((1 - θ) • x + θ • y) :=
            hφ_conc.2 hxS hyS h1θ.le hθ0.le (by ring)

/-! ### Section 2: Moments and Subgaussian Tails of Linear Forms on `cubeProb n` -/

private lemma integral_dot_eq_zero {n : ℕ} (v : Space n) :
    (∫ x, dot v x ∂(cubeProb n)) = 0 := by
  have hneg := integral_neg_cubeProb (dot v)
  simp_rw [dot_neg_right, integral_neg] at hneg
  linarith

private lemma integral_coord_mul_cubeProb {n : ℕ} (i j : Fin n) :
    (∫ x, x i * x j ∂(cubeProb n)) = if i = j then (1 / 3 : ℝ) else 0 := by
  have hQm : MeasurableSet (cube n) := (Witnesses.cube_symmBody n).compact.isClosed.measurableSet
  rw [cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, ← integral_indicator hQm]
  have hI1 : (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc]; norm_num
  have hIt : (∫ t : ℝ, t * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 0 := by
    have heq : (fun t : ℝ => t * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
        (Icc (-1 : ℝ) 1).indicator (fun t : ℝ => t) := by
      ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]; norm_num
  have hIt2 : (∫ t : ℝ, t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 2 / 3 := by
    have heq : (fun t : ℝ => t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
        (Icc (-1 : ℝ) 1).indicator (fun t : ℝ => t ^ 2) := by
      ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]; norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hprod : (cube n).indicator (fun x : Space n => x i * x i) =
        fun x => ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) := by
      ext x
      by_cases hx : x ∈ cube n
      · have hxk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) = 1 :=
          fun k => indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) k (mem_univ k)) _
        simp [hx, hxk, Finset.prod_ite_eq', sq]
      · rw [indicator_of_notMem hx]
        have hx' : ∃ k, x k ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; push Not at hall
          exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => hall k)
        obtain ⟨k, hk⟩ := hx'
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
    rw [hprod]; dsimp only
    rw [show (volume : Measure (Space n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
        (fun k t => (if k = i then t ^ 2 else 1) * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t)]
    have hterm : ∀ k : Fin n, (∫ t : ℝ, (if k = i then t ^ 2 else 1) *
        (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
        (if k = i then (1 / 3 : ℝ) else 1) * 2 := by
      intro k; by_cases hk : k = i
      · subst hk; simp [hIt2]; ring
      · simp [hk, hI1]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [h2pos.ne']
  · rw [if_neg hij]
    have hprod : (cube n).indicator (fun x : Space n => x i * x j) =
        fun x => ∏ k : Fin n, (if k = i then x k else 1) * (if k = j then x k else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) := by
      ext x
      by_cases hx : x ∈ cube n
      · have hxk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x k) = 1 :=
          fun k => indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) k (mem_univ k)) _
        simp only [indicator_of_mem hx, hxk, mul_one, Finset.prod_mul_distrib, Finset.prod_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      · rw [indicator_of_notMem hx]
        have hx' : ∃ k, x k ∉ Icc (-1 : ℝ) 1 := by
          by_contra hall; push Not at hall
          exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => hall k)
        obtain ⟨k, hk⟩ := hx'
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
    rw [hprod]; dsimp only
    rw [show (volume : Measure (Space n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
        (fun k t => (if k = i then t else 1) * (if k = j then t else 1) *
          (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t)]
    have hgi : (∫ t : ℝ, (if i = i then t else 1) * (if i = j then t else 1) *
        (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 0 := by
      simpa [hij] using hIt
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hgi, mul_zero]

private lemma integral_dot_sq {n : ℕ} (v : Space n) :
    (∫ x, (dot v x) ^ 2 ∂(cubeProb n)) = (1 / 3 : ℝ) * sqNorm v := by
  have hfun : (fun x : Space n => (dot v x) ^ 2) =
      fun x => ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j) := by
    ext x
    simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hfun]
  have hint_ij : ∀ i j : Fin n, Integrable (fun x : Space n => (v i * v j) * (x i * x j)) (cubeProb n) := by
    intro i j
    refine integrable_of_bound_cubeProb (by fun_prop : Continuous fun x : Space n => (v i * v j) * (x i * x j)).aestronglyMeasurable
      |v i * v j| ?_
    intro x hx
    rw [abs_mul, abs_mul, abs_mul]
    have hi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
    have hj : |x j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) j (mem_univ j))
    have hprod : |x i| * |x j| ≤ 1 := by nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
    have hvv : 0 ≤ |v i| * |v j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  rw [integral_finset_sum_local Finset.univ _ (fun i _ =>
    integrable_finset_sum_local Finset.univ _ (fun j _ => hint_ij i j))]
  have hinner : ∀ i : Fin n,
      (∫ x, ∑ j : Fin n, (v i * v j) * (x i * x j) ∂(cubeProb n)) =
        (1 / 3 : ℝ) * (v i) ^ 2 := by
    intro i
    rw [integral_finset_sum_local Finset.univ _ (fun j _ => hint_ij i j)]
    have hterm : ∀ j : Fin n, (∫ x, (v i * v j) * (x i * x j) ∂(cubeProb n)) =
        if i = j then (1 / 3 : ℝ) * (v i) ^ 2 else 0 := by
      intro j
      rw [integral_const_mul, integral_coord_mul_cubeProb]
      by_cases hij : i = j
      · subst hij; simp [sq]; ring
      · simp [hij]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ i]
    simp
  simp_rw [hinner]
  rw [← Finset.mul_sum]; rfl

/-- Elementary `cosh t ≤ exp (t^2 / 2)` for all `t : ℝ`. -/
private lemma cosh_le_exp_half_sq_local (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  wlog hu : 0 ≤ u generalizing u
  · simpa [Real.cosh_neg] using this (-u) (by linarith)
  have hd_cosh : ∀ s : ℝ, HasDerivAt Real.cosh (Real.sinh s) s := fun s => by
    have h1 := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
      have hc := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      have hfun : (Real.exp ∘ Neg.neg) = fun t : ℝ => Real.exp (-t) := rfl
      rw [hfun] at hc
      convert hc using 1; ring
    have h3 : HasDerivAt (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2) ((Real.exp s + -Real.exp (-s)) / 2) s :=
      (h1.add h2).div_const 2
    have hfun : (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2) = Real.cosh := by
      ext t; exact (Real.cosh_eq t).symm
    rw [hfun] at h3
    convert h3 using 1; rw [Real.sinh_eq]; ring
  have hd_sinh : ∀ s : ℝ, HasDerivAt Real.sinh (Real.cosh s) s := fun s => by
    have h1 := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
      have hc := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      have hfun : (Real.exp ∘ Neg.neg) = fun t : ℝ => Real.exp (-t) := rfl
      rw [hfun] at hc
      convert hc using 1; ring
    have h3 : HasDerivAt (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2) ((Real.exp s - -Real.exp (-s)) / 2) s :=
      (h1.sub h2).div_const 2
    have hfun : (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh := by
      ext t; exact (Real.sinh_eq t).symm
    rw [hfun] at h3
    convert h3 using 1; rw [Real.cosh_eq]; ring
  have hdiff_cosh : Differentiable ℝ Real.cosh := fun s => (hd_cosh s).differentiableAt
  have hdiff_sinh : Differentiable ℝ Real.sinh := fun s => (hd_sinh s).differentiableAt
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    have hmono : MonotoneOn (fun s : ℝ => s * Real.cosh s - Real.sinh s) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
        ((differentiable_id.mul hdiff_cosh).sub hdiff_sinh).differentiableOn
        fun s hs => ?_
      have hd : HasDerivAt (fun r : ℝ => r * Real.cosh r - Real.sinh r) (s * Real.sinh s) s := by
        have h1 : HasDerivAt (fun r : ℝ => r * Real.cosh r) (1 * Real.cosh s + s * Real.sinh s) s :=
          (hasDerivAt_id s).mul (hd_cosh s)
        have h2 := hd_sinh s
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]
      have hs0 : 0 ≤ s := by rw [interior_Ici] at hs; exact le_of_lt hs
      have hsinh0 : 0 ≤ Real.sinh s := by
        rw [Real.sinh_eq]
        have h1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
        have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      exact mul_nonneg hs0 hsinh0
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  have hanti : AntitoneOn (fun t : ℝ => Real.cosh t * Real.exp (-(t ^ 2 / 2))) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (by fun_prop : Continuous fun t : ℝ => Real.cosh t * Real.exp (-(t ^ 2 / 2))).continuousOn
      (hdiff_cosh.mul
        ((differentiable_id.pow 2 |>.div_const 2 |>.neg).exp)).differentiableOn
      fun s hs => ?_
    have hd : HasDerivAt (fun t : ℝ => Real.cosh t * Real.exp (-(t ^ 2 / 2)))
        ((Real.sinh s - s * Real.cosh s) * Real.exp (-(s ^ 2 / 2))) s := by
      have h1 := hd_cosh s
      have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-s) s := by
        have hpow := hasDerivAt_pow 2 s
        convert (hpow.div_const 2).neg using 1; ring
      convert h1.mul h2.exp using 1; ring
    rw [hd.deriv]
    have hs0 : 0 ≤ s := by rw [interior_Ici] at hs; exact le_of_lt hs
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hsinh_le s hs0]) (Real.exp_pos _).le
  have h0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [Real.cosh_zero, zero_pow (by omega : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one] at h0
  calc Real.cosh u = (Real.cosh u * Real.exp (-(u ^ 2 / 2))) * Real.exp (u ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (u ^ 2 / 2) := mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
    _ = Real.exp (u ^ 2 / 2) := one_mul _

/-- Subgaussian MGF bound on `cubeProb n`: `E[exp(lam * dot v X)] ≤ exp(lam^2 * sqNorm v / 2)`. -/
private lemma integral_exp_dot_le {n : ℕ} (v : Space n) (lam : ℝ) :
    (∫ x, Real.exp (lam * dot v x) ∂(cubeProb n)) ≤ Real.exp (lam ^ 2 * sqNorm v / 2) := by
  have hQm : MeasurableSet (cube n) := (Witnesses.cube_symmBody n).compact.isClosed.measurableSet
  rw [cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, ← integral_indicator hQm]
  have hprod_fun : (cube n).indicator (fun x : Space n => Real.exp (lam * dot v x)) =
      fun x => ∏ i : Fin n, (Icc (-1 : ℝ) 1).indicator (fun t => Real.exp (lam * v i * t)) (x i) := by
    ext x
    by_cases hx : x ∈ cube n
    · rw [indicator_of_mem hx, dot, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hxi : x i ∈ Icc (-1 : ℝ) 1 := (Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i)
      rw [indicator_of_mem hxi]; congr 1; ring
    · rw [indicator_of_notMem hx]
      have hex : ∃ i : Fin n, x i ∉ Icc (-1 : ℝ) 1 := by
        by_contra hall; push Not at hall
        exact hx (Witnesses.cube_eq_pi n ▸ fun i _ => hall i)
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [hprod_fun, show (volume : Measure (Space n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))]
  have h1d : ∀ s : ℝ, (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (s * u)) t) ≤
      2 * Real.exp (s ^ 2 / 2) := by
    intro s
    rw [integral_indicator measurableSet_Icc]
    have hneg : (∫ t in Icc (-1 : ℝ) 1, Real.exp (s * (-t))) = ∫ t in Icc (-1 : ℝ) 1, Real.exp (s * t) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      simpa [mul_neg] using intervalIntegral.integral_comp_neg (fun t => Real.exp (s * t)) (a := (-1 : ℝ)) (b := 1)
    have hcosh : (∫ t in Icc (-1 : ℝ) 1, Real.exp (s * t)) =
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
    rw [hcosh]
    calc ∫ t in Icc (-1 : ℝ) 1, Real.cosh (s * t)
        ≤ ∫ _t in Icc (-1 : ℝ) 1, Real.exp (s ^ 2 / 2) := by
          refine setIntegral_mono_on
            ((by fun_prop : Continuous fun t : ℝ => Real.cosh (s * t)).continuousOn.integrableOn_compact isCompact_Icc)
            (integrableOn_const (hs := by simp)) measurableSet_Icc fun t ht => ?_
          calc Real.cosh (s * t) ≤ Real.exp ((s * t) ^ 2 / 2) := cosh_le_exp_half_sq_local (s * t)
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
        refine mul_le_mul (h1d (lam * v a)) ih ?_ (by positivity)
        exact Finset.prod_nonneg fun i _ => by
          rw [integral_indicator measurableSet_Icc]
          exact setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
    exact hind Finset.univ
  have hrhs : (∏ i : Fin n, (2 * Real.exp ((lam * v i) ^ 2 / 2))) =
      (2 : ℝ) ^ n * Real.exp (lam ^ 2 * sqNorm v / 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2
    calc ∑ i : Fin n, (lam * v i) ^ 2 / 2
        = (lam ^ 2 / 2) * ∑ i : Fin n, (v i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = lam ^ 2 * sqNorm v / 2 := by unfold sqNorm; ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ((2 : ℝ) ^ n)⁻¹ * (∏ i : Fin n, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun u => Real.exp (lam * v i * u)) t)
      ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * Real.exp (lam ^ 2 * sqNorm v / 2)) :=
        mul_le_mul_of_nonneg_left (hprod_le.trans_eq hrhs) (inv_nonneg.mpr h2pos.le)
    _ = Real.exp (lam ^ 2 * sqNorm v / 2) := by rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]

private lemma integral_dot_fourth_le {n : ℕ} (v : Space n) :
    (∫ x, (dot v x) ^ 4 ∂(cubeProb n)) ≤ 80 * (sqNorm v) ^ 2 := by
  have hnn : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hv0 : sqNorm v = 0
  · have hvz : v = 0 := by
      ext i
      have hle : (v i) ^ 2 ≤ sqNorm v :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      have : (v i) ^ 2 = 0 := le_antisymm (hv0 ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    simp [hvz, dot, hv0, sqNorm]
  have hv_pos : 0 < sqNorm v := lt_of_le_of_ne hnn (Ne.symm hv0)
  set r := Real.sqrt (sqNorm v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
  have hr_sq : r ^ 2 = sqNorm v := Real.sq_sqrt hnn
  set e : Space n := r⁻¹ • v
  have he_sq : sqNorm e = 1 := by
    simp only [e, sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [show ∑ i : Fin n, (v i) ^ 2 = sqNorm v from rfl, ← hr_sq]
    field_simp [hr_pos.ne']
  have hpt : ∀ x : Space n, (dot e x) ^ 4 ≤ 24 * (Real.exp (dot e x) + Real.exp (-dot e x)) := by
    intro x
    have h4 : ∀ y : ℝ, 0 ≤ y → y ^ 4 / 24 ≤ Real.exp y := by
      intro y hy
      have hsum := Real.sum_le_exp_of_nonneg hy 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have h1 : 0 ≤ y ^ 2 / 2 := by positivity
      have h2 : 0 ≤ y ^ 3 / 6 := by positivity
      linarith
    have habs : |dot e x| ^ 4 / 24 ≤ Real.exp |dot e x| := h4 _ (abs_nonneg _)
    have hexp_abs : Real.exp |dot e x| ≤ Real.exp (dot e x) + Real.exp (-dot e x) := by
      rcases le_total 0 (dot e x) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-dot e x)]
      · rw [abs_of_nonpos h]; linarith [Real.exp_pos (dot e x)]
    have hsq4 : (dot e x) ^ 4 = |dot e x| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [hsq4]; linarith
  have hint4 : Integrable (fun x => (dot e x) ^ 4) (cubeProb n) :=
    integrable_of_bound_cubeProb ((continuous_dot e).pow 4).aestronglyMeasurable (((n : ℝ) * ‖e‖) ^ 4)
      fun x hx => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_norm_cube e hx) 4
  have hint_ep : Integrable (fun x => Real.exp (dot e x)) (cubeProb n) :=
    integrable_of_bound_cubeProb (Real.continuous_exp.comp (continuous_dot e)).aestronglyMeasurable
      (Real.exp ((n : ℝ) * ‖e‖)) fun x hx => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_dot_le_norm_cube e hx))
  have hint_en : Integrable (fun x => Real.exp (-dot e x)) (cubeProb n) :=
    integrable_of_bound_cubeProb (Real.continuous_exp.comp (continuous_dot e).neg).aestronglyMeasurable
      (Real.exp ((n : ℝ) * ‖e‖)) fun x hx => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (abs_dot_le_norm_cube e hx))
  have he_int : (∫ x, (dot e x) ^ 4 ∂(cubeProb n)) ≤ 80 := by
    have hint_rhs : Integrable (fun x => 24 * (Real.exp (dot e x) + Real.exp (-dot e x))) (cubeProb n) :=
      (hint_ep.add hint_en).const_mul 24
    have hmono := integral_mono hint4 hint_rhs hpt
    rw [integral_const_mul, integral_add hint_ep hint_en] at hmono
    have h1 := integral_exp_dot_le e 1
    have h2 := integral_exp_dot_le e (-1)
    simp only [one_mul, neg_one_mul, one_pow, neg_sq, he_sq, mul_one] at h1 h2
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 5 / 3 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h
      rw [abs_le] at h
      linarith [h.2]
    linarith
  have hscale : (fun x : Space n => (dot v x) ^ 4) = fun x => r ^ 4 * (dot e x) ^ 4 := by
    ext x; simp only [e, dot_smul_left, mul_pow]
    field_simp [hr_pos.ne']
  rw [hscale, integral_const_mul]
  have hr4 : r ^ 4 = (sqNorm v) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr_sq]
  rw [hr4]; nlinarith [sq_nonneg (sqNorm v)]

private lemma integral_pos_dot_ge {n : ℕ} (v : Space n) :
    (1 / 300 : ℝ) * Real.sqrt (sqNorm v) ≤ ∫ x, max (dot v x) 0 ∂(cubeProb n) := by
  have hnn : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set r := Real.sqrt (sqNorm v)
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero]; exact integral_nonneg fun _ => le_max_right _ _
  have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
  have hr_sq : r ^ 2 = sqNorm v := Real.sq_sqrt hnn
  have hpt : ∀ x : Space n, (dot v x) ^ 2 ≤ 30 * r * |dot v x| + (dot v x) ^ 4 / (30 * r) ^ 2 := by
    intro x
    set z := |dot v x|
    have hz : 0 ≤ z := abs_nonneg _
    have hsq : (dot v x) ^ 2 = z ^ 2 := (sq_abs _).symm
    have h4 : (dot v x) ^ 4 = z ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [hsq, h4]
    rcases le_total z (30 * r) with h | h
    · have h1 : z ^ 2 ≤ 30 * r * z := by nlinarith
      have h2 : 0 ≤ z ^ 4 / (30 * r) ^ 2 := by positivity
      linarith
    · have h1 : z ^ 2 * (30 * r) ^ 2 ≤ z ^ 4 := by
        have hsq_le : (30 * r) ^ 2 ≤ z ^ 2 := by nlinarith
        have h4eq : z ^ 4 = z ^ 2 * z ^ 2 := by ring
        rw [h4eq]
        exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg z)
      have h2 : z ^ 2 ≤ z ^ 4 / (30 * r) ^ 2 := (le_div_iff₀ (by positivity)).mpr h1
      have h3 : 0 ≤ 30 * r * z := by positivity
      linarith
  have hint2 : Integrable (fun x => (dot v x) ^ 2) (cubeProb n) :=
    integrable_of_bound_cubeProb ((continuous_dot v).pow 2).aestronglyMeasurable (((n : ℝ) * ‖v‖) ^ 2)
      fun x hx => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_norm_cube v hx) 2
  have hint1 : Integrable (fun x => |dot v x|) (cubeProb n) :=
    integrable_of_bound_cubeProb (continuous_dot v).abs.aestronglyMeasurable ((n : ℝ) * ‖v‖)
      fun x hx => by rw [abs_abs]; exact abs_dot_le_norm_cube v hx
  have hint4 : Integrable (fun x => (dot v x) ^ 4) (cubeProb n) :=
    integrable_of_bound_cubeProb ((continuous_dot v).pow 4).aestronglyMeasurable (((n : ℝ) * ‖v‖) ^ 4)
      fun x hx => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_norm_cube v hx) 4
  have hint_rhs : Integrable (fun x => 30 * r * |dot v x| + (dot v x) ^ 4 / (30 * r) ^ 2) (cubeProb n) :=
    (hint1.const_mul (30 * r)).add (hint4.div_const ((30 * r) ^ 2))
  have hmono := integral_mono hint2 hint_rhs hpt
  rw [integral_add (hint1.const_mul (30 * r)) (hint4.div_const _), integral_const_mul, integral_div,
    integral_dot_sq] at hmono
  have h4 := integral_dot_fourth_le v
  have hdiv : (∫ x, (dot v x) ^ 4 ∂(cubeProb n)) / (30 * r) ^ 2 ≤ (4 / 45 : ℝ) * r ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h4' : (∫ x, (dot v x) ^ 4 ∂(cubeProb n)) ≤ 80 * r ^ 4 := by
      have : (sqNorm v) ^ 2 = r ^ 4 := by rw [← hr_sq]; ring
      linarith
    nlinarith
  have habs_ge : (1 / 150 : ℝ) * r ≤ ∫ x, |dot v x| ∂(cubeProb n) := by
    have hmul : (11 / 45 : ℝ) * r ^ 2 ≤ 30 * r * ∫ x, |dot v x| ∂(cubeProb n) := by
      rw [← hr_sq] at hmono; linarith
    have hmul2 : r * ((1 / 150 : ℝ) * r) ≤ r * (∫ x, |dot v x| ∂(cubeProb n)) := by nlinarith
    exact le_of_mul_le_mul_left hmul2 hr_pos
  have hpos_eq : 2 * (∫ x, max (dot v x) 0 ∂(cubeProb n)) = ∫ x, |dot v x| ∂(cubeProb n) := by
    have hpt2 : ∀ x : Space n, max (dot v x) 0 + max (dot v (-x)) 0 = |dot v x| := by
      intro x; rw [dot_neg_right]
      rcases le_total 0 (dot v x) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    have hint_p : Integrable (fun x => max (dot v x) 0) (cubeProb n) :=
      integrable_of_bound_cubeProb ((continuous_dot v).max continuous_const).aestronglyMeasurable
        ((n : ℝ) * ‖v‖) fun x hx => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le ((le_abs_self _).trans (abs_dot_le_norm_cube v hx)) (by positivity)
    have hint_pn : Integrable (fun x => max (dot v (-x)) 0) (cubeProb n) :=
      integrable_of_bound_cubeProb (((continuous_dot v).comp continuous_neg).max continuous_const).aestronglyMeasurable
        ((n : ℝ) * ‖v‖) fun x hx => by
          rw [abs_of_nonneg (le_max_right _ _), dot_neg_right]
          exact max_le ((neg_le_abs _).trans (abs_dot_le_norm_cube v hx)) (by positivity)
    have hneg := integral_neg_cubeProb (fun x => max (dot v x) 0)
    have hsum : (∫ x, (max (dot v x) 0 + max (dot v (-x)) 0) ∂(cubeProb n)) =
        ∫ x, |dot v x| ∂(cubeProb n) := by simp_rw [hpt2]
    rw [integral_add hint_p hint_pn, hneg] at hsum
    linarith
  linarith

private lemma subgaussian_tail_prob {n : ℕ} {v : Space n} {M u : ℝ}
    (hM : 0 < M) (hv : sqNorm v ≤ M ^ 2) (hu : 0 < u) :
    (cubeProb n).real {x | u ≤ dot v x} ≤ Real.exp (-u ^ 2 / (2 * M ^ 2)) := by
  set lam := u / M ^ 2
  have hlam : 0 < lam := div_pos hu (pow_pos hM 2)
  have hmeas : MeasurableSet {x : Space n | u ≤ dot v x} :=
    measurableSet_le measurable_const (continuous_dot v).measurable
  have hint_exp : Integrable (fun x => Real.exp (lam * dot v x)) (cubeProb n) :=
    integrable_of_bound_cubeProb
      (Real.continuous_exp.comp (continuous_const.mul (continuous_dot v))).aestronglyMeasurable
      (Real.exp (lam * ((n : ℝ) * ‖v‖))) fun x hx => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_dot_le_norm_cube v hx)) hlam.le)
  have hpt : ∀ x : Space n,
      ({x : Space n | u ≤ dot v x}).indicator (fun _ => Real.exp (lam * u)) x ≤
        Real.exp (lam * dot v x) := by
    intro x
    by_cases hx : u ≤ dot v x
    · rw [indicator_of_mem hx]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam.le)
    · rw [indicator_of_notMem hx]; exact (Real.exp_pos _).le
  have hint_ind : Integrable (({x : Space n | u ≤ dot v x}).indicator (fun _ => Real.exp (lam * u))) (cubeProb n) :=
    (integrable_const _).indicator hmeas
  have hmono := integral_mono hint_ind hint_exp hpt
  rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul] at hmono
  have hmgf := integral_exp_dot_le v lam
  have hle : Real.exp (lam * u) * (cubeProb n).real {x | u ≤ dot v x} ≤
      Real.exp (lam ^ 2 * M ^ 2 / 2) := by
    calc Real.exp (lam * u) * (cubeProb n).real {x | u ≤ dot v x}
        = (cubeProb n).real {x | u ≤ dot v x} * Real.exp (lam * u) := mul_comm _ _
      _ ≤ ∫ x, Real.exp (lam * dot v x) ∂(cubeProb n) := hmono
      _ ≤ Real.exp (lam ^ 2 * sqNorm v / 2) := hmgf
      _ ≤ Real.exp (lam ^ 2 * M ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])
  have hdiv : (cubeProb n).real {x | u ≤ dot v x} ≤
      Real.exp (lam ^ 2 * M ^ 2 / 2 - lam * u) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hle
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp only [lam]; field_simp [hM.ne']; ring

private lemma subgaussian_tail_pos {n : ℕ} {v : Space n} {M u : ℝ}
    (hM : 0 < M) (hv : sqNorm v ≤ M ^ 2) (hu : 0 < u) :
    (∫ x, max (dot v x - u) 0 ∂(cubeProb n)) ≤
      (M ^ 2 / u) * Real.exp (-u ^ 2 / (2 * M ^ 2)) := by
  set lam := u / M ^ 2
  have hlam : 0 < lam := div_pos hu (pow_pos hM 2)
  have hpt : ∀ x : Space n,
      max (dot v x - u) 0 ≤ lam⁻¹ * Real.exp (-lam * u) * Real.exp (lam * dot v x) := by
    intro x
    rcases le_total (dot v x - u) 0 with h | h
    · rw [max_eq_right h]; positivity
    · rw [max_eq_left h]
      have h1 : lam * (dot v x - u) ≤ Real.exp (lam * (dot v x - u)) := by
        linarith [Real.add_one_le_exp (lam * (dot v x - u))]
      have h2 : dot v x - u ≤ lam⁻¹ * Real.exp (lam * (dot v x - u)) := by
        calc dot v x - u = lam⁻¹ * (lam * (dot v x - u)) := by field_simp [hlam.ne']
          _ ≤ lam⁻¹ * Real.exp (lam * (dot v x - u)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
      calc dot v x - u ≤ lam⁻¹ * Real.exp (lam * (dot v x - u)) := h2
        _ = lam⁻¹ * Real.exp (-lam * u) * Real.exp (lam * dot v x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_l : Integrable (fun x => max (dot v x - u) 0) (cubeProb n) :=
    integrable_of_bound_cubeProb (((continuous_dot v).sub continuous_const).max continuous_const).aestronglyMeasurable
      ((n : ℝ) * ‖v‖ + |u|) fun x hx => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (dot v x), abs_dot_le_norm_cube v hx, neg_le_abs u])
          (by positivity)
  have hint_exp : Integrable (fun x => Real.exp (lam * dot v x)) (cubeProb n) :=
    integrable_of_bound_cubeProb
      (Real.continuous_exp.comp (continuous_const.mul (continuous_dot v))).aestronglyMeasurable
      (Real.exp (lam * ((n : ℝ) * ‖v‖))) fun x hx => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_dot_le_norm_cube v hx)) hlam.le)
  have hmono := integral_mono hint_l (hint_exp.const_mul (lam⁻¹ * Real.exp (-lam * u))) hpt
  rw [integral_const_mul] at hmono
  calc ∫ x, max (dot v x - u) 0 ∂(cubeProb n)
      ≤ lam⁻¹ * Real.exp (-lam * u) * Real.exp (lam ^ 2 * sqNorm v / 2) :=
        hmono.trans (mul_le_mul_of_nonneg_left (integral_exp_dot_le v lam) (by positivity))
    _ ≤ lam⁻¹ * Real.exp (-lam * u) * Real.exp (lam ^ 2 * M ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])) (by positivity)
    _ = (M ^ 2 / u) * Real.exp (-u ^ 2 / (2 * M ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        have hinv : lam⁻¹ = M ^ 2 / u := by dsimp only [lam]; rw [inv_div]
        rw [hinv]; congr 2; dsimp only [lam]; field_simp [hM.ne']; ring

private lemma subgaussian_tail_pos_sq {n : ℕ} {v : Space n} {M u : ℝ}
    (hM : 0 < M) (hv : sqNorm v ≤ M ^ 2) (hu : 0 < u) :
    (∫ x, (max (dot v x - u) 0) ^ 2 ∂(cubeProb n)) ≤
      2 * (M ^ 2 / u) ^ 2 * Real.exp (-u ^ 2 / (2 * M ^ 2)) := by
  set lam := u / M ^ 2
  have hlam : 0 < lam := div_pos hu (pow_pos hM 2)
  have hpt : ∀ x : Space n,
      (max (dot v x - u) 0) ^ 2 ≤ 2 * lam⁻¹ ^ 2 * Real.exp (-lam * u) * Real.exp (lam * dot v x) := by
    intro x
    rcases le_total (dot v x - u) 0 with h | h
    · rw [max_eq_right h, zero_pow (by omega)]; positivity
    · rw [max_eq_left h]
      set y := lam * (dot v x - u)
      have hy : 0 ≤ y := mul_nonneg hlam.le h
      have hsum := Real.sum_le_exp_of_nonneg hy 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hy2 : y ^ 2 ≤ 2 * Real.exp y := by linarith
      have h2 : (dot v x - u) ^ 2 ≤ 2 * lam⁻¹ ^ 2 * Real.exp y := by
        have hrew : (dot v x - u) ^ 2 = lam⁻¹ ^ 2 * y ^ 2 := by
          dsimp only [y]; rw [mul_pow]; field_simp [hlam.ne']
        rw [hrew]; nlinarith [sq_nonneg lam⁻¹]
      calc (dot v x - u) ^ 2 ≤ 2 * lam⁻¹ ^ 2 * Real.exp (lam * (dot v x - u)) := h2
        _ = 2 * lam⁻¹ ^ 2 * Real.exp (-lam * u) * Real.exp (lam * dot v x) := by
            rw [mul_assoc (2 * lam⁻¹ ^ 2), ← Real.exp_add]; congr 2; ring
  have hint_l : Integrable (fun x => (max (dot v x - u) 0) ^ 2) (cubeProb n) :=
    integrable_of_bound_cubeProb
      ((((continuous_dot v).sub continuous_const).max continuous_const).pow 2).aestronglyMeasurable
      (((n : ℝ) * ‖v‖ + |u|) ^ 2) fun x hx => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le (by linarith [le_abs_self (dot v x), abs_dot_le_norm_cube v hx, neg_le_abs u])
            (by positivity)) 2
  have hint_exp : Integrable (fun x => Real.exp (lam * dot v x)) (cubeProb n) :=
    integrable_of_bound_cubeProb
      (Real.continuous_exp.comp (continuous_const.mul (continuous_dot v))).aestronglyMeasurable
      (Real.exp (lam * ((n : ℝ) * ‖v‖))) fun x hx => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_dot_le_norm_cube v hx)) hlam.le)
  have hmono := integral_mono hint_l (hint_exp.const_mul (2 * lam⁻¹ ^ 2 * Real.exp (-lam * u))) hpt
  rw [integral_const_mul] at hmono
  calc ∫ x, (max (dot v x - u) 0) ^ 2 ∂(cubeProb n)
      ≤ 2 * lam⁻¹ ^ 2 * Real.exp (-lam * u) * Real.exp (lam ^ 2 * sqNorm v / 2) :=
        hmono.trans (mul_le_mul_of_nonneg_left (integral_exp_dot_le v lam) (by positivity))
    _ ≤ 2 * lam⁻¹ ^ 2 * Real.exp (-lam * u) * Real.exp (lam ^ 2 * M ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])) (by positivity)
    _ = 2 * (M ^ 2 / u) ^ 2 * Real.exp (-u ^ 2 / (2 * M ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        have hinv : lam⁻¹ = M ^ 2 / u := by dsimp only [lam]; rw [inv_div]
        rw [hinv]; congr 2; dsimp only [lam]; field_simp [hM.ne']; ring

/-- Reusable subgaussian first-moment bound: if `0 ≤ f ≤ B` on `cube n` with `E[f] ≤ 1` (`B ≥ 1`)
and `sqNorm e = 1`, then `E[|dot e X| * f] ≤ 3 * √(log (e * B))`. -/
private lemma subgaussian_first_moment_bound {n : ℕ} {B : ℝ} (hB : 1 ≤ B)
    {f : Space n → ℝ} (hfm : Measurable f) (hfbd : ∀ x ∈ cube n, 0 ≤ f x ∧ f x ≤ B)
    (hfmean : (∫ x, f x ∂(cubeProb n)) ≤ 1)
    {e : Space n} (he : sqNorm e = 1) :
    (∫ x, |dot e x| * f x ∂(cubeProb n)) ≤ 3 * Real.sqrt (Real.log (Real.exp 1 * B)) := by
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * B) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg hB]
  set M := 2 * Real.sqrt (Real.log (Real.exp 1 * B))
  have hM_ge2 : 2 ≤ M := by
    have hsqrt1 : 1 ≤ Real.sqrt (Real.log (Real.exp 1 * B)) :=
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (Real.log (Real.exp 1 * B)) := Real.sqrt_le_sqrt hlog_ge1
    dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hM_sq : M ^ 2 = 4 * Real.log (Real.exp 1 * B) := by
    dsimp only [M]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hpt : ∀ x ∈ cube n,
      |dot e x| * f x ≤ M * f x + B * (max (dot e x - M) 0 + max (dot (-e) x - M) 0) := by
    intro x hx
    have hfx := hfbd x hx
    have hmax : max (|dot e x| - M) 0 ≤ max (dot e x - M) 0 + max (dot (-e) x - M) 0 := by
      rw [dot_neg_left]
      rcases le_total 0 (dot e x) with h | h
      · rw [abs_of_nonneg h]; linarith [le_max_right (-dot e x - M) 0]
      · rw [abs_of_nonpos h]; linarith [le_max_right (dot e x - M) 0]
    rcases le_total |dot e x| M with h | h
    · have h1 : |dot e x| * f x ≤ M * f x := mul_le_mul_of_nonneg_right h hfx.1
      have h2 : 0 ≤ B * (max (dot e x - M) 0 + max (dot (-e) x - M) 0) :=
        mul_nonneg (by linarith) (add_nonneg (le_max_right _ _) (le_max_right _ _))
      linarith
    · have h1 : |dot e x| * f x = M * f x + (|dot e x| - M) * f x := by ring
      have h2 : (|dot e x| - M) * f x ≤ B * (|dot e x| - M) := by nlinarith
      have h3 : |dot e x| - M = max (|dot e x| - M) 0 := (max_eq_left (by linarith)).symm
      nlinarith
  have hint_lhs : Integrable (fun x => |dot e x| * f x) (cubeProb n) :=
    integrable_of_bound_cubeProb ((continuous_dot e).abs.aestronglyMeasurable.mul hfm.aestronglyMeasurable)
      (((n : ℝ) * ‖e‖) * B) fun x hx => by
        rw [abs_mul, abs_abs, abs_of_nonneg (hfbd x hx).1]
        exact mul_le_mul (abs_dot_le_norm_cube e hx) (hfbd x hx).2 (hfbd x hx).1 (by positivity)
  have hint_f : Integrable f (cubeProb n) :=
    integrable_of_bound_cubeProb hfm.aestronglyMeasurable B fun x hx => by
      rw [abs_of_nonneg (hfbd x hx).1]; exact (hfbd x hx).2
  have hint_p : Integrable (fun x => max (dot e x - M) 0) (cubeProb n) :=
    integrable_of_bound_cubeProb (((continuous_dot e).sub continuous_const).max continuous_const).aestronglyMeasurable
      ((n : ℝ) * ‖e‖ + M) fun x hx => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (dot e x), abs_dot_le_norm_cube e hx]) (by positivity)
  have hint_n : Integrable (fun x => max (dot (-e) x - M) 0) (cubeProb n) :=
    integrable_of_bound_cubeProb (((continuous_dot (-e)).sub continuous_const).max continuous_const).aestronglyMeasurable
      ((n : ℝ) * ‖-e‖ + M) fun x hx => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (dot (-e) x), abs_dot_le_norm_cube (-e) hx]) (by positivity)
  have hint_pn : Integrable (fun x => max (dot e x - M) 0 + max (dot (-e) x - M) 0) (cubeProb n) :=
    hint_p.add hint_n
  have hint_rhs : Integrable (fun x => M * f x + B * (max (dot e x - M) 0 + max (dot (-e) x - M) 0)) (cubeProb n) :=
    (hint_f.const_mul M).add (hint_pn.const_mul B)
  have hmono := integral_mono_ae hint_lhs hint_rhs ((ae_cubeProb_mem n).mono hpt)
  have hrhs_eq : (∫ x, (M * f x + B * (max (dot e x - M) 0 + max (dot (-e) x - M) 0)) ∂(cubeProb n)) =
      M * (∫ x, f x ∂(cubeProb n)) + B * ((∫ x, max (dot e x - M) 0 ∂(cubeProb n)) +
        ∫ x, max (dot (-e) x - M) 0 ∂(cubeProb n)) := by
    rw [integral_add (hint_f.const_mul M) (hint_pn.const_mul B),
      integral_const_mul, integral_const_mul, integral_add hint_p hint_n]
  rw [hrhs_eq] at hmono
  have hne_sq : sqNorm (-e) = 1 := by simpa [sqNorm] using he
  have ht1 := subgaussian_tail_pos (v := e) (M := 1) (u := M) one_pos (by simp [he]) hM_pos
  have ht2 := subgaussian_tail_pos (v := -e) (M := 1) (u := M) one_pos (by simp [hne_sq]) hM_pos
  have hexp_val : Real.exp (-M ^ 2 / (2 * 1 ^ 2)) = (Real.exp 1 * B)⁻¹ ^ 2 := by
    rw [hM_sq]
    have hrew : -(4 * Real.log (Real.exp 1 * B)) / (2 * (1 : ℝ) ^ 2) =
        Real.log (Real.exp 1 * B) * (-2 : ℝ) := by ring
    rw [hrew, Real.exp_mul, Real.exp_log (by positivity)]
    have hpow : (Real.exp 1 * B) ^ (-2 : ℝ) = ((Real.exp 1 * B) ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hpow, inv_pow]
  rw [hexp_val] at ht1 ht2
  have htail_le : B * ((1 ^ 2 / M) * (Real.exp 1 * B)⁻¹ ^ 2 + (1 ^ 2 / M) * (Real.exp 1 * B)⁻¹ ^ 2) ≤ 1 := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (Real.exp 1 * B)⁻¹ ^ 2 ≤ (1 * B)⁻¹ ^ 2 := by
      gcongr
    have h2 : (2 : ℝ) / M ≤ 1 := by rw [div_le_one hM_pos]; exact hM_ge2
    have hprod : B * ((1 ^ 2 / M) * (Real.exp 1 * B)⁻¹ ^ 2 + (1 ^ 2 / M) * (Real.exp 1 * B)⁻¹ ^ 2) =
        (2 / M) * (B * (Real.exp 1 * B)⁻¹ ^ 2) := by ring
    rw [hprod]
    have hBinv : B * (Real.exp 1 * B)⁻¹ ^ 2 ≤ 1 := by
      calc B * (Real.exp 1 * B)⁻¹ ^ 2 ≤ B * (1 * B)⁻¹ ^ 2 := by gcongr
        _ = B⁻¹ := by field_simp [show B ≠ 0 by linarith]
        _ ≤ 1 := inv_le_one_of_one_le₀ hB
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM_pos.le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ B) (sq_nonneg (Real.exp 1 * B)⁻¹)]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (Real.exp 1 * B)) :=
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt (Real.log (Real.exp 1 * B)) := Real.sqrt_le_sqrt hlog_ge1
  have hMf : M * ∫ x, f x ∂(cubeProb n) ≤ M := by nlinarith
  calc ∫ x, |dot e x| * f x ∂(cubeProb n)
      ≤ M * ∫ x, f x ∂(cubeProb n) + B * ((1 ^ 2 / M) * (Real.exp 1 * B)⁻¹ ^ 2 +
          (1 ^ 2 / M) * (Real.exp 1 * B)⁻¹ ^ 2) := by nlinarith
    _ ≤ M + 1 := by linarith
    _ ≤ 3 * Real.sqrt (Real.log (Real.exp 1 * B)) := by dsimp only [M]; linarith

/-- Duality helper: bounding `∑ i, (∫ x_i f)^2` by testing unit vectors `e`. -/
private lemma first_moment_sqNorm_le_of_dual {n : ℕ} {f : Space n → ℝ}
    (hint : ∀ i : Fin n, Integrable (fun x => x i * f x) (cubeProb n))
    {R : ℝ} (hR : 0 ≤ R)
    (hdual : ∀ e : Space n, sqNorm e = 1 → (∫ x, dot e x * f x ∂(cubeProb n)) ≤ R) :
    ∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2 ≤ R ^ 2 := by
  let u : Space n := fun i => ∫ x, x i * f x ∂(cubeProb n)
  set r := Real.sqrt (sqNorm u)
  have hnn : 0 ≤ sqNorm u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr_sq : r ^ 2 = sqNorm u := Real.sq_sqrt hnn
  by_cases hr0 : r = 0
  · change sqNorm u ≤ R ^ 2; rw [← hr_sq, hr0, zero_pow (by omega)]; exact sq_nonneg R
  have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
  let e : Space n := r⁻¹ • u
  have he_sq : sqNorm e = 1 := by
    simp only [e, sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [show ∑ i : Fin n, (u i) ^ 2 = sqNorm u from rfl, ← hr_sq]
    field_simp [hr_pos.ne']
  have hr_eq : r = ∫ x, dot e x * f x ∂(cubeProb n) := by
    have hfun : (fun x : Space n => dot e x * f x) = fun x => ∑ i : Fin n, e i * (x i * f x) := by
      ext x; simp only [dot, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfun, integral_finset_sum_local Finset.univ _ (fun i _ => (hint i).const_mul (e i))]
    simp_rw [integral_const_mul]
    change r = ∑ i : Fin n, (r⁻¹ * u i) * u i
    simp_rw [mul_assoc, ← Finset.mul_sum, ← sq]
    rw [show ∑ i : Fin n, (u i) ^ 2 = sqNorm u from rfl, ← hr_sq]
    field_simp [hr_pos.ne']
  have hle : r ≤ R := hr_eq ▸ hdual e he_sq
  change sqNorm u ≤ R ^ 2
  rw [← hr_sq]
  nlinarith [hr_pos]

/-! ### Section 3: Convex Function `g` on Open Convex `A₀` -/

/-- If `A₀ ⊆ cube n` is open, convex, and has `cubeProb n` measure `> 1 / 2`, then `0 ∈ A₀`. -/
private lemma zero_mem_of_prob_gt_half {n : ℕ} {A₀ : Set (Space n)}
    (hopen : IsOpen A₀) (hconv : Convex ℝ A₀) (hprob : (1 / 2 : ℝ) < (cubeProb n).real A₀) :
    (0 : Space n) ∈ A₀ := by
  by_contra h0
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_point_open hconv hopen h0
  have hf0 : f 0 = 0 := map_zero f
  let H : Set (Space n) := {x | 0 < f x}
  let Hn : Set (Space n) := {x | 0 < f (-x)}
  have hHm : MeasurableSet H := isOpen_lt continuous_const f.continuous |>.measurableSet
  have hHnm : MeasurableSet Hn := isOpen_lt continuous_const (f.continuous.comp continuous_neg) |>.measurableSet
  have hsub : A₀ ⊆ H := fun x hx => by change 0 < f x; linarith [hsep x hx]
  have hdisj : Disjoint H Hn := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    change 0 < f x at hx1
    change 0 < f (-x) at hx2
    rw [map_neg] at hx2
    linarith
  have hsymm : (cubeProb n) Hn = (cubeProb n) H := by
    have hpre : Hn = (fun x : Space n => -x) ⁻¹' H := rfl
    rw [hpre, (cubeProb_neg_preserving n).measure_preimage hHm.nullMeasurableSet]
  haveI := cubeProb_isProbabilityMeasure n
  have hsum_le : (cubeProb n).real H + (cubeProb n).real Hn ≤ 1 := by
    have hunion : (cubeProb n) (H ∪ Hn) = (cubeProb n) H + (cubeProb n) Hn :=
      measure_union hdisj hHnm
    have hle : (cubeProb n) (H ∪ Hn) ≤ 1 := by
      calc (cubeProb n) (H ∪ Hn) ≤ (cubeProb n) Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    rw [hunion] at hle
    have := ENNReal.toReal_mono (by simp) hle
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
    exact this
  have hHeq : (cubeProb n).real Hn = (cubeProb n).real H := by
    simp only [Measure.real, hsymm]
  have hA_le : (cubeProb n).real A₀ ≤ (cubeProb n).real H :=
    measureReal_mono hsub (measure_ne_top _ _)
  linarith

/-- Any bounded convex function on an open convex set is continuous on that set. -/
private lemma convexOn_open_continuousOn {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ} {B : ℝ}
    (hopen : IsOpen A₀) (hconv : ConvexOn ℝ A₀ g) (hB : 0 < B)
    (hbd : ∀ x ∈ A₀, 0 ≤ g x ∧ g x ≤ B) : ContinuousOn g A₀ := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  set α := min (ε / (2 * B)) (1 / 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
  have hα_lt1 : α < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨α * (r / 2), by positivity, fun x hx hdist => ?_⟩
  rw [Real.dist_eq]
  -- Point y₁ = x₀ + α⁻¹ • (x - x₀) ∈ B(x₀, r) ⊆ A₀
  let y₁ : Space n := x₀ + α⁻¹ • (x - x₀)
  have hy₁_mem : y₁ ∈ A₀ := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y₁ - x₀ = α⁻¹ • (x - x₀) := by simp [y₁]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
    rw [dist_eq_norm] at hdist
    calc α⁻¹ * ‖x - x₀‖ < α⁻¹ * (α * (r / 2)) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hα_pos)
      _ = r / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
      _ < r := by linarith
  -- Point y₂ = x₀ - α⁻¹ • (x - x₀) ∈ B(x₀, r) ⊆ A₀
  let y₂ : Space n := x₀ - α⁻¹ • (x - x₀)
  have hy₂_mem : y₂ ∈ A₀ := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y₂ - x₀ = -(α⁻¹ • (x - x₀)) := by simp [y₂]
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
    rw [dist_eq_norm] at hdist
    calc α⁻¹ * ‖x - x₀‖ < α⁻¹ * (α * (r / 2)) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hα_pos)
      _ = r / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
      _ < r := by linarith
  have hx_comb : (1 - α) • x₀ + α • y₁ = x := by
    ext i; simp only [y₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hα_pos.ne']; ring
  have hx₀_comb : (1 / (1 + α)) • x + (α / (1 + α)) • y₂ = x₀ := by
    ext i; simp only [y₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1α : 1 + α ≠ 0 := by linarith
    field_simp [hα_pos.ne', h1α]; ring
  have hup : g x ≤ g x₀ + α * B := by
    have hc := hconv.2 hx₀ hy₁_mem (by linarith : 0 ≤ 1 - α) hα_pos.le (by ring)
    rw [hx_comb] at hc
    simp only [smul_eq_mul] at hc
    have hgx₀ := (hbd x₀ hx₀).1
    have hgy₁ := (hbd y₁ hy₁_mem).2
    nlinarith
  have hlo : g x₀ - α * B ≤ g x := by
    have h1α : 0 < 1 + α := by linarith
    have hc := hconv.2 hx hy₂_mem (div_nonneg zero_le_one h1α.le) (div_nonneg hα_pos.le h1α.le)
      (by field_simp [h1α.ne'])
    rw [hx₀_comb] at hc
    simp only [smul_eq_mul] at hc
    have hmul : (1 + α) * g x₀ ≤ g x + α * g y₂ := by
      have h1 := mul_le_mul_of_nonneg_left hc h1α.le
      have hrhs : (1 + α) * (1 / (1 + α) * g x + α / (1 + α) * g y₂) = g x + α * g y₂ := by
        field_simp [h1α.ne']
      linarith
    have hgx₀ := (hbd x₀ hx₀).1
    have hgy₂ := (hbd y₂ hy₂_mem).2
    nlinarith
  have hαB : α * B ≤ ε / 2 := by
    have : α ≤ ε / (2 * B) := min_le_left _ _
    have := mul_le_mul_of_nonneg_right this hB.le
    calc α * B ≤ ε / (2 * B) * B := this
      _ = ε / 2 := by field_simp [hB.ne']
  rw [abs_lt]; constructor <;> linarith

/-- Existence of a supporting linear functional at `0 ∈ A₀` for a continuous convex function `g`
on an open convex set `A₀`. -/
private lemma convexOn_open_supporting_linear {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hopen : IsOpen A₀) (hconv : ConvexOn ℝ A₀ g) (hcont : ContinuousOn g A₀)
    (h0 : (0 : Space n) ∈ A₀) :
    ∃ v₀ : Space n, ∀ x ∈ A₀, g 0 + dot v₀ x ≤ g x := by
  let Epi : Set (Space n × ℝ) := {p | p.1 ∈ A₀ ∧ g p.1 < p.2}
  have hEpi_conv : Convex ℝ Epi := by
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ a b ha hb hab
    refine ⟨hconv.1 hx₁ hx₂ ha hb hab, ?_⟩
    calc g (a • x₁ + b • x₂) ≤ a * g x₁ + b * g x₂ := hconv.2 hx₁ hx₂ ha hb hab
      _ < a * y₁ + b * y₂ := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; simp [hy₂]
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have ha1 : a = 1 := by linarith
              subst ha1; simp [hy₁]
            · linarith [mul_lt_mul_of_pos_left hy₁ ha_pos, mul_lt_mul_of_pos_left hy₂ hb_pos]
  have hEpi_open : IsOpen Epi := by
    rw [Metric.isOpen_iff]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    set δ := (y - g x) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen x hx
    obtain ⟨r₂, hr₂_pos, hr₂_cont⟩ := Metric.continuousWithinAt_iff.mp (hcont x hx) δ hδ
    refine ⟨min (min r₁ r₂) δ, lt_min (lt_min hr₁_pos hr₂_pos) hδ, ?_⟩
    rintro ⟨x', y'⟩ hdist
    have hd1 : dist x' x < r₁ := (le_max_left _ _).trans_lt
      (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hd2 : dist x' x < r₂ := (le_max_left _ _).trans_lt
      (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hd3 : dist y' y < δ := (le_max_right _ _).trans_lt
      (hdist.trans_le (min_le_right _ _))
    have hx' : x' ∈ A₀ := hr₁_sub hd1
    have hg' : |g x' - g x| < δ := by simpa [Real.dist_eq] using hr₂_cont hx' hd2
    have hy' : |y' - y| < δ := by simpa [Real.dist_eq] using hd3
    rw [abs_lt] at hg' hy'
    exact ⟨hx', show g x' < y' by dsimp only [δ] at hg' hy'; linarith⟩
  have hnotmem : ((0 : Space n), g 0) ∉ Epi := fun h => lt_irrefl (g 0) h.2
  obtain ⟨φ, hsep⟩ := geometric_hahn_banach_point_open hEpi_conv hEpi_open hnotmem
  set α := φ (0, 1)
  have hα_pos : 0 < α := by
    have hmem : ((0 : Space n), g 0 + 1) ∈ Epi := ⟨h0, by linarith⟩
    have hlt := hsep (0, g 0 + 1) hmem
    have hdiff : ((0 : Space n), g 0 + 1) = (0, g 0) + (0, 1) := by ext <;> simp
    rw [hdiff, map_add] at hlt
    linarith
  let v₀ : Space n := fun i => -(φ (Pi.single i 1, 0)) / α
  refine ⟨v₀, fun x hx => ?_⟩
  have hφ_eq : ∀ y : ℝ, φ (x, y) = -α * dot v₀ x + α * y := by
    intro y
    have hdecomp : (x, y) = (∑ i : Fin n, x i • (Pi.single i (1 : ℝ), (0 : ℝ))) + y • ((0 : Space n), (1 : ℝ)) := by
      apply Prod.ext
      · ext j
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero, Pi.single_apply,
          mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
          Finset.sum_const_zero, mul_one, zero_add]
    rw [hdecomp, map_add, map_sum, map_smul, smul_eq_mul]
    simp_rw [map_smul, smul_eq_mul]
    have hsum : (∑ i : Fin n, x i * φ (Pi.single i 1, 0)) = -α * dot v₀ x := by
      simp only [dot, v₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hα_pos.ne']
    rw [hsum]; dsimp only [α]; ring
  have hφ0 : φ (0, g 0) = α * g 0 := by
    have h0' : ((0 : Space n), g 0) = g 0 • ((0 : Space n), (1 : ℝ)) := by ext <;> simp
    rw [h0', map_smul, smul_eq_mul]; dsimp only [α]; ring
  have hle_eps : ∀ ε : ℝ, 0 < ε → g 0 + dot v₀ x ≤ g x + ε := by
    intro ε hε
    have hlt := hsep (x, g x + ε) ⟨hx, by linarith⟩
    rw [hφ0, hφ_eq] at hlt
    have : α * (g 0 + dot v₀ x) < α * (g x + ε) := by linarith
    exact (mul_lt_mul_iff_right₀ hα_pos).mp this |>.le
  by_contra hlt
  push Not at hlt
  have := hle_eps ((g 0 + dot v₀ x - g x) / 2) (by linarith)
  linarith

/-! ### Section 4: Choosing the Affine Plane `(t, v_t)` (`eq:plane3`) -/

private def w_fun {n : ℕ} (A₀ : Set (Space n)) (g : Space n → ℝ) (t : ℝ) (v : Space n)
    (x : Space n) : ℝ :=
  A₀.indicator (fun x => max (t + dot v x - g x) 0) x

private def Phi {n : ℕ} (A₀ : Set (Space n)) (g : Space n → ℝ) (t : ℝ) (v : Space n) : ℝ :=
  ∫ x, (w_fun A₀ g t v x) ^ 2 ∂(cubeProb n)

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb]

private lemma max_sq_sub_le (a b : ℝ) :
    (max (a + b) 0) ^ 2 - (max a 0) ^ 2 ≤ 2 * max a 0 * b + b ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total (a + b) 0 with hab | hab
  · rw [max_eq_right ha, max_eq_right hab]; nlinarith [sq_nonneg b]
  · rw [max_eq_right ha, max_eq_left hab]; nlinarith
  · rw [max_eq_left ha, max_eq_right hab]; nlinarith
  · rw [max_eq_left ha, max_eq_left hab]; nlinarith

private lemma w_fun_nonneg {n : ℕ} (A₀ : Set (Space n)) (g : Space n → ℝ) (t : ℝ) (v x : Space n) :
    0 ≤ w_fun A₀ g t v x := by
  unfold w_fun
  by_cases hx : x ∈ A₀
  · rw [indicator_of_mem hx]; exact le_max_right _ _
  · rw [indicator_of_notMem hx]

private lemma w_fun_le_cube {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (t : ℝ) (v : Space n) {x : Space n} (hx : x ∈ cube n) :
    w_fun A₀ g t v x ≤ |t| + (n : ℝ) * ‖v‖ := by
  unfold w_fun
  by_cases hA : x ∈ A₀
  · rw [indicator_of_mem hA]
    exact max_le (by linarith [le_abs_self t, le_abs_self (dot v x), abs_dot_le_norm_cube v hx, hg0 x])
      (by positivity)
  · rw [indicator_of_notMem hA]; positivity

private lemma w_fun_measurable {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hA₀ : MeasurableSet A₀) (hg : Measurable g) (t : ℝ) (v : Space n) :
    Measurable (w_fun A₀ g t v) := by
  unfold w_fun
  exact (((measurable_const.add (continuous_dot v).measurable).sub hg).max measurable_const).indicator hA₀

private lemma w_fun_integrable {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hA₀ : MeasurableSet A₀) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (t : ℝ) (v : Space n) :
    Integrable (w_fun A₀ g t v) (cubeProb n) :=
  integrable_of_bound_cubeProb (w_fun_measurable hA₀ hg t v).aestronglyMeasurable
    (|t| + (n : ℝ) * ‖v‖) fun x hx => by
      rw [abs_of_nonneg (w_fun_nonneg A₀ g t v x)]
      exact w_fun_le_cube hg0 t v hx

private lemma w_fun_sq_integrable {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hA₀ : MeasurableSet A₀) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (t : ℝ) (v : Space n) :
    Integrable (fun x => (w_fun A₀ g t v x) ^ 2) (cubeProb n) :=
  integrable_of_bound_cubeProb ((w_fun_measurable hA₀ hg t v).pow_const 2).aestronglyMeasurable
    ((|t| + (n : ℝ) * ‖v‖) ^ 2) fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (w_fun_nonneg A₀ g t v x) (w_fun_le_cube hg0 t v hx) 2

private lemma w_fun_lip_cube {n : ℕ} (A₀ : Set (Space n)) (g : Space n → ℝ)
    (t₁ t₂ : ℝ) (v₁ v₂ : Space n) {x : Space n} (hx : x ∈ cube n) :
    |w_fun A₀ g t₁ v₁ x - w_fun A₀ g t₂ v₂ x| ≤ |t₁ - t₂| + (n : ℝ) * ‖v₁ - v₂‖ := by
  unfold w_fun
  by_cases hA : x ∈ A₀
  · rw [indicator_of_mem hA, indicator_of_mem hA]
    calc |max (t₁ + dot v₁ x - g x) 0 - max (t₂ + dot v₂ x - g x) 0|
        ≤ |(t₁ + dot v₁ x - g x) - (t₂ + dot v₂ x - g x)| := abs_max_zero_sub_le _ _
      _ = |(t₁ - t₂) + dot (v₁ - v₂) x| := by rw [dot_sub_left]; congr 1; ring
      _ ≤ |t₁ - t₂| + |dot (v₁ - v₂) x| := abs_add_le _ _
      _ ≤ |t₁ - t₂| + (n : ℝ) * ‖v₁ - v₂‖ := by linarith [abs_dot_le_norm_cube (v₁ - v₂) hx]
  · rw [indicator_of_notMem hA, indicator_of_notMem hA, sub_self, abs_zero]; positivity

private lemma continuous_integral_w {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hA₀ : MeasurableSet A₀) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    Continuous (fun p : ℝ × Space n => ∫ x, w_fun A₀ g p.1 p.2 x ∂(cubeProb n)) := by
  rw [Metric.continuous_iff]
  rintro ⟨t₀, v₀⟩ ε hε
  refine ⟨ε / (2 * ((n : ℝ) + 1)), by positivity, fun ⟨t, v⟩ hdist => ?_⟩
  rw [Real.dist_eq]
  haveI := cubeProb_isProbabilityMeasure n
  have hd1 : |t - t₀| < ε / (2 * ((n : ℝ) + 1)) := by
    simpa [Real.dist_eq] using (le_max_left (dist t t₀) (dist v v₀)).trans_lt hdist
  have hd2 : ‖v - v₀‖ < ε / (2 * ((n : ℝ) + 1)) := by
    simpa [dist_eq_norm] using (le_max_right (dist t t₀) (dist v v₀)).trans_lt hdist
  have hint1 := w_fun_integrable hA₀ hg hg0 t v
  have hint0 := w_fun_integrable hA₀ hg hg0 t₀ v₀
  rw [← integral_sub hint1 hint0]
  calc |∫ x, (w_fun A₀ g t v x - w_fun A₀ g t₀ v₀ x) ∂(cubeProb n)|
      ≤ ∫ x, |w_fun A₀ g t v x - w_fun A₀ g t₀ v₀ x| ∂(cubeProb n) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => w_fun A₀ g t v x - w_fun A₀ g t₀ v₀ x)
    _ ≤ ∫ _x, (|t - t₀| + (n : ℝ) * ‖v - v₀‖) ∂(cubeProb n) := by
        refine integral_mono_ae (hint1.sub hint0).abs (integrable_const _) ?_
        filter_upwards [ae_cubeProb_mem n] with x hx
        exact w_fun_lip_cube A₀ g t t₀ v v₀ hx
    _ = |t - t₀| + (n : ℝ) * ‖v - v₀‖ := by simp
    _ < (1 + (n : ℝ)) * (ε / (2 * ((n : ℝ) + 1))) := by
        have hmul : (n : ℝ) * ‖v - v₀‖ ≤ (n : ℝ) * (ε / (2 * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hd2.le (Nat.cast_nonneg n)
        nlinarith
    _ = ε / 2 := by
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]; ring
    _ < ε := by linarith

private lemma continuous_Phi {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hA₀ : MeasurableSet A₀) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    Continuous (fun p : ℝ × Space n => Phi A₀ g p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨t₀, v₀⟩ ε hε
  set M := 2 * (|t₀| + (n : ℝ) * ‖v₀‖ + ((n : ℝ) + 1)) + 1
  have hM : 0 < M := by positivity
  set δ := min 1 (ε / (2 * M * ((n : ℝ) + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ, hδ, fun ⟨t, v⟩ hdist => ?_⟩
  rw [Real.dist_eq, Phi, Phi]
  haveI := cubeProb_isProbabilityMeasure n
  have hd1 : |t - t₀| < δ := by
    simpa [Real.dist_eq] using (le_max_left (dist t t₀) (dist v v₀)).trans_lt hdist
  have hd2 : ‖v - v₀‖ < δ := by
    simpa [dist_eq_norm] using (le_max_right (dist t t₀) (dist v v₀)).trans_lt hdist
  have hd1_1 : |t - t₀| ≤ 1 := hd1.le.trans (min_le_left _ _)
  have hd2_1 : ‖v - v₀‖ ≤ 1 := hd2.le.trans (min_le_left _ _)
  have hint1 := w_fun_sq_integrable hA₀ hg hg0 t v
  have hint0 := w_fun_sq_integrable hA₀ hg hg0 t₀ v₀
  rw [← integral_sub hint1 hint0]
  have hpt : ∀ x ∈ cube n,
      |(w_fun A₀ g t v x) ^ 2 - (w_fun A₀ g t₀ v₀ x) ^ 2| ≤ M * (|t - t₀| + (n : ℝ) * ‖v - v₀‖) := by
    intro x hx
    have hdiff : (w_fun A₀ g t v x) ^ 2 - (w_fun A₀ g t₀ v₀ x) ^ 2 =
        (w_fun A₀ g t v x - w_fun A₀ g t₀ v₀ x) * (w_fun A₀ g t v x + w_fun A₀ g t₀ v₀ x) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (w_fun_nonneg _ _ _ _ _) (w_fun_nonneg _ _ _ _ _))]
    have hsum_le : w_fun A₀ g t v x + w_fun A₀ g t₀ v₀ x ≤ M := by
      have h1 := w_fun_le_cube (A₀ := A₀) hg0 t v hx
      have h0 := w_fun_le_cube (A₀ := A₀) hg0 t₀ v₀ hx
      have ht_le : |t| ≤ |t₀| + 1 := by
        have := abs_sub_abs_le_abs_sub t t₀; linarith
      have hv_le : ‖v‖ ≤ ‖v₀‖ + 1 := by
        have := norm_sub_norm_le v v₀; linarith
      dsimp only [M]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hlip := w_fun_lip_cube A₀ g t t₀ v v₀ hx
    calc |w_fun A₀ g t v x - w_fun A₀ g t₀ v₀ x| * (w_fun A₀ g t v x + w_fun A₀ g t₀ v₀ x)
        ≤ (|t - t₀| + (n : ℝ) * ‖v - v₀‖) * M :=
          mul_le_mul hlip hsum_le (add_nonneg (w_fun_nonneg _ _ _ _ _) (w_fun_nonneg _ _ _ _ _)) (by positivity)
      _ = M * (|t - t₀| + (n : ℝ) * ‖v - v₀‖) := mul_comm _ _
  calc |∫ x, ((w_fun A₀ g t v x) ^ 2 - (w_fun A₀ g t₀ v₀ x) ^ 2) ∂(cubeProb n)|
      ≤ ∫ x, |(w_fun A₀ g t v x) ^ 2 - (w_fun A₀ g t₀ v₀ x) ^ 2| ∂(cubeProb n) := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x => (w_fun A₀ g t v x) ^ 2 - (w_fun A₀ g t₀ v₀ x) ^ 2)
    _ ≤ ∫ _x, (M * (|t - t₀| + (n : ℝ) * ‖v - v₀‖)) ∂(cubeProb n) :=
        integral_mono_ae (hint1.sub hint0).abs (integrable_const _) ((ae_cubeProb_mem n).mono hpt)
    _ = M * (|t - t₀| + (n : ℝ) * ‖v - v₀‖) := by simp
    _ < M * (((n : ℝ) + 1) * δ) := by
        refine mul_lt_mul_of_pos_left ?_ hM
        have hmul : (n : ℝ) * ‖v - v₀‖ ≤ (n : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hd2.le (Nat.cast_nonneg n)
        linarith
    _ ≤ M * (((n : ℝ) + 1) * (ε / (2 * M * ((n : ℝ) + 1)))) := by
        gcongr; exact min_le_right _ _
    _ = ε / 2 := by
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hM.ne', hpos]
    _ < ε := by linarith

private lemma isCompact_sqNorm_ball {n : ℕ} (R : ℝ) (hR : 0 ≤ R) :
    IsCompact {v : Space n | sqNorm v ≤ R ^ 2} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : Continuous (sqNorm (n := n)) := by unfold sqNorm; fun_prop
    exact isClosed_le hc continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [Real.norm_eq_abs]
    have hsq : (v i) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)).trans hv
    have habs : |v i| ^ 2 ≤ R ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (v i)]

/-- `g 0 ≤ 2` when `B ≥ 4`, `E[g] = 1`, `g` convex on open `A₀`, and `g = B` off `A₀`. -/
private lemma g_zero_le_two {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ} {B : ℝ}
    (hB : 4 ≤ B) (hopen : IsOpen A₀) (hg_meas : Measurable g)
    (hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ B) (hg_conv : ConvexOn ℝ A₀ g)
    (hg_off : ∀ x, x ∉ A₀ → g x = B) (hg_mean : (∫ x, g x ∂(cubeProb n)) = 1) :
    g 0 ≤ 2 := by
  haveI := cubeProb_isProbabilityMeasure n
  have hg_int : Integrable g (cubeProb n) :=
    integrable_of_bound_cubeProb hg_meas.aestronglyMeasurable B fun x _ => by
      rw [abs_of_nonneg (hg_bd x).1]; exact (hg_bd x).2
  have hAc_le : (cubeProb n).real A₀ᶜ ≤ 1 / B := by
    have h1 : B * (cubeProb n).real A₀ᶜ ≤ ∫ x, g x ∂(cubeProb n) := by
      have hpt : ∀ x, A₀ᶜ.indicator (fun _ => B) x ≤ g x := fun x => by
        by_cases hx : x ∈ A₀ᶜ
        · rw [indicator_of_mem hx, hg_off x hx]
        · rw [indicator_of_notMem hx]; exact (hg_bd x).1
      have hmono := integral_mono ((integrable_const B).indicator hopen.measurableSet.compl) hg_int hpt
      rw [integral_indicator hopen.measurableSet.compl, setIntegral_const, smul_eq_mul, mul_comm] at hmono
      exact hmono
    rw [hg_mean] at h1
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < B)]; linarith
  let E : Set (Space n) := A₀ ∩ (fun x => -x) ⁻¹' A₀
  have hE_open : IsOpen E := hopen.inter (hopen.preimage continuous_neg)
  have hEm : MeasurableSet E := hE_open.measurableSet
  have hneg_compl : (cubeProb n).real ((fun x : Space n => -x) ⁻¹' A₀)ᶜ = (cubeProb n).real A₀ᶜ := by
    have hpre : ((fun x : Space n => -x) ⁻¹' A₀)ᶜ = (fun x : Space n => -x) ⁻¹' A₀ᶜ := rfl
    rw [Measure.real, Measure.real, hpre,
      (cubeProb_neg_preserving n).measure_preimage hopen.measurableSet.compl.nullMeasurableSet]
  have hEc_le : (cubeProb n).real Eᶜ ≤ 2 / B := by
    have hsub : Eᶜ ⊆ A₀ᶜ ∪ ((fun x : Space n => -x) ⁻¹' A₀)ᶜ := by
      intro x hx; simp only [E, mem_compl_iff, mem_inter_iff, not_and_or] at hx; exact hx
    calc (cubeProb n).real Eᶜ
        ≤ (cubeProb n).real (A₀ᶜ ∪ ((fun x : Space n => -x) ⁻¹' A₀)ᶜ) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (cubeProb n).real A₀ᶜ + (cubeProb n).real ((fun x : Space n => -x) ⁻¹' A₀)ᶜ :=
          measureReal_union_le _ _
      _ = 2 * (cubeProb n).real A₀ᶜ := by rw [hneg_compl]; ring
      _ ≤ 2 * (1 / B) := mul_le_mul_of_nonneg_left hAc_le (by norm_num)
      _ = 2 / B := by ring
  have hE_ge : 1 / 2 ≤ (cubeProb n).real E := by
    have hadd : (cubeProb n).real E + (cubeProb n).real Eᶜ = 1 := by
      have hun := measure_add_measure_compl hEm (μ := cubeProb n)
      rw [measure_univ] at hun
      have := congrArg ENNReal.toReal hun
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    have : 2 / B ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hpt : ∀ x, E.indicator (fun _ => g 0) x ≤ (1 / 2 : ℝ) * (g x + g (-x)) := by
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      have hc := hg_conv.2 hx.1 hx.2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      have h0 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by ext i; simp
      rw [h0] at hc; simp only [smul_eq_mul] at hc; linarith
    · rw [indicator_of_notMem hx]
      linarith [(hg_bd x).1, (hg_bd (-x)).1]
  have hgn_int : Integrable (fun x => g (-x)) (cubeProb n) :=
    integrable_of_bound_cubeProb (hg_meas.comp measurable_neg).aestronglyMeasurable B fun x _ => by
      rw [abs_of_nonneg (hg_bd (-x)).1]; exact (hg_bd (-x)).2
  have hsum_int : Integrable (fun x => g x + g (-x)) (cubeProb n) := hg_int.add hgn_int
  have hmono := integral_mono ((integrable_const (g 0)).indicator hEm)
    (hsum_int.const_mul (1 / 2)) hpt
  rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, integral_const_mul,
    integral_add hg_int hgn_int, integral_neg_cubeProb, hg_mean] at hmono
  have hg0_nn : 0 ≤ g 0 := (hg_bd 0).1
  nlinarith

private lemma coercivity_w {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ} {B : ℝ}
    (hopen : IsOpen A₀) (hg_meas : Measurable g) (hg0_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (cubeProb n)) (hg_mean : (∫ x, g x ∂(cubeProb n)) = 1)
    (hB_600 : (600 : ℝ) ^ 2 ≤ B) (hAc_le : (cubeProb n).real A₀ᶜ ≤ 1 / B)
    {t : ℝ} (ht : 0 ≤ t) (v : Space n) :
    (1 / 600 : ℝ) * Real.sqrt (sqNorm v) - 1 ≤ ∫ x, w_fun A₀ g t v x ∂(cubeProb n) := by
  have hB_pos : 0 < B := by linarith
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  have hpos_int : Integrable (fun x => max (dot v x) 0) (cubeProb n) :=
    integrable_of_bound_cubeProb ((continuous_dot v).max continuous_const).aestronglyMeasurable
      ((n : ℝ) * ‖v‖) fun x hx => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (abs_dot_le_norm_cube v hx)) (by positivity)
  have htail_le : (∫ x, A₀ᶜ.indicator (fun x => max (dot v x) 0) x ∂(cubeProb n)) ≤
      (1 / 600 : ℝ) * Real.sqrt (sqNorm v) := by
    have hsq_pos : Integrable (fun x => (max (dot v x) 0) ^ 2) (cubeProb n) :=
      integrable_of_bound_cubeProb (((continuous_dot v).max continuous_const).pow 2).aestronglyMeasurable
        (((n : ℝ) * ‖v‖) ^ 2) fun x hx => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (le_max_right _ _)
            (max_le ((le_abs_self _).trans (abs_dot_le_norm_cube v hx)) (by positivity)) 2
    have hind1_sq : Integrable (fun x => (A₀ᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2) (cubeProb n) := by
      have hrew : (fun x => (A₀ᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          A₀ᶜ.indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ A₀ᶜ <;> simp [hx]
      rw [hrew]; exact (integrable_const (1 : ℝ)).indicator hA₀m.compl
    have hprod_eq : (fun x => A₀ᶜ.indicator (fun _ => (1 : ℝ)) x * max (dot v x) 0) =
        A₀ᶜ.indicator (fun x => max (dot v x) 0) := by
      ext x; by_cases hx : x ∈ A₀ᶜ <;> simp [hx]
    have hcs := sq_integral_mul_le hind1_sq hsq_pos (by rw [hprod_eq]; exact hpos_int.indicator hA₀m.compl)
    rw [hprod_eq] at hcs
    have h1_val : (∫ x, (A₀ᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(cubeProb n)) = (cubeProb n).real A₀ᶜ := by
      have hrew : (fun x => (A₀ᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          A₀ᶜ.indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ A₀ᶜ <;> simp [hx]
      rw [hrew, integral_indicator hA₀m.compl, setIntegral_const, smul_eq_mul, mul_one]
    have h2_le : (∫ x, (max (dot v x) 0) ^ 2 ∂(cubeProb n)) ≤ sqNorm v := by
      have hint_sq : Integrable (fun x => (dot v x) ^ 2) (cubeProb n) :=
        integrable_of_bound_cubeProb ((continuous_dot v).pow 2).aestronglyMeasurable (((n : ℝ) * ‖v‖) ^ 2)
          fun x hx => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_norm_cube v hx) 2
      have hpt2 : ∀ x, (max (dot v x) 0) ^ 2 ≤ (dot v x) ^ 2 := fun x => by
        rcases le_total (dot v x) 0 with h | h
        · rw [max_eq_right h, zero_pow (by omega)]; exact sq_nonneg _
        · rw [max_eq_left h]
      have hm := integral_mono hsq_pos hint_sq hpt2
      rw [integral_dot_sq] at hm
      have hnn : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [h1_val] at hcs
    have hnn : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1B : 1 / B ≤ (1 / 600 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hB_pos]; nlinarith
    have hsq_le : (∫ x, A₀ᶜ.indicator (fun x => max (dot v x) 0) x ∂(cubeProb n)) ^ 2 ≤
        ((1 / 600 : ℝ) * Real.sqrt (sqNorm v)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn]
      calc (∫ x, A₀ᶜ.indicator (fun x => max (dot v x) 0) x ∂(cubeProb n)) ^ 2
          ≤ (cubeProb n).real A₀ᶜ * ∫ x, (max (dot v x) 0) ^ 2 ∂(cubeProb n) := hcs
        _ ≤ (1 / B) * sqNorm v := mul_le_mul hAc_le h2_le (integral_nonneg fun _ => sq_nonneg _)
            (by positivity)
        _ ≤ (1 / 600 : ℝ) ^ 2 * sqNorm v := mul_le_mul_of_nonneg_right h1B hnn
    have hnn_lhs : 0 ≤ ∫ x, A₀ᶜ.indicator (fun x => max (dot v x) 0) x ∂(cubeProb n) :=
      integral_nonneg fun x => by
        by_cases hx : x ∈ A₀ᶜ
        · rw [indicator_of_mem hx]; exact le_max_right _ _
        · simp [hx]
    nlinarith [Real.sqrt_nonneg (sqNorm v)]
  have hA_pos : (1 / 600 : ℝ) * Real.sqrt (sqNorm v) ≤
      ∫ x, A₀.indicator (fun x => max (dot v x) 0) x ∂(cubeProb n) := by
    have hsplit : (∫ x, A₀.indicator (fun x => max (dot v x) 0) x ∂(cubeProb n)) +
        (∫ x, A₀ᶜ.indicator (fun x => max (dot v x) 0) x ∂(cubeProb n)) =
        ∫ x, max (dot v x) 0 ∂(cubeProb n) := by
      rw [← integral_add (hpos_int.indicator hA₀m) (hpos_int.indicator hA₀m.compl)]
      congr 1; ext x; by_cases hx : x ∈ A₀ <;> simp [hx]
    linarith [integral_pos_dot_ge v]
  have hpt : ∀ x, A₀.indicator (fun x => max (dot v x) 0) x - g x ≤ w_fun A₀ g t v x := fun x => by
    unfold w_fun
    by_cases hx : x ∈ A₀
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      rcases le_total (dot v x) 0 with h | h
      · rw [max_eq_right h]; linarith [hg0_nn x, le_max_right (t + dot v x - g x) 0]
      · rw [max_eq_left h]; linarith [le_max_left (t + dot v x - g x) 0]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; linarith [hg0_nn x]
  have hint_lhs : Integrable (fun x => A₀.indicator (fun x => max (dot v x) 0) x - g x) (cubeProb n) :=
    (hpos_int.indicator hA₀m).sub hg_int
  have hmono := integral_mono hint_lhs (w_fun_integrable hA₀m hg_meas hg0_nn t v) hpt
  rw [integral_sub (hpos_int.indicator hA₀m) hg_int, hg_mean] at hmono
  linarith

private lemma Phi_zero_le {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hA₀m : MeasurableSet A₀) (hg_meas : Measurable g) (hg0_nn : ∀ x, 0 ≤ g x)
    {t : ℝ} (ht : 0 ≤ t) : Phi A₀ g t 0 ≤ t ^ 2 := by
  haveI := cubeProb_isProbabilityMeasure n
  unfold Phi
  calc ∫ x, (w_fun A₀ g t 0 x) ^ 2 ∂(cubeProb n)
      ≤ ∫ _x, t ^ 2 ∂(cubeProb n) := by
        refine integral_mono (w_fun_sq_integrable hA₀m hg_meas hg0_nn t 0) (integrable_const _) fun x => ?_
        have hw_le : w_fun A₀ g t 0 x ≤ t := by
          unfold w_fun
          by_cases hx : x ∈ A₀
          · rw [indicator_of_mem hx]
            have h0 : dot 0 x = 0 := by simp [dot]
            rw [h0, add_zero]
            exact max_le (by linarith [hg0_nn x]) ht
          · rw [indicator_of_notMem hx]; exact ht
        exact pow_le_pow_left₀ (w_fun_nonneg _ _ _ _ _) hw_le 2
    _ = t ^ 2 := by simp

private lemma minimizer_exists {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ} {B : ℝ}
    (hopen : IsOpen A₀) (hg_meas : Measurable g) (hg0_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (cubeProb n)) (hg_mean : (∫ x, g x ∂(cubeProb n)) = 1)
    (hB_600 : (600 : ℝ) ^ 2 ≤ B) (hAc_le : (cubeProb n).real A₀ᶜ ≤ 1 / B)
    {t : ℝ} (ht : g 0 < t) :
    ∃ v : Space n, ∀ u : Space n, Phi A₀ g t v ≤ Phi A₀ g t u := by
  haveI := cubeProb_isProbabilityMeasure n
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  have ht0 : 0 ≤ t := le_trans (hg0_nn 0) ht.le
  set R := 600 * (t + 2)
  have hR : 0 ≤ R := by positivity
  have hK_comp : IsCompact {v : Space n | sqNorm v ≤ R ^ 2} := isCompact_sqNorm_ball R hR
  have h0_in : (0 : Space n) ∈ {v : Space n | sqNorm v ≤ R ^ 2} := by
    change sqNorm (0 : Space n) ≤ R ^ 2
    simp only [sqNorm, Pi.zero_apply, zero_pow (by omega : 2 ≠ 0), Finset.sum_const_zero]
    exact sq_nonneg R
  have hcont_t : Continuous (fun v : Space n => Phi A₀ g t v) :=
    (continuous_Phi hA₀m hg_meas hg0_nn).comp (continuous_const.prodMk continuous_id)
  obtain ⟨v, _, hv_min⟩ := hK_comp.exists_isMinOn ⟨0, h0_in⟩ hcont_t.continuousOn
  refine ⟨v, fun u => ?_⟩
  by_cases hu : sqNorm u ≤ R ^ 2
  · exact hv_min hu
  · push Not at hu
    have hPhi_v : Phi A₀ g t v ≤ t ^ 2 := (hv_min h0_in).trans (Phi_zero_le hA₀m hg_meas hg0_nn ht0)
    have hr_gt : R < Real.sqrt (sqNorm u) := by
      rw [← Real.sqrt_sq hR]
      exact Real.sqrt_lt_sqrt (sq_nonneg R) hu
    have hw_gt : t + 1 < ∫ x, w_fun A₀ g t u x ∂(cubeProb n) := by
      have := coercivity_w hopen hg_meas hg0_nn hg_int hg_mean hB_600 hAc_le ht0 u
      dsimp only [R] at hr_gt; linarith
    have hcs := sq_integral_le_integral_sq_prob (w_fun_integrable hA₀m hg_meas hg0_nn t u)
      (w_fun_sq_integrable hA₀m hg_meas hg0_nn t u)
    change (∫ x, w_fun A₀ g t u x ∂(cubeProb n)) ^ 2 ≤ Phi A₀ g t u at hcs
    nlinarith

private lemma minimizer_unique {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hopen : IsOpen A₀) (hsub : A₀ ⊆ cube n)
    (hg_meas : Measurable g) (hg0_nn : ∀ x, 0 ≤ g x)
    (hg_cont : ContinuousOn g A₀) (h0_mem : (0 : Space n) ∈ A₀)
    {t : ℝ} (ht : g 0 < t) {v₁ v₂ : Space n}
    (hmin₁ : ∀ u, Phi A₀ g t v₁ ≤ Phi A₀ g t u) (hmin₂ : ∀ u, Phi A₀ g t v₂ ≤ Phi A₀ g t u) :
    v₁ = v₂ := by
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  let vm : Space n := (1 / 2 : ℝ) • (v₁ + v₂)
  have hpt_mid : ∀ x,
      (w_fun A₀ g t vm x) ^ 2 + (1 / 4 : ℝ) * (w_fun A₀ g t v₁ x - w_fun A₀ g t v₂ x) ^ 2 ≤
        (1 / 2 : ℝ) * (w_fun A₀ g t v₁ x) ^ 2 + (1 / 2 : ℝ) * (w_fun A₀ g t v₂ x) ^ 2 := by
    intro x
    have hconv_w : w_fun A₀ g t vm x ≤ (1 / 2 : ℝ) * w_fun A₀ g t v₁ x + (1 / 2 : ℝ) * w_fun A₀ g t v₂ x := by
      unfold w_fun
      by_cases hx : x ∈ A₀
      · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
        have hlin : t + dot vm x - g x =
            (1 / 2 : ℝ) * (t + dot v₁ x - g x) + (1 / 2 : ℝ) * (t + dot v₂ x - g x) := by
          simp only [vm, dot_smul_left, dot_add_left]; ring
        rw [hlin]
        exact max_le (by linarith [le_max_left (t + dot v₁ x - g x) 0, le_max_left (t + dot v₂ x - g x) 0])
          (by linarith [le_max_right (t + dot v₁ x - g x) 0, le_max_right (t + dot v₂ x - g x) 0])
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx]; norm_num
    have hsq : (w_fun A₀ g t vm x) ^ 2 ≤
        ((1 / 2 : ℝ) * w_fun A₀ g t v₁ x + (1 / 2 : ℝ) * w_fun A₀ g t v₂ x) ^ 2 :=
      pow_le_pow_left₀ (w_fun_nonneg _ _ _ _ _) hconv_w 2
    linarith [show ((1 / 2 : ℝ) * w_fun A₀ g t v₁ x + (1 / 2 : ℝ) * w_fun A₀ g t v₂ x) ^ 2 +
      (1 / 4 : ℝ) * (w_fun A₀ g t v₁ x - w_fun A₀ g t v₂ x) ^ 2 =
      (1 / 2 : ℝ) * (w_fun A₀ g t v₁ x) ^ 2 + (1 / 2 : ℝ) * (w_fun A₀ g t v₂ x) ^ 2 by ring]
  have hint_diff : Integrable (fun x => (w_fun A₀ g t v₁ x - w_fun A₀ g t v₂ x) ^ 2) (cubeProb n) :=
    integrable_of_bound_cubeProb
      (((w_fun_measurable hA₀m hg_meas t v₁).sub (w_fun_measurable hA₀m hg_meas t v₂)).pow_const 2).aestronglyMeasurable
      ((|t| + (n : ℝ) * ‖v₁‖ + (|t| + (n : ℝ) * ‖v₂‖)) ^ 2) fun x hx => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have habs : |w_fun A₀ g t v₁ x - w_fun A₀ g t v₂ x| ≤
            (|t| + (n : ℝ) * ‖v₁‖) + (|t| + (n : ℝ) * ‖v₂‖) := by
          calc |w_fun A₀ g t v₁ x - w_fun A₀ g t v₂ x|
              ≤ |w_fun A₀ g t v₁ x| + |w_fun A₀ g t v₂ x| := abs_sub _ _
            _ = w_fun A₀ g t v₁ x + w_fun A₀ g t v₂ x := by
                rw [abs_of_nonneg (w_fun_nonneg _ _ _ _ _), abs_of_nonneg (w_fun_nonneg _ _ _ _ _)]
            _ ≤ (|t| + (n : ℝ) * ‖v₁‖) + (|t| + (n : ℝ) * ‖v₂‖) :=
                add_le_add (w_fun_le_cube hg0_nn t v₁ hx) (w_fun_le_cube hg0_nn t v₂ hx)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hint_m := w_fun_sq_integrable hA₀m hg_meas hg0_nn t vm
  have hint_1 := w_fun_sq_integrable hA₀m hg_meas hg0_nn t v₁
  have hint_2 := w_fun_sq_integrable hA₀m hg_meas hg0_nn t v₂
  have hint_L : Integrable (fun x => (w_fun A₀ g t vm x) ^ 2 +
      (1 / 4 : ℝ) * (w_fun A₀ g t v₁ x - w_fun A₀ g t v₂ x) ^ 2) (cubeProb n) :=
    hint_m.add (hint_diff.const_mul (1 / 4))
  have hint_R : Integrable (fun x => (1 / 2 : ℝ) * (w_fun A₀ g t v₁ x) ^ 2 +
      (1 / 2 : ℝ) * (w_fun A₀ g t v₂ x) ^ 2) (cubeProb n) :=
    (hint_1.const_mul (1 / 2)).add (hint_2.const_mul (1 / 2))
  have hmono := integral_mono hint_L hint_R hpt_mid
  rw [integral_add hint_m (hint_diff.const_mul (1 / 4)), integral_const_mul,
    integral_add (hint_1.const_mul (1 / 2)) (hint_2.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul] at hmono
  have hdiff_zero : (∫ x, (w_fun A₀ g t v₁ x - w_fun A₀ g t v₂ x) ^ 2 ∂(cubeProb n)) = 0 := by
    have h1 : Phi A₀ g t v₁ ≤ Phi A₀ g t vm := hmin₁ vm
    have h2 : Phi A₀ g t v₂ ≤ Phi A₀ g t vm := hmin₂ vm
    have hnn : 0 ≤ ∫ x, (w_fun A₀ g t v₁ x - w_fun A₀ g t v₂ x) ^ 2 ∂(cubeProb n) :=
      integral_nonneg fun _ => sq_nonneg _
    unfold Phi at h1 h2; linarith
  have hopen_pos_one : ∀ v : Space n, IsOpen (A₀ ∩ {x | 0 < t + dot v x - g x}) := fun v => by
    rw [Metric.isOpen_iff]
    intro x hx
    have hx1 : x ∈ A₀ := hx.1
    have hx2 : 0 < t + dot v x - g x := hx.2
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen x hx1
    have hc1 : ContinuousAt (fun y => t + dot v y - g y) x :=
      ((continuous_const.add (continuous_dot v)).continuousAt).sub
        (hg_cont.continuousAt (hopen.mem_nhds hx1))
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hc1 ((t + dot v x - g x) / 2) (by linarith)
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun y hy => ?_⟩
    have hy1 : y ∈ Metric.ball x r₁ := (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)
    have hy2 : dist y x < r₂ := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    refine ⟨hr₁_sub hy1, ?_⟩
    have hlt := hr₂ hy2
    rw [Real.dist_eq, abs_lt] at hlt
    change 0 < t + dot v y - g y
    linarith
  have hopen_act : IsOpen {x : Space n | x ∈ A₀ ∧ 0 < t + dot v₁ x - g x ∧ 0 < t + dot v₂ x - g x} := by
    have hset : {x : Space n | x ∈ A₀ ∧ 0 < t + dot v₁ x - g x ∧ 0 < t + dot v₂ x - g x} =
        (A₀ ∩ {x | 0 < t + dot v₁ x - g x}) ∩ (A₀ ∩ {x | 0 < t + dot v₂ x - g x}) := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hset]
    exact (hopen_pos_one v₁).inter (hopen_pos_one v₂)
  have h0_act : (0 : Space n) ∈ {x | x ∈ A₀ ∧ 0 < t + dot v₁ x - g x ∧ 0 < t + dot v₂ x - g x} := by
    refine ⟨h0_mem, ?_, ?_⟩ <;> simp [dot_zero_right, ht]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_act 0 h0_act
  by_contra hne
  have hsq_pos : 0 < sqNorm (v₁ - v₂) := by
    have hnn : 0 ≤ sqNorm (v₁ - v₂) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hne ?_)
    ext i
    have hle : (v₁ i - v₂ i) ^ 2 ≤ sqNorm (v₁ - v₂) :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v₁ j - v₂ j)) (Finset.mem_univ i)
    have : (v₁ i - v₂ i) ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  set x₀ : Space n := (r / (2 * (‖v₁ - v₂‖ + 1))) • (v₁ - v₂)
  have hx₀_ball : x₀ ∈ Metric.ball (0 : Space n) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr_pos (by positivity))]
    have hlt : ‖v₁ - v₂‖ / (‖v₁ - v₂‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc r / (2 * (‖v₁ - v₂‖ + 1)) * ‖v₁ - v₂‖ = (r / 2) * (‖v₁ - v₂‖ / (‖v₁ - v₂‖ + 1)) := by
          field_simp
      _ < (r / 2) * 1 := mul_lt_mul_of_pos_left hlt (by linarith)
      _ < r := by linarith
  have hval_pos : 0 < (dot (v₁ - v₂) x₀) ^ 2 := by
    have hdot : dot (v₁ - v₂) x₀ = (r / (2 * (‖v₁ - v₂‖ + 1))) * sqNorm (v₁ - v₂) := by
      simp only [x₀, dot_smul_right, dot_self]
    rw [hdot]; positivity
  set c := (dot (v₁ - v₂) x₀) ^ 2 / 2
  have hc_pos : 0 < c := by positivity
  have hopen_pos : IsOpen (Metric.ball (0 : Space n) r ∩ {x | c < (dot (v₁ - v₂) x) ^ 2}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const ((continuous_dot (v₁ - v₂)).pow 2))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen_pos x₀
    ⟨hx₀_ball, show c < (dot (v₁ - v₂) x₀) ^ 2 by dsimp only [c]; linarith⟩
  have hball_sub_cube : Metric.ball x₀ ρ ⊆ cube n := fun x hx => hsub (hr_sub (hρ_sub hx).1).1
  have hball_prob_pos : 0 < (cubeProb n).real (Metric.ball x₀ ρ) := by
    rw [cubeProb_real_eq_volFrac hball_sub_cube, volFrac, vol, Measure.real]
    have hvol_pos : 0 < volume (Metric.ball x₀ ρ) := Metric.measure_ball_pos volume x₀ hρ_pos
    have hvol_fin : volume (Metric.ball x₀ ρ) ≠ ∞ :=
      ne_of_lt ((measure_mono hball_sub_cube).trans_lt (Witnesses.cube_symmBody n).compact.measure_lt_top)
    exact div_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_fin) (by positivity)
  have hpt_lo : ∀ x, (Metric.ball x₀ ρ).indicator (fun _ => c) x ≤
      (w_fun A₀ g t v₁ x - w_fun A₀ g t v₂ x) ^ 2 := fun x => by
    by_cases hx : x ∈ Metric.ball x₀ ρ
    · rw [indicator_of_mem hx]
      have hact := hr_sub (hρ_sub hx).1
      have hw1 : w_fun A₀ g t v₁ x = t + dot v₁ x - g x := by
        unfold w_fun; rw [indicator_of_mem hact.1, max_eq_left hact.2.1.le]
      have hw2 : w_fun A₀ g t v₂ x = t + dot v₂ x - g x := by
        unfold w_fun; rw [indicator_of_mem hact.1, max_eq_left hact.2.2.le]
      rw [hw1, hw2]
      have hrew : (t + dot v₁ x - g x) - (t + dot v₂ x - g x) = dot (v₁ - v₂) x := by
        rw [dot_sub_left]; ring
      rw [hrew]; exact (hρ_sub hx).2.le
    · rw [indicator_of_notMem hx]; exact sq_nonneg _
  have hmono_lo := integral_mono ((integrable_const c).indicator Metric.isOpen_ball.measurableSet)
    hint_diff hpt_lo
  rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, hdiff_zero] at hmono_lo
  nlinarith

private lemma minimizer_foc {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hA₀m : MeasurableSet A₀) (hg_meas : Measurable g) (hg0_nn : ∀ x, 0 ≤ g x)
    {t : ℝ} {v : Space n} (hmin : ∀ u, Phi A₀ g t v ≤ Phi A₀ g t u) (i : Fin n) :
    (∫ x, x i * w_fun A₀ g t v x ∂(cubeProb n)) = 0 := by
  haveI := cubeProb_isProbabilityMeasure n
  set I := ∫ x, x i * w_fun A₀ g t v x ∂(cubeProb n)
  have hquad : ∀ h : ℝ, 0 ≤ 2 * h * I + h ^ 2 := by
    intro h
    let u : Space n := v + h • Pi.single i (1 : ℝ)
    have hdot_u : ∀ x : Space n, dot u x = dot v x + h * x i := fun x => by
      dsimp only [u]
      rw [dot_add_left, dot_smul_left]
      simp only [dot, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have hpt : ∀ x ∈ cube n,
        (w_fun A₀ g t u x) ^ 2 - (w_fun A₀ g t v x) ^ 2 ≤
          2 * h * (x i * w_fun A₀ g t v x) + h ^ 2 := by
      intro x hx
      unfold w_fun
      by_cases hA : x ∈ A₀
      · rw [indicator_of_mem hA, indicator_of_mem hA, hdot_u x]
        have hrew : t + (dot v x + h * x i) - g x = (t + dot v x - g x) + h * x i := by ring
        rw [hrew]
        have hstep := max_sq_sub_le (t + dot v x - g x) (h * x i)
        have hxi : (x i) ^ 2 ≤ 1 := by
          have := (Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i); nlinarith [this.1, this.2]
        have hhb : (h * x i) ^ 2 ≤ h ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg h]
        linarith
      · rw [indicator_of_notMem hA, indicator_of_notMem hA]; nlinarith [sq_nonneg h]
    have hint_xw : Integrable (fun x => x i * w_fun A₀ g t v x) (cubeProb n) :=
      integrable_of_bound_cubeProb
        ((continuous_apply i).aestronglyMeasurable.mul (w_fun_measurable hA₀m hg_meas t v).aestronglyMeasurable)
        (|t| + (n : ℝ) * ‖v‖) fun x hx => by
          rw [abs_mul, abs_of_nonneg (w_fun_nonneg _ _ _ _ _)]
          have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
          nlinarith [w_fun_le_cube (A₀ := A₀) hg0_nn t v hx, w_fun_nonneg A₀ g t v x]
    have h1 := w_fun_sq_integrable hA₀m hg_meas hg0_nn t u
    have h2 := w_fun_sq_integrable hA₀m hg_meas hg0_nn t v
    have hint_L : Integrable (fun x => (w_fun A₀ g t u x) ^ 2 - (w_fun A₀ g t v x) ^ 2) (cubeProb n) :=
      h1.sub h2
    have hint_R : Integrable (fun x => 2 * h * (x i * w_fun A₀ g t v x) + h ^ 2) (cubeProb n) :=
      (hint_xw.const_mul (2 * h)).add (integrable_const (h ^ 2))
    have hmono := integral_mono_ae hint_L hint_R ((ae_cubeProb_mem n).mono hpt)
    rw [integral_sub h1 h2, integral_add (hint_xw.const_mul (2 * h)) (integrable_const (h ^ 2)),
      integral_const_mul] at hmono
    simp only [integral_const, probReal_univ, one_smul] at hmono
    have hmin_u : 0 ≤ Phi A₀ g t u - Phi A₀ g t v := sub_nonneg.mpr (hmin u)
    unfold Phi at hmin_u
    dsimp only [I]; linarith
  have hneg := hquad (-I)
  nlinarith

private lemma minimizer_continuousOn {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ} {B : ℝ}
    (hopen : IsOpen A₀) (hsub : A₀ ⊆ cube n)
    (hg_meas : Measurable g) (hg0_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (cubeProb n)) (hg_mean : (∫ x, g x ∂(cubeProb n)) = 1)
    (hg_cont : ContinuousOn g A₀) (h0_mem : (0 : Space n) ∈ A₀)
    (hB_600 : (600 : ℝ) ^ 2 ≤ B) (hAc_le : (cubeProb n).real A₀ᶜ ≤ 1 / B)
    (v_min : ℝ → Space n)
    (hv_min_spec : ∀ t : ℝ, g 0 < t → ∀ u : Space n, Phi A₀ g t (v_min t) ≤ Phi A₀ g t u) :
    ContinuousOn v_min (Ioi (g 0)) := by
  haveI := cubeProb_isProbabilityMeasure n
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  intro t₀ ht₀
  have ht₀_gt : g 0 < t₀ := ht₀
  have hnhds : Ioi (g 0) ∈ 𝓝 t₀ := isOpen_Ioi.mem_nhds ht₀_gt
  rw [continuousWithinAt_iff_continuousAt hnhds, Metric.continuousAt_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex_seq : ∀ k : ℕ, ∃ t : ℝ, dist t t₀ < min ((t₀ - g 0) / 2) (min 1 (1 / ((k : ℝ) + 1))) ∧
      ε ≤ dist (v_min t) (v_min t₀) := fun k =>
    hbad (min ((t₀ - g 0) / 2) (min 1 (1 / ((k : ℝ) + 1))))
      (lt_min (by linarith) (lt_min one_pos (by positivity)))
  choose tk htk_dist htk_far using hex_seq
  have htk_gt : ∀ k, g 0 < tk k := fun k => by
    have h1 : |tk k - t₀| < (t₀ - g 0) / 2 := by
      simpa [Real.dist_eq] using (htk_dist k).trans_le (min_le_left _ _)
    rw [abs_lt] at h1; linarith
  have htk_le : ∀ k, tk k ≤ t₀ + 1 := fun k => by
    have h1 : |tk k - t₀| < 1 := by
      simpa [Real.dist_eq] using (htk_dist k).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [abs_lt] at h1; linarith
  have htk_tend : Tendsto tk atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine ⟨N, fun k hk => ?_⟩
    have h1 : dist (tk k) t₀ < 1 / ((k : ℝ) + 1) :=
      (htk_dist k).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : 1 / ((k : ℝ) + 1) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have h1η : 1 < η * ((k : ℝ) + 1) := by
        have := (div_lt_iff₀ hη).mp hN
        nlinarith
      linarith
    exact h1.trans h2
  have hball_mem : ∀ k, v_min (tk k) ∈ {v : Space n | sqNorm v ≤ (600 * (t₀ + 2)) ^ 2} := fun k => by
    have htk0 : 0 ≤ tk k := le_trans (hg0_nn 0) (htk_gt k).le
    have hphi := (hv_min_spec (tk k) (htk_gt k) 0).trans (Phi_zero_le hA₀m hg_meas hg0_nn htk0)
    have hcs := sq_integral_le_integral_sq_prob (w_fun_integrable hA₀m hg_meas hg0_nn (tk k) (v_min (tk k)))
      (w_fun_sq_integrable hA₀m hg_meas hg0_nn (tk k) (v_min (tk k)))
    change (∫ x, w_fun A₀ g (tk k) (v_min (tk k)) x ∂(cubeProb n)) ^ 2 ≤ Phi A₀ g (tk k) (v_min (tk k)) at hcs
    have hw_le : (∫ x, w_fun A₀ g (tk k) (v_min (tk k)) x ∂(cubeProb n)) ≤ tk k := by
      have hnn : 0 ≤ ∫ x, w_fun A₀ g (tk k) (v_min (tk k)) x ∂(cubeProb n) :=
        integral_nonneg fun x => w_fun_nonneg _ _ _ _ x
      nlinarith
    have hr_le : Real.sqrt (sqNorm (v_min (tk k))) ≤ 600 * (t₀ + 2) := by
      have := coercivity_w hopen hg_meas hg0_nn hg_int hg_mean hB_600 hAc_le htk0 (v_min (tk k))
      linarith [htk_le k]
    have hnn : 0 ≤ sqNorm (v_min (tk k)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change sqNorm (v_min (tk k)) ≤ (600 * (t₀ + 2)) ^ 2
    rw [← Real.sq_sqrt hnn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_le 2
  have hK_comp := isCompact_sqNorm_ball (n := n) (600 * (t₀ + 2)) (by linarith [hg0_nn 0])
  obtain ⟨vstar, _, φ, hφ_mono, hv_tend⟩ := hK_comp.tendsto_subseq hball_mem
  have hmin_vstar : ∀ u : Space n, Phi A₀ g t₀ vstar ≤ Phi A₀ g t₀ u := by
    intro u
    let F : ℝ × Space n → ℝ := fun p => Phi A₀ g p.1 p.2
    have hF_cont : Continuous F := continuous_Phi hA₀m hg_meas hg0_nn
    have htk_sub : Tendsto (tk ∘ φ) atTop (𝓝 t₀) := htk_tend.comp hφ_mono.tendsto_atTop
    have h1 : Tendsto (fun k => F (tk (φ k), v_min (tk (φ k)))) atTop (𝓝 (F (t₀, vstar))) :=
      (hF_cont.tendsto (t₀, vstar)).comp (htk_sub.prodMk_nhds hv_tend)
    have h2 : Tendsto (fun k => F (tk (φ k), u)) atTop (𝓝 (F (t₀, u))) :=
      (hF_cont.tendsto (t₀, u)).comp (htk_sub.prodMk_nhds tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => hv_min_spec (tk (φ k)) (htk_gt (φ k)) u)
  have heq : vstar = v_min t₀ :=
    minimizer_unique hopen hsub hg_meas hg0_nn hg_cont h0_mem ht₀_gt hmin_vstar (hv_min_spec t₀ ht₀_gt)
  rw [heq] at hv_tend
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hv_tend) ε hε
  have hK' : dist (v_min (tk (φ K))) (v_min t₀) < ε := hK K le_rfl
  linarith [htk_far (φ K)]

private lemma prob_pos_continuousOn {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    (hopen : IsOpen A₀) (hconv : Convex ℝ A₀)
    (hg_meas : Measurable g) (hg_conv : ConvexOn ℝ A₀ g) (h0_mem : (0 : Space n) ∈ A₀)
    (v_min : ℝ → Space n) (hv_cont : ContinuousOn v_min (Ioi (g 0))) :
    ContinuousOn (fun t => (cubeProb n).real {x | 0 < w_fun A₀ g t (v_min t) x}) (Ioi (g 0)) := by
  haveI := cubeProb_isProbabilityMeasure n
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  intro t₀ ht₀
  have ht₀_gt : g 0 < t₀ := ht₀
  have hnhds : Ioi (g 0) ∈ 𝓝 t₀ := isOpen_Ioi.mem_nhds ht₀_gt
  rw [continuousWithinAt_iff_continuousAt hnhds, ContinuousAt, tendsto_iff_seq_tendsto]
  intro tk htk_tend
  let S₀ : Set (Space n) := {x ∈ A₀ | g x - dot (v_min t₀) x < t₀}
  have hS₀_conv : Convex ℝ S₀ := by
    intro x hx y hy a b ha hb hab
    refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
    have hlin : dot (v_min t₀) (a • x + b • y) = a * dot (v_min t₀) x + b * dot (v_min t₀) y := by
      rw [dot_add_right, dot_smul_right, dot_smul_right]
    have hcg := hg_conv.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hcg
    have hx2 : g x - dot (v_min t₀) x < t₀ := hx.2
    have hy2 : g y - dot (v_min t₀) y < t₀ := hy.2
    rw [hlin]
    have hlt := convex_combo_lt ha hb hab hx2 hy2
    linarith
  let L₀ : Set (Space n) := {x ∈ A₀ | g x - dot (v_min t₀) x = t₀}
  have hL₀_sub_front : L₀ ⊆ frontier S₀ := by
    intro x hx
    refine ⟨?_, fun hmem => lt_irrefl (g x - dot (v_min t₀) x) ((interior_subset hmem).2.trans_eq hx.2.symm)⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    set θ := min (1 / 2 : ℝ) (ε / (2 * (‖x‖ + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - θ) • x, ?_, ?_⟩
    · have hy_comb : (1 - θ) • x = (1 - θ) • x + θ • (0 : Space n) := by simp
      refine ⟨by rw [hy_comb]; exact hconv hx.1 h0_mem (by linarith) hθ_pos.le (by ring), ?_⟩
      have hcg := hg_conv.2 hx.1 h0_mem (by linarith : 0 ≤ 1 - θ) hθ_pos.le (by ring)
      rw [← hy_comb] at hcg; simp only [smul_eq_mul] at hcg
      rw [dot_smul_right]
      have hx2 : g x - dot (v_min t₀) x = t₀ := hx.2
      nlinarith [ht₀_gt]
    · rw [dist_eq_norm]
      have hsub_eq : x - (1 - θ) • x = θ • x := by ext i; simp; ring
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
      have hle1 : θ ≤ ε / (2 * (‖x‖ + 1)) := min_le_right _ _
      have hlt2 : ‖x‖ / (‖x‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      calc θ * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg x)
        _ = (ε / 2) * (‖x‖ / (‖x‖ + 1)) := by field_simp
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt2 (by linarith)
        _ < ε := by linarith
  have hL₀_null : cubeProb n L₀ = 0 :=
    cubeProb_null_of_volume_null (measure_mono_null hL₀_sub_front (hS₀_conv.addHaar_frontier volume))
  have hmeas_pos : ∀ t : ℝ, MeasurableSet {x | 0 < w_fun A₀ g t (v_min t) x} := fun t =>
    measurableSet_lt measurable_const (w_fun_measurable hA₀m hg_meas t (v_min t))
  have hprob_eq_int : ∀ t : ℝ,
      (cubeProb n).real {x | 0 < w_fun A₀ g t (v_min t) x} =
        ∫ x, ({x | 0 < w_fun A₀ g t (v_min t) x}).indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n) := fun t => by
    rw [integral_indicator (hmeas_pos t), setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hprob_eq_int]
  have hv_tend : Tendsto (fun k => v_min (tk k)) atTop (𝓝 (v_min t₀)) :=
    (hv_cont.continuousAt hnhds).tendsto.comp htk_tend
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => (measurable_const.indicator (hmeas_pos (tk k))).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun k => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ {x | 0 < w_fun A₀ g (tk k) (v_min (tk k)) x} <;> simp [hx]) ?_
  have hae : ∀ᵐ x ∂(cubeProb n), x ∉ L₀ := by
    rw [ae_iff]; simpa using hL₀_null
  filter_upwards [hae] with x hxL
  by_cases hxA : x ∈ A₀
  · have hne : g x - dot (v_min t₀) x ≠ t₀ := fun heq => hxL ⟨hxA, heq⟩
    have hval_tend : Tendsto (fun k => tk k + dot (v_min (tk k)) x - g x) atTop
        (𝓝 (t₀ + dot (v_min t₀) x - g x)) := by
      have hdot_cont : Continuous (fun v : Space n => dot v x) := by unfold dot; fun_prop
      exact (htk_tend.add ((hdot_cont.tendsto _).comp hv_tend)).sub tendsto_const_nhds
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos0 : x ∈ {y | 0 < w_fun A₀ g t₀ (v_min t₀) y} := by
        change 0 < w_fun A₀ g t₀ (v_min t₀) x
        unfold w_fun; rw [indicator_of_mem hxA]; exact lt_max_of_lt_left (by linarith)
      rw [indicator_of_mem hpos0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hval_tend.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < t₀ + dot (v_min t₀) x - g x))]
        with k hk
      have hposk : x ∈ {y | 0 < w_fun A₀ g (tk k) (v_min (tk k)) y} := by
        change 0 < w_fun A₀ g (tk k) (v_min (tk k)) x
        unfold w_fun; rw [indicator_of_mem hxA]; exact lt_max_of_lt_left hk
      exact (indicator_of_mem hposk (fun _ => (1 : ℝ))).symm
    · have hneg0 : x ∉ {y | 0 < w_fun A₀ g t₀ (v_min t₀) y} := by
        change ¬ (0 < w_fun A₀ g t₀ (v_min t₀) x)
        unfold w_fun; rw [indicator_of_mem hxA, max_eq_right (by linarith)]; exact lt_irrefl 0
      rw [indicator_of_notMem hneg0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hval_tend.eventually (gt_mem_nhds (by linarith : t₀ + dot (v_min t₀) x - g x < 0))]
        with k hk
      have hnegk : x ∉ {y | 0 < w_fun A₀ g (tk k) (v_min (tk k)) y} := by
        change ¬ (0 < w_fun A₀ g (tk k) (v_min (tk k)) x)
        unfold w_fun; rw [indicator_of_mem hxA, max_eq_right hk.le]; exact lt_irrefl 0
      exact (indicator_of_notMem hnegk _).symm
  · have h0 : ∀ t, x ∉ {y | 0 < w_fun A₀ g t (v_min t) y} := fun t => by
      change ¬ (0 < w_fun A₀ g t (v_min t) x)
      unfold w_fun; rw [indicator_of_notMem hxA]; exact lt_irrefl 0
    have hrew : (fun k => ({y | 0 < w_fun A₀ g (tk k) (v_min (tk k)) y}).indicator (fun _ => (1 : ℝ)) x) =
        fun _ => (0 : ℝ) := by ext k; exact indicator_of_notMem (h0 (tk k)) _
    rw [hrew, indicator_of_notMem (h0 t₀)]
    exact tendsto_const_nhds

/-- Step 1 (`eq:plane3`): Choosing `(t, v)` with `E[w] ≥ 1/B`, `P(w > 0) ≥ 1 - δ`,
at least one equality, `E[X_i w] = 0`, and `sqNorm v ≤ (600 * (t_* + 1))^2`. -/
private lemma choose_affine_plane {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ} {B δ : ℝ}
    (hopen : IsOpen A₀) (hconv : Convex ℝ A₀) (hsub : A₀ ⊆ cube n)
    (hg_meas : Measurable g) (hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ B)
    (hg_conv : ConvexOn ℝ A₀ g) (hg_off : ∀ x, x ∉ A₀ → g x = B)
    (hg_mean : (∫ x, g x ∂(cubeProb n)) = 1)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (hB_ge : max ((600 : ℝ) ^ 2) (max (16 / δ) ((2400 * (max (4 / δ) 10 + 1) / δ) ^ 2)) ≤ B) :
    let t_star := max (4 / δ) 10
    ∃ (t : ℝ) (v : Space n),
      g 0 < t ∧ t ≤ t_star ∧ sqNorm v ≤ (600 * (t_star + 1)) ^ 2 ∧
      (∀ i : Fin n, (∫ x, x i * w_fun A₀ g t v x ∂(cubeProb n)) = 0) ∧
      1 / B ≤ (∫ x, w_fun A₀ g t v x ∂(cubeProb n)) ∧
      1 - δ ≤ (cubeProb n).real {x | 0 < w_fun A₀ g t v x} ∧
      ((∫ x, w_fun A₀ g t v x ∂(cubeProb n)) = 1 / B ∨
        (cubeProb n).real {x | 0 < w_fun A₀ g t v x} = 1 - δ) := by
  intro t_star
  haveI := cubeProb_isProbabilityMeasure n
  have hB_600 : (600 : ℝ) ^ 2 ≤ B := le_trans (le_max_left _ _) hB_ge
  have hB_16δ : 16 / δ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_ge
  have hB_big : (2400 * (t_star + 1) / δ) ^ 2 ≤ B :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_ge
  have hB_pos : 0 < B := by linarith
  have hB_ge4 : 4 ≤ B := by linarith
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  have hg0_nn : ∀ x, 0 ≤ g x := fun x => (hg_bd x).1
  have hg_int : Integrable g (cubeProb n) :=
    integrable_of_bound_cubeProb hg_meas.aestronglyMeasurable B fun x _ => by
      rw [abs_of_nonneg (hg_bd x).1]; exact (hg_bd x).2
  have hAc_le : (cubeProb n).real A₀ᶜ ≤ 1 / B := by
    have hpt : ∀ x, A₀ᶜ.indicator (fun _ => B) x ≤ g x := fun x => by
      by_cases hx : x ∈ A₀ᶜ
      · rw [indicator_of_mem hx, hg_off x hx]
      · rw [indicator_of_notMem hx]; exact (hg_bd x).1
    have hmono := integral_mono ((integrable_const B).indicator hA₀m.compl) hg_int hpt
    rw [integral_indicator hA₀m.compl, setIntegral_const, smul_eq_mul, mul_comm, hg_mean] at hmono
    rw [le_div_iff₀ hB_pos]; linarith
  have hA₀_ge : 1 - 1 / B ≤ (cubeProb n).real A₀ := by
    have hun := measure_add_measure_compl hA₀m (μ := cubeProb n)
    rw [measure_univ] at hun
    have hadd := congrArg ENNReal.toReal hun
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hadd
    change (cubeProb n).real A₀ + (cubeProb n).real A₀ᶜ = 1 at hadd
    linarith
  have h0_mem : (0 : Space n) ∈ A₀ := by
    apply zero_mem_of_prob_gt_half hopen hconv
    have : 1 / B < 1 / 2 := by rw [div_lt_div_iff₀ hB_pos (by norm_num)]; linarith
    linarith
  have hg0_le2 : g 0 ≤ 2 := g_zero_le_two hB_ge4 hopen hg_meas hg_bd hg_conv hg_off hg_mean
  have hg_cont : ContinuousOn g A₀ := convexOn_open_continuousOn hopen hg_conv hB_pos fun x _ => hg_bd x
  obtain ⟨v₀, hv₀⟩ := convexOn_open_supporting_linear hopen hg_conv hg_cont h0_mem
  have hex_min : ∀ t : ℝ, g 0 < t → ∃ v : Space n, ∀ u : Space n, Phi A₀ g t v ≤ Phi A₀ g t u :=
    fun t ht => minimizer_exists hopen hg_meas hg0_nn hg_int hg_mean hB_600 hAc_le ht
  let v_min : ℝ → Space n := fun t => if h : g 0 < t then (hex_min t h).choose else 0
  have hv_min_spec : ∀ t : ℝ, g 0 < t → ∀ u : Space n, Phi A₀ g t (v_min t) ≤ Phi A₀ g t u := by
    intro t ht; simp only [v_min, dif_pos ht]; exact (hex_min t ht).choose_spec
  have hnorm_of_min : ∀ t : ℝ, g 0 < t → sqNorm (v_min t) ≤ (600 * (t + 1)) ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (hg0_nn 0) ht.le
    have hphi := (hv_min_spec t ht 0).trans (Phi_zero_le hA₀m hg_meas hg0_nn ht0)
    have hcs := sq_integral_le_integral_sq_prob (w_fun_integrable hA₀m hg_meas hg0_nn t (v_min t))
      (w_fun_sq_integrable hA₀m hg_meas hg0_nn t (v_min t))
    change (∫ x, w_fun A₀ g t (v_min t) x ∂(cubeProb n)) ^ 2 ≤ Phi A₀ g t (v_min t) at hcs
    have hw_le : (∫ x, w_fun A₀ g t (v_min t) x ∂(cubeProb n)) ≤ t := by
      have hnn : 0 ≤ ∫ x, w_fun A₀ g t (v_min t) x ∂(cubeProb n) :=
        integral_nonneg fun x => w_fun_nonneg _ _ _ _ x
      nlinarith
    have hr_le : Real.sqrt (sqNorm (v_min t)) ≤ 600 * (t + 1) := by
      linarith [coercivity_w hopen hg_meas hg0_nn hg_int hg_mean hB_600 hAc_le ht0 (v_min t)]
    have hnn : 0 ≤ sqNorm (v_min t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sq_sqrt hnn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_le 2
  have hv_cont : ContinuousOn v_min (Ioi (g 0)) :=
    minimizer_continuousOn hopen hsub hg_meas hg0_nn hg_int hg_mean hg_cont h0_mem hB_600 hAc_le
      v_min hv_min_spec
  have hprob_cont : ContinuousOn (fun t => (cubeProb n).real {x | 0 < w_fun A₀ g t (v_min t) x}) (Ioi (g 0)) :=
    prob_pos_continuousOn hopen hconv hg_meas hg_conv h0_mem v_min hv_cont
  -- Lower endpoint t_min = g 0 + 1 / (2 * B): E[w_{t_min}] < 1 / B
  set t_min := g 0 + 1 / (2 * B)
  have ht_min_gt : g 0 < t_min := by dsimp only [t_min]; linarith [div_pos one_pos (by linarith : 0 < 2 * B)]
  have ht_min_le : t_min ≤ t_star := by
    have h1 : 10 ≤ t_star := le_max_right _ _
    have h2 : 1 / (2 * B) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    dsimp only [t_min]; linarith
  have hEw_min : (∫ x, w_fun A₀ g t_min (v_min t_min) x ∂(cubeProb n)) < 1 / B := by
    have hPhi_v0 : Phi A₀ g t_min v₀ ≤ (t_min - g 0) ^ 2 := by
      unfold Phi
      calc ∫ x, (w_fun A₀ g t_min v₀ x) ^ 2 ∂(cubeProb n)
          ≤ ∫ _x, (t_min - g 0) ^ 2 ∂(cubeProb n) := by
            refine integral_mono (w_fun_sq_integrable hA₀m hg_meas hg0_nn t_min v₀) (integrable_const _) fun x => ?_
            have hw_le : w_fun A₀ g t_min v₀ x ≤ t_min - g 0 := by
              unfold w_fun
              by_cases hx : x ∈ A₀
              · rw [indicator_of_mem hx]
                exact max_le (by linarith [hv₀ x hx]) (by linarith)
              · rw [indicator_of_notMem hx]; linarith
            exact pow_le_pow_left₀ (w_fun_nonneg _ _ _ _ _) hw_le 2
        _ = (t_min - g 0) ^ 2 := by simp
    have hPhi_le := (hv_min_spec t_min ht_min_gt v₀).trans hPhi_v0
    have hcs := sq_integral_le_integral_sq_prob (w_fun_integrable hA₀m hg_meas hg0_nn t_min (v_min t_min))
      (w_fun_sq_integrable hA₀m hg_meas hg0_nn t_min (v_min t_min))
    change (∫ x, w_fun A₀ g t_min (v_min t_min) x ∂(cubeProb n)) ^ 2 ≤ Phi A₀ g t_min (v_min t_min) at hcs
    have hnn : 0 ≤ ∫ x, w_fun A₀ g t_min (v_min t_min) x ∂(cubeProb n) :=
      integral_nonneg fun x => w_fun_nonneg _ _ _ _ x
    have hle : (∫ x, w_fun A₀ g t_min (v_min t_min) x ∂(cubeProb n)) ≤ t_min - g 0 := by nlinarith
    have hlt : t_min - g 0 < 1 / B := by
      dsimp only [t_min]; rw [add_sub_cancel_left]
      have : 1 / (2 * B) = (1 / B) / 2 := by ring
      linarith [div_pos one_pos hB_pos]
    linarith
  -- Upper endpoint t_star: both excesses are strictly positive
  have ht_star_gt : g 0 < t_star := by
    have : 10 ≤ t_star := le_max_right _ _
    linarith
  have ht_star_pos : 0 < t_star := lt_of_le_of_lt (hg0_nn 0) ht_star_gt
  have hv_star_sq : sqNorm (v_min t_star) ≤ (600 * (t_star + 1)) ^ 2 := hnorm_of_min t_star ht_star_gt
  have hEw_star : t_star - 3 / 2 ≤ ∫ x, w_fun A₀ g t_star (v_min t_star) x ∂(cubeProb n) := by
    set v := v_min t_star
    have hdot_int : Integrable (dot v) (cubeProb n) :=
      integrable_of_bound_cubeProb (continuous_dot v).aestronglyMeasurable ((n : ℝ) * ‖v‖)
        fun x hx => abs_dot_le_norm_cube v hx
    have hpt : ∀ x, A₀.indicator (fun x => t_star + dot v x - g x) x ≤ w_fun A₀ g t_star v x := fun x => by
      unfold w_fun
      by_cases hx : x ∈ A₀
      · rw [indicator_of_mem hx, indicator_of_mem hx]; exact le_max_left _ _
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    have hint_A_base : Integrable (fun x => t_star + dot v x - g x) (cubeProb n) :=
      ((integrable_const t_star).add hdot_int).sub hg_int
    have hint_A : Integrable (A₀.indicator (fun x => t_star + dot v x - g x)) (cubeProb n) :=
      hint_A_base.indicator hA₀m
    have hmono := integral_mono hint_A (w_fun_integrable hA₀m hg_meas hg0_nn t_star v) hpt
    have hsplit_A : (∫ x, A₀.indicator (fun x => t_star + dot v x - g x) x ∂(cubeProb n)) =
        t_star * (cubeProb n).real A₀ + (∫ x, A₀.indicator (dot v) x ∂(cubeProb n)) -
          ∫ x, A₀.indicator g x ∂(cubeProb n) := by
      have h1 : A₀.indicator (fun x => t_star + dot v x - g x) =
          fun x => (A₀.indicator (fun _ => t_star) x + A₀.indicator (dot v) x) - A₀.indicator g x := by
        ext x; by_cases hx : x ∈ A₀ <;> simp [hx]
      have h12 : Integrable (fun x => A₀.indicator (fun _ => t_star) x + A₀.indicator (dot v) x) (cubeProb n) :=
        ((integrable_const t_star).indicator hA₀m).add (hdot_int.indicator hA₀m)
      rw [h1, integral_sub h12 (hg_int.indicator hA₀m),
        integral_add ((integrable_const t_star).indicator hA₀m) (hdot_int.indicator hA₀m),
        integral_indicator hA₀m, setIntegral_const, smul_eq_mul, mul_comm]
    rw [hsplit_A] at hmono
    have hgA_le : (∫ x, A₀.indicator g x ∂(cubeProb n)) ≤ 1 := by
      rw [← hg_mean]
      exact integral_mono (hg_int.indicator hA₀m) hg_int fun x => by
        by_cases hx : x ∈ A₀
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]; exact hg0_nn x
    have hdotA_eq : (∫ x, A₀.indicator (dot v) x ∂(cubeProb n)) =
        -(∫ x, A₀ᶜ.indicator (dot v) x ∂(cubeProb n)) := by
      have hadd : (∫ x, A₀.indicator (dot v) x ∂(cubeProb n)) +
          (∫ x, A₀ᶜ.indicator (dot v) x ∂(cubeProb n)) = 0 := by
        rw [← integral_add (hdot_int.indicator hA₀m) (hdot_int.indicator hA₀m.compl)]
        have hsum : (fun x => A₀.indicator (dot v) x + A₀ᶜ.indicator (dot v) x) = dot v := by
          ext x; by_cases hx : x ∈ A₀ <;> simp [hx]
        rw [hsum, integral_dot_eq_zero]
      linarith
    have hdotAc_le : |∫ x, A₀ᶜ.indicator (dot v) x ∂(cubeProb n)| ≤ 1 / 4 := by
      have hind1_sq : Integrable (fun x => (A₀ᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2) (cubeProb n) := by
        have hrew : (fun x => (A₀ᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2) = A₀ᶜ.indicator (fun _ => (1 : ℝ)) := by
          ext x; by_cases hx : x ∈ A₀ᶜ <;> simp [hx]
        rw [hrew]; exact (integrable_const (1 : ℝ)).indicator hA₀m.compl
      have hdot_sq : Integrable (fun x => (dot v x) ^ 2) (cubeProb n) :=
        integrable_of_bound_cubeProb ((continuous_dot v).pow 2).aestronglyMeasurable (((n : ℝ) * ‖v‖) ^ 2)
          fun x hx => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_norm_cube v hx) 2
      have hprod_eq : (fun x => A₀ᶜ.indicator (fun _ => (1 : ℝ)) x * dot v x) = A₀ᶜ.indicator (dot v) := by
        ext x; by_cases hx : x ∈ A₀ᶜ <;> simp [hx]
      have hcs := sq_integral_mul_le hind1_sq hdot_sq (by rw [hprod_eq]; exact hdot_int.indicator hA₀m.compl)
      rw [hprod_eq, integral_dot_sq] at hcs
      have h1_val : (∫ x, (A₀ᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(cubeProb n)) = (cubeProb n).real A₀ᶜ := by
        have hrew : (fun x => (A₀ᶜ.indicator (fun _ => (1 : ℝ)) x) ^ 2) = A₀ᶜ.indicator (fun _ => (1 : ℝ)) := by
          ext x; by_cases hx : x ∈ A₀ᶜ <;> simp [hx]
        rw [hrew, integral_indicator hA₀m.compl, setIntegral_const, smul_eq_mul, mul_one]
      rw [h1_val] at hcs
      have hsq_le : (∫ x, A₀ᶜ.indicator (dot v) x ∂(cubeProb n)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        have hnn : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB_denom : (2400 * (t_star + 1)) ^ 2 ≤ B := by
          have h2 : 2400 * (t_star + 1) ≤ 2400 * (t_star + 1) / δ := by
            rw [le_div_iff₀ hδ0]; nlinarith
          exact le_trans (pow_le_pow_left₀ (by positivity) h2 2) hB_big
        calc (∫ x, A₀ᶜ.indicator (dot v) x ∂(cubeProb n)) ^ 2
            ≤ (cubeProb n).real A₀ᶜ * ((1 / 3 : ℝ) * sqNorm v) := hcs
          _ ≤ (1 / B) * (600 * (t_star + 1)) ^ 2 :=
              mul_le_mul hAc_le (by linarith) (by positivity) (by positivity)
          _ ≤ (1 / 4 : ℝ) ^ 2 := by
              rw [one_div_mul_eq_div, div_le_iff₀ hB_pos]; nlinarith
      rw [← sq_abs] at hsq_le
      nlinarith [abs_nonneg (∫ x, A₀ᶜ.indicator (dot v) x ∂(cubeProb n))]
    have ht_over_B : t_star / B ≤ 1 / 4 := by
      rw [div_le_iff₀ hB_pos]
      have h1 : 2400 * (t_star + 1) ≤ B := by
        have h2 : 2400 * (t_star + 1) ≤ 2400 * (t_star + 1) / δ := by
          rw [le_div_iff₀ hδ0]; nlinarith
        have h3 : 1 ≤ 2400 * (t_star + 1) / δ := by linarith
        nlinarith [hB_big]
      linarith
    rw [abs_le] at hdotAc_le
    have hmulA : t_star * (1 - 1 / B) ≤ t_star * (cubeProb n).real A₀ :=
      mul_le_mul_of_nonneg_left hA₀_ge ht_star_pos.le
    have hts : t_star * (1 - 1 / B) = t_star - t_star / B := by ring
    linarith
  have hEw_star_gt : 1 / B < ∫ x, w_fun A₀ g t_star (v_min t_star) x ∂(cubeProb n) := by
    have h10 : 10 ≤ t_star := le_max_right _ _
    have h1B : 1 / B ≤ 1 := by rw [div_le_one hB_pos]; linarith
    linarith
  have hP_star_gt : 1 - δ < (cubeProb n).real {x | 0 < w_fun A₀ g t_star (v_min t_star) x} := by
    set S := {x : Space n | 0 < w_fun A₀ g t_star (v_min t_star) x}
    have hSm : MeasurableSet S := measurableSet_lt measurable_const (w_fun_measurable hA₀m hg_meas t_star (v_min t_star))
    have hind1_sq : Integrable (fun x => (S.indicator (fun _ => (1 : ℝ)) x) ^ 2) (cubeProb n) := by
      have hrew : (fun x => (S.indicator (fun _ => (1 : ℝ)) x) ^ 2) = S.indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [hrew]; exact (integrable_const (1 : ℝ)).indicator hSm
    have hprod_eq : (fun x => S.indicator (fun _ => (1 : ℝ)) x * w_fun A₀ g t_star (v_min t_star) x) =
        w_fun A₀ g t_star (v_min t_star) := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp only [S, mem_ofPred_eq, not_lt] at hx
        have h0 : w_fun A₀ g t_star (v_min t_star) x = 0 :=
          le_antisymm hx (w_fun_nonneg _ _ _ _ _)
        simp [h0]
    have hcs := sq_integral_mul_le hind1_sq (w_fun_sq_integrable hA₀m hg_meas hg0_nn t_star (v_min t_star))
      (by rw [hprod_eq]; exact w_fun_integrable hA₀m hg_meas hg0_nn t_star (v_min t_star))
    rw [hprod_eq] at hcs
    have h1_val : (∫ x, (S.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(cubeProb n)) = (cubeProb n).real S := by
      have hrew : (fun x => (S.indicator (fun _ => (1 : ℝ)) x) ^ 2) = S.indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [hrew, integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one]
    rw [h1_val] at hcs
    have hPhi_le : Phi A₀ g t_star (v_min t_star) ≤ t_star ^ 2 :=
      (hv_min_spec t_star ht_star_gt 0).trans (Phi_zero_le hA₀m hg_meas hg0_nn ht_star_pos.le)
    change (∫ x, w_fun A₀ g t_star (v_min t_star) x ∂(cubeProb n)) ^ 2 ≤
      (cubeProb n).real S * Phi A₀ g t_star (v_min t_star) at hcs
    have h4δ : 4 / δ ≤ t_star := le_max_left _ _
    have h10 : 10 ≤ t_star := le_max_right _ _
    have hprod_gt : (1 - δ) * t_star ^ 2 < (t_star - 3 / 2) ^ 2 := by
      have hδt : 4 ≤ t_star * δ := (div_le_iff₀ hδ0).mp h4δ
      nlinarith
    have hsq_le : (t_star - 3 / 2) ^ 2 ≤ (∫ x, w_fun A₀ g t_star (v_min t_star) x ∂(cubeProb n)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hEw_star 2
    have hS_nn : 0 ≤ (cubeProb n).real S := ENNReal.toReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hPhi_le hS_nn]
  -- IVT on [t_min, t_star]
  let ψ : ℝ → ℝ := fun t =>
    min ((∫ x, w_fun A₀ g t (v_min t) x ∂(cubeProb n)) - 1 / B)
        ((cubeProb n).real {x | 0 < w_fun A₀ g t (v_min t) x} - (1 - δ))
  have hψ_cont : ContinuousOn ψ (Icc t_min t_star) := by
    have hsub_ioi : Icc t_min t_star ⊆ Ioi (g 0) := fun t ht => lt_of_lt_of_le ht_min_gt ht.1
    have hEw_cont : ContinuousOn (fun t => ∫ x, w_fun A₀ g t (v_min t) x ∂(cubeProb n)) (Icc t_min t_star) :=
      (continuous_integral_w hA₀m hg_meas hg0_nn).comp_continuousOn
        (continuousOn_id.prodMk (hv_cont.mono hsub_ioi))
    exact fun x hx =>
      ((hEw_cont.sub continuousOn_const) x hx).min (((hprob_cont.mono hsub_ioi).sub continuousOn_const) x hx)
  have hψ_lo : ψ t_min ≤ 0 := le_trans (min_le_left _ _) (by linarith)
  have hψ_hi : 0 ≤ ψ t_star := le_min (by linarith) (by linarith)
  obtain ⟨t, ht_mem, hψ_zero⟩ := intermediate_value_Icc ht_min_le hψ_cont ⟨hψ_lo, hψ_hi⟩
  have ht_gt : g 0 < t := lt_of_lt_of_le ht_min_gt ht_mem.1
  have ht0 : 0 ≤ t := le_trans (hg0_nn 0) ht_gt.le
  refine ⟨t, v_min t, ht_gt, ht_mem.2, ?_,
    minimizer_foc hA₀m hg_meas hg0_nn (hv_min_spec t ht_gt), ?_, ?_, ?_⟩
  · exact (hnorm_of_min t ht_gt).trans (pow_le_pow_left₀ (by linarith) (by linarith [ht_mem.2]) 2)
  · have := min_le_left ((∫ x, w_fun A₀ g t (v_min t) x ∂(cubeProb n)) - 1 / B)
      ((cubeProb n).real {x | 0 < w_fun A₀ g t (v_min t) x} - (1 - δ))
    dsimp only [ψ] at hψ_zero; linarith
  · have := min_le_right ((∫ x, w_fun A₀ g t (v_min t) x ∂(cubeProb n)) - 1 / B)
      ((cubeProb n).real {x | 0 < w_fun A₀ g t (v_min t) x} - (1 - δ))
    dsimp only [ψ] at hψ_zero; linarith
  · dsimp only [ψ] at hψ_zero
    rcases min_choice ((∫ x, w_fun A₀ g t (v_min t) x ∂(cubeProb n)) - 1 / B)
        ((cubeProb n).real {x | 0 < w_fun A₀ g t (v_min t) x} - (1 - δ)) with h | h
    · left; linarith
    · right; linarith

/-! ### Section 5: `L^1` Bound via Prékopa–Leindler (`eq:plane4`) -/

private lemma l1_bound_of_plane {n : ℕ} {A₀ : Set (Space n)} {g : Space n → ℝ}
    {B δ t_star t : ℝ} {v : Space n}
    (hopen : IsOpen A₀) (hconv : Convex ℝ A₀) (hsub : A₀ ⊆ cube n)
    (hg_meas : Measurable g) (hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ B)
    (hg_conv : ConvexOn ℝ A₀ g) (hg_off : ∀ x, x ∉ A₀ → g x = B)
    (hg_mean : (∫ x, g x ∂(cubeProb n)) = 1)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (ht_star_pos : 0 < t_star) (ht0 : g 0 < t) (ht_le : t ≤ t_star)
    (h0_mem : (0 : Space n) ∈ A₀) (hg_cont : ContinuousOn g A₀)
    (hv_sq : sqNorm v ≤ (600 * (t_star + 1)) ^ 2)
    (hB_ge : max (2 * t_star) (max (4 / δ) (4 * (600 * (t_star + 1)) ^ 2)) ≤ B)
    (heq_or : (∫ x, w_fun A₀ g t v x ∂(cubeProb n)) = 1 / B ∨
      (cubeProb n).real {x | 0 < w_fun A₀ g t v x} = 1 - δ) :
    (∫ x, |g x - (t + dot v x)| ∂(cubeProb n)) ≤
      (1 + 16 / δ ^ 2) * (∫ x, max (g x - t - dot v x) 0 ∂(cubeProb n)) + 2 / B := by
  haveI := cubeProb_isProbabilityMeasure n
  set M_v := 600 * (t_star + 1)
  have hMv_pos : 0 < M_v := by positivity
  have hB_2t : 2 * t_star ≤ B := le_trans (le_max_left _ _) hB_ge
  have hB_4δ : 4 / δ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_ge
  have hB_Mv : 4 * M_v ^ 2 ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_ge
  have hB_pos : 0 < B := by linarith
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  have hg0_nn : ∀ x, 0 ≤ g x := fun x => (hg_bd x).1
  have hg_int : Integrable g (cubeProb n) :=
    integrable_of_bound_cubeProb hg_meas.aestronglyMeasurable B fun x _ => by
      rw [abs_of_nonneg (hg_bd x).1]; exact (hg_bd x).2
  -- Pointwise decomposition |g - (t + l)| = (g - t - l)_+ + w + 1_{A₀ᶜ} (t + l - B)_+
  have hpt_decomp : ∀ x, |g x - (t + dot v x)| =
      max (g x - t - dot v x) 0 + w_fun A₀ g t v x +
        A₀ᶜ.indicator (fun x => max (t + dot v x - B) 0) x := by
    intro x
    unfold w_fun
    have habs : |g x - (t + dot v x)| = max (g x - t - dot v x) 0 + max (t + dot v x - g x) 0 := by
      rcases le_total (g x) (t + dot v x) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [habs]
    by_cases hx : x ∈ A₀
    · rw [indicator_of_mem hx, indicator_of_notMem (by simpa using hx)]; ring
    · rw [indicator_of_notMem hx, indicator_of_mem hx, hg_off x hx]; ring
  have hint_U : Integrable (fun x => max (g x - t - dot v x) 0) (cubeProb n) :=
    integrable_of_bound_cubeProb (((hg_meas.sub measurable_const).sub (continuous_dot v).measurable).max measurable_const).aestronglyMeasurable
      (B + |t| + (n : ℝ) * ‖v‖) fun x hx => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [(hg_bd x).2, neg_le_abs t, neg_le_abs (dot v x), abs_dot_le_norm_cube v hx])
          (by positivity)
  have hint_w := w_fun_integrable hA₀m hg_meas hg0_nn t v
  have hint_off_base : Integrable (fun x => max (t + dot v x - B) 0) (cubeProb n) :=
    integrable_of_bound_cubeProb
      ((((continuous_const.add (continuous_dot v)).sub continuous_const).max continuous_const).aestronglyMeasurable)
      (|t| + (n : ℝ) * ‖v‖ + B) fun x hx => by
        rw [abs_of_nonneg (le_max_right _ _)]
        have h1 : t + dot v x - B ≤ |t| + (n : ℝ) * ‖v‖ + B := by
          linarith [le_abs_self t, le_abs_self (dot v x), abs_dot_le_norm_cube v hx, hB_pos]
        exact max_le h1 (by positivity)
  have hint_off : Integrable (A₀ᶜ.indicator (fun x => max (t + dot v x - B) 0)) (cubeProb n) :=
    hint_off_base.indicator hA₀m.compl
  have hint_Uw : Integrable (fun x => max (g x - t - dot v x) 0 + w_fun A₀ g t v x) (cubeProb n) :=
    hint_U.add hint_w
  have hL1_eq : (∫ x, |g x - (t + dot v x)| ∂(cubeProb n)) =
      (∫ x, max (g x - t - dot v x) 0 ∂(cubeProb n)) +
      (∫ x, w_fun A₀ g t v x ∂(cubeProb n)) +
      (∫ x, A₀ᶜ.indicator (fun x => max (t + dot v x - B) 0) x ∂(cubeProb n)) := by
    simp_rw [hpt_decomp]
    rw [integral_add hint_Uw hint_off, integral_add hint_U hint_w]
  -- Off-A₀ term ≤ 1 / B by subgaussian tail
  have hoff_le : (∫ x, A₀ᶜ.indicator (fun x => max (t + dot v x - B) 0) x ∂(cubeProb n)) ≤ 1 / B := by
    have hpt_off : ∀ x, A₀ᶜ.indicator (fun x => max (t + dot v x - B) 0) x ≤ max (dot v x - B / 2) 0 := fun x => by
      by_cases hx : x ∈ A₀ᶜ
      · rw [indicator_of_mem hx]
        exact max_le (by linarith [le_max_left (dot v x - B / 2) 0]) (le_max_right _ _)
      · rw [indicator_of_notMem hx]; exact le_max_right _ _
    have hint_tail : Integrable (fun x => max (dot v x - B / 2) 0) (cubeProb n) :=
      integrable_of_bound_cubeProb (((continuous_dot v).sub continuous_const).max continuous_const).aestronglyMeasurable
        ((n : ℝ) * ‖v‖ + B / 2) fun x hx => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [le_abs_self (dot v x), abs_dot_le_norm_cube v hx]) (by positivity)
    have hmono := integral_mono hint_off hint_tail hpt_off
    have ht := subgaussian_tail_pos hMv_pos hv_sq (by linarith : 0 < B / 2)
    have hexp_le : Real.exp (-(B / 2) ^ 2 / (2 * M_v ^ 2)) ≤ 8 * M_v ^ 2 / B ^ 2 := by
      have harg : -(B / 2) ^ 2 / (2 * M_v ^ 2) = -(B ^ 2 / (8 * M_v ^ 2)) := by ring
      rw [harg]
      exact (exp_neg_le_inv (by positivity)).trans_eq (by field_simp [hB_pos.ne', hMv_pos.ne'])
    calc ∫ x, A₀ᶜ.indicator (fun x => max (t + dot v x - B) 0) x ∂(cubeProb n)
        ≤ (M_v ^ 2 / (B / 2)) * Real.exp (-(B / 2) ^ 2 / (2 * M_v ^ 2)) := hmono.trans ht
      _ ≤ (M_v ^ 2 / (B / 2)) * (8 * M_v ^ 2 / B ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 16 * M_v ^ 4 / B ^ 3 := by field_simp [hB_pos.ne']; ring
      _ ≤ 1 / B := by
          rw [div_le_div_iff₀ (pow_pos hB_pos 3) hB_pos]
          have h1 : 16 * M_v ^ 4 ≤ B ^ 2 := by nlinarith
          nlinarith
  -- Now bound E[w] in the two cases
  set U := ∫ x, max (g x - t - dot v x) 0 ∂(cubeProb n)
  have hU_nn : 0 ≤ U := integral_nonneg fun _ => le_max_right _ _
  rcases heq_or with hEw_eq | hP_eq
  · rw [hL1_eq, hEw_eq]
    have h1 : 0 ≤ (16 / δ ^ 2) * U := mul_nonneg (by positivity) hU_nn
    have h2 : (1 + 16 / δ ^ 2) * U = U + (16 / δ ^ 2) * U := by ring
    have h3 : 1 / B + 1 / B = 2 / B := by ring
    linarith
  · -- Case P(w > 0) = 1 - δ: log-concavity of H(r) = P(x ∈ A₀ ∧ g x - l x < r)
    let S : ℝ → Set (Space n) := fun r => {x ∈ A₀ | g x - dot v x < r}
    let H : ℝ → ℝ := fun r => (cubeProb n).real (S r)
    have hS_open : ∀ r, IsOpen (S r) := fun r => by
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen x hx.1
      have hc : ContinuousAt (fun y => g y - dot v y) x :=
        (hg_cont.continuousAt (hopen.mem_nhds hx.1)).sub (continuous_dot v).continuousAt
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hc ((r - (g x - dot v x)) / 2) (by linarith [hx.2])
      refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun y hy => ?_⟩
      have hy1 : y ∈ Metric.ball x r₁ := (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)
      have hy2 : dist y x < r₂ := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
      refine ⟨hr₁_sub hy1, ?_⟩
      have hlt := hr₂ hy2
      rw [Real.dist_eq, abs_lt] at hlt; linarith [hx.2]
    have hHt : H t = 1 - δ := by
      have hset : S t = {x | 0 < w_fun A₀ g t v x} := by
        ext x; unfold w_fun S
        by_cases hx : x ∈ A₀
        · simp only [mem_setOf_eq, hx, true_and, indicator_of_mem hx, lt_max_iff, lt_self_iff_false, or_false]
          constructor <;> intro h <;> linarith
        · simp [hx]
      dsimp only [H]; rw [hset, hP_eq]
    have hH_nn : ∀ r, 0 ≤ H r := fun _ => ENNReal.toReal_nonneg
    -- Log-concavity of H via Prékopa–Leindler (`PDE.PrekopaLeindlerProof.ennreal_vec`)
    have hH_lc : ∀ r₁ r₂ θ : ℝ, 0 < θ → θ < 1 →
        H r₁ ^ θ * H r₂ ^ (1 - θ) ≤ H (θ * r₁ + (1 - θ) * r₂) := by
      intro r₁ r₂ θ hθ0 hθ1
      have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
      let φ₁ : Space n → ℝ≥0∞ := (S r₁).indicator (fun _ => 1)
      let φ₂ : Space n → ℝ≥0∞ := (S r₂).indicator (fun _ => 1)
      let φ₃ : Space n → ℝ≥0∞ := (S (θ * r₁ + (1 - θ) * r₂)).indicator (fun _ => 1)
      have hPL := PDE.PrekopaLeindlerProof.ennreal_vec n hθ0 hθ1 (f := φ₁) (g := φ₂) (k := φ₃)
        (measurable_const.indicator (hS_open r₁).measurableSet)
        (measurable_const.indicator (hS_open r₂).measurableSet)
        (measurable_const.indicator (hS_open _).measurableSet)
        fun x y => by
          by_cases hx : x ∈ S r₁
          · by_cases hy : y ∈ S r₂
            · have hxy : θ • x + (1 - θ) • y ∈ S (θ * r₁ + (1 - θ) * r₂) := by
                refine ⟨hconv hx.1 hy.1 hθ0.le h1θ.le (by ring), ?_⟩
                have hcg := hg_conv.2 hx.1 hy.1 hθ0.le h1θ.le (by ring)
                simp only [smul_eq_mul] at hcg
                rw [dot_add_right, dot_smul_right, dot_smul_right]
                nlinarith [hx.2, hy.2]
              simp [φ₁, φ₂, φ₃, hx, hy, hxy]
            · simp [φ₂, hy, ENNReal.zero_rpow_of_pos h1θ]
          · simp [φ₁, hx, ENNReal.zero_rpow_of_pos hθ0]
      have hlint : ∀ r, (∫⁻ x : Space n, (S r).indicator (fun _ => (1 : ℝ≥0∞)) x) = volume (S r) := fun r => by
        rw [lintegral_indicator (hS_open r).measurableSet, setLIntegral_one]
      dsimp only [φ₁, φ₂, φ₃] at hPL
      rw [hlint, hlint, hlint] at hPL
      have hvol_fin : ∀ r, volume (S r) ≠ ∞ := fun r =>
        ne_of_lt ((measure_mono (fun x (hx : x ∈ S r) => hsub hx.1)).trans_lt
          (Witnesses.cube_symmBody n).compact.measure_lt_top)
      have htoReal := ENNReal.toReal_mono (hvol_fin _) hPL
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal
      have hH_eq : ∀ r, H r = (volume (S r)).toReal / (2 : ℝ) ^ n := fun r => by
        dsimp only [H]
        rw [cubeProb_real_eq_volFrac (fun x (hx : x ∈ S r) => hsub hx.1), volFrac, vol, Measure.real]
      rw [hH_eq, hH_eq, hH_eq]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [Real.div_rpow ENNReal.toReal_nonneg h2pos.le, Real.div_rpow ENNReal.toReal_nonneg h2pos.le,
        div_mul_div_comm, ← Real.rpow_add h2pos, add_sub_cancel, Real.rpow_one]
      exact div_le_div_of_nonneg_right htoReal h2pos.le
    -- Concavity of log H on {r | H r > 0}: secant inequality
    have hsec : ∀ r₁ r₂ : ℝ, r₁ < t → t < r₂ → 0 < H r₁ →
        (Real.log (H r₂) - Real.log (H t)) / (r₂ - t) ≤ (Real.log (H t) - Real.log (H r₁)) / (t - r₁) := by
      intro r₁ r₂ hr₁ hr₂ hH1_pos
      have hH2_pos : 0 < H r₂ := by
        have hmono : H t ≤ H r₂ := measureReal_mono (fun x hx => ⟨hx.1, hx.2.trans hr₂⟩) (measure_ne_top _ _)
        linarith [hHt]
      have hHt_pos : 0 < H t := by rw [hHt]; linarith
      set θ := (r₂ - t) / (r₂ - r₁)
      have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
      have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1θ : 1 - θ = (t - r₁) / (r₂ - r₁) := by dsimp only [θ]; field_simp [show r₂ - r₁ ≠ 0 by linarith]; ring
      have hcomb : θ * r₁ + (1 - θ) * r₂ = t := by
        rw [h1θ]; dsimp only [θ]; field_simp [show r₂ - r₁ ≠ 0 by linarith]; ring
      have hlc := hH_lc r₁ r₂ θ hθ0 hθ1
      rw [hcomb] at hlc
      have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hH1_pos θ) (Real.rpow_pos_of_pos hH2_pos (1 - θ))) hlc
      rw [Real.log_mul (Real.rpow_pos_of_pos hH1_pos θ).ne' (Real.rpow_pos_of_pos hH2_pos (1 - θ)).ne',
        Real.log_rpow hH1_pos, Real.log_rpow hH2_pos, h1θ] at hlog
      dsimp only [θ] at hlog
      have hr21 : 0 < r₂ - r₁ := by linarith
      have hmul : (r₂ - t) * Real.log (H r₁) + (t - r₁) * Real.log (H r₂) ≤ (r₂ - r₁) * Real.log (H t) := by
        have := mul_le_mul_of_nonneg_left hlog hr21.le
        have hlhs : (r₂ - r₁) * ((r₂ - t) / (r₂ - r₁) * Real.log (H r₁) +
            (t - r₁) / (r₂ - r₁) * Real.log (H r₂)) =
            (r₂ - t) * Real.log (H r₁) + (t - r₁) * Real.log (H r₂) := by
          field_simp [hr21.ne']
        linarith
      rw [div_le_div_iff₀ (by linarith : 0 < r₂ - t) (by linarith : 0 < t - r₁)]
      nlinarith
    -- Witness r₁ < t with H r₁ > 0 (since 0 ∈ S ((g 0 + t)/2) which is open)
    set r₁₀ := (g 0 + t) / 2
    have hr₁₀_lt : r₁₀ < t := by dsimp only [r₁₀]; linarith
    have hH_r₁₀_pos : 0 < H r₁₀ := by
      have h0_in : (0 : Space n) ∈ S r₁₀ := ⟨h0_mem, by simp only [dot_zero_right, sub_zero, r₁₀]; linarith⟩
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp (hS_open r₁₀) 0 h0_in
      have hball_sub : Metric.ball (0 : Space n) ρ ⊆ cube n := fun x hx => hsub (hρ_sub hx).1
      have hpos_ball : 0 < (cubeProb n).real (Metric.ball (0 : Space n) ρ) := by
        rw [cubeProb_real_eq_volFrac hball_sub, volFrac, vol, Measure.real]
        have hvol_pos : 0 < volume (Metric.ball (0 : Space n) ρ) :=
          Metric.measure_ball_pos volume (0 : Space n) hρ_pos
        have hvol_fin : volume (Metric.ball (0 : Space n) ρ) ≠ ∞ :=
          ne_of_lt ((measure_mono hball_sub).trans_lt (Witnesses.cube_symmBody n).compact.measure_lt_top)
        exact div_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_fin) (by positivity)
      exact hpos_ball.trans_le (measureReal_mono hρ_sub (measure_ne_top _ _))
    -- Witness r₂ > t with H r₂ = P(A₀) ≥ 1 - 1/B > 1 - δ = H t
    have hAc_le : (cubeProb n).real A₀ᶜ ≤ 1 / B := by
      have hpt : ∀ x, A₀ᶜ.indicator (fun _ => B) x ≤ g x := fun x => by
        by_cases hx : x ∈ A₀ᶜ
        · rw [indicator_of_mem hx, hg_off x hx]
        · rw [indicator_of_notMem hx]; exact (hg_bd x).1
      have hmono := integral_mono ((integrable_const B).indicator hA₀m.compl) hg_int hpt
      rw [integral_indicator hA₀m.compl, setIntegral_const, smul_eq_mul, mul_comm, hg_mean] at hmono
      rw [le_div_iff₀ hB_pos]; linarith
    have hA₀_ge : 1 - 1 / B ≤ (cubeProb n).real A₀ := by
      have hun := measure_add_measure_compl hA₀m (μ := cubeProb n)
      rw [measure_univ] at hun
      have hadd := congrArg ENNReal.toReal hun
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hadd
      change (cubeProb n).real A₀ + (cubeProb n).real A₀ᶜ = 1 at hadd
      linarith
    set r₂₀ := max (t + 1) (B + (n : ℝ) * ‖v‖ + 1)
    have hr₂₀_gt : t < r₂₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hS_r₂₀ : S r₂₀ = A₀ := by
      ext x; simp only [S, mem_setOf_eq, and_iff_left_iff_imp]
      intro hx
      have h1 : g x - dot v x ≤ B + (n : ℝ) * ‖v‖ := by
        linarith [(hg_bd x).2, neg_le_abs (dot v x), abs_dot_le_norm_cube v (hsub hx)]
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have hH_r₂₀_gt : H t < H r₂₀ := by
      dsimp only [H]; rw [hS_r₂₀]
      have h1B : 1 / B < δ := by
        rw [div_lt_iff₀ hB_pos]
        have := (div_le_iff₀ hδ0).mp hB_4δ; linarith
      linarith [hHt]
    -- Supporting slope k = sSup {(log H r - log H t) / (r - t) | r > t}
    let Qset : Set ℝ := {q | ∃ r : ℝ, t < r ∧ q = (Real.log (H r) - Real.log (H t)) / (r - t)}
    set k := sSup Qset
    have hQ_ne : Qset.Nonempty := ⟨(Real.log (H r₂₀) - Real.log (H t)) / (r₂₀ - t), r₂₀, hr₂₀_gt, rfl⟩
    have hQ_bdd : BddAbove Qset := by
      refine ⟨(Real.log (H t) - Real.log (H r₁₀)) / (t - r₁₀), ?_⟩
      rintro q ⟨r, hr, rfl⟩
      exact hsec r₁₀ r hr₁₀_lt hr hH_r₁₀_pos
    have hk_pos : 0 < k := by
      have hmem : (Real.log (H r₂₀) - Real.log (H t)) / (r₂₀ - t) ∈ Qset := ⟨r₂₀, hr₂₀_gt, rfl⟩
      have hq_pos : 0 < (Real.log (H r₂₀) - Real.log (H t)) / (r₂₀ - t) := by
        refine div_pos ?_ (by linarith)
        have hHt_pos : 0 < H t := by rw [hHt]; linarith
        linarith [Real.log_lt_log hHt_pos hH_r₂₀_gt]
      exact hq_pos.trans_le (le_csSup hQ_bdd hmem)
    -- Exponential majorant: H r ≤ (1 - δ) * exp (k * (r - t)) for all r : ℝ
    have hH_exp : ∀ r : ℝ, H r ≤ (1 - δ) * Real.exp (k * (r - t)) := by
      intro r
      have hHt_pos : 0 < H t := by rw [hHt]; linarith
      rcases lt_trichotomy r t with hlt | rfl | hgt
      · by_cases hHr0 : H r = 0
        · rw [hHr0]; exact mul_nonneg (by linarith) (Real.exp_pos _).le
        · have hHr_pos : 0 < H r := lt_of_le_of_ne (hH_nn r) (Ne.symm hHr0)
          have hk_le : k ≤ (Real.log (H t) - Real.log (H r)) / (t - r) := by
            refine csSup_le hQ_ne ?_
            rintro q ⟨r', hr', rfl⟩
            exact hsec r r' hlt hr' hHr_pos
          have hlog_le : Real.log (H r) ≤ Real.log (H t) + k * (r - t) := by
            have := (le_div_iff₀ (by linarith : 0 < t - r)).mp hk_le; linarith
          calc H r = Real.exp (Real.log (H r)) := (Real.exp_log hHr_pos).symm
            _ ≤ Real.exp (Real.log (H t) + k * (r - t)) := Real.exp_le_exp.mpr hlog_le
            _ = (1 - δ) * Real.exp (k * (r - t)) := by rw [Real.exp_add, Real.exp_log hHt_pos, hHt]
      · simp [hHt]
      · have hHr_pos : 0 < H r :=
          hHt_pos.trans_le (measureReal_mono (fun x hx => ⟨hx.1, hx.2.trans hgt⟩) (measure_ne_top _ _))
        have hle_k : (Real.log (H r) - Real.log (H t)) / (r - t) ≤ k :=
          le_csSup hQ_bdd ⟨r, hgt, rfl⟩
        have hlog_le : Real.log (H r) ≤ Real.log (H t) + k * (r - t) := by
          have := (div_le_iff₀ (by linarith : 0 < r - t)).mp hle_k; linarith
        calc H r = Real.exp (Real.log (H r)) := (Real.exp_log hHr_pos).symm
          _ ≤ Real.exp (Real.log (H t) + k * (r - t)) := Real.exp_le_exp.mpr hlog_le
          _ = (1 - δ) * Real.exp (k * (r - t)) := by rw [Real.exp_add, Real.exp_log hHt_pos, hHt]
    -- Upper bound E[w] ≤ 1 / k via Fubini on Ioc R_lo t
    set R_lo := min (t - 1) (-((n : ℝ) * ‖v‖ + 1))
    have hR_lo_lt : R_lo < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hEw_le : (∫ x, w_fun A₀ g t v x ∂(cubeProb n)) ≤ 1 / k := by
      let E_lo : Set (Space n × ℝ) := {p | p.1 ∈ A₀ ∧ g p.1 - dot v p.1 < p.2}
      let f_int : Space n × ℝ → ℝ := E_lo.indicator (fun _ => (1 : ℝ))
      have hE_lo_m : MeasurableSet E_lo :=
        (hA₀m.preimage measurable_fst).inter
          (measurableSet_lt ((hg_meas.comp measurable_fst).sub ((continuous_dot v).measurable.comp measurable_fst))
            measurable_snd)
      have hf_meas : Measurable f_int := measurable_const.indicator hE_lo_m
      have hfin_I : IsFiniteMeasure (volume.restrict (Ioc R_lo t)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hf_int : Integrable f_int ((cubeProb n).prod (volume.restrict (Ioc R_lo t))) :=
        Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]; by_cases h : p ∈ E_lo <;> simp [f_int, h])
      have hw_eq_slice : ∀ x ∈ cube n, w_fun A₀ g t v x = ∫ r in Ioc R_lo t, f_int (x, r) := by
        intro x hx
        unfold w_fun
        by_cases hxA : x ∈ A₀
        · rw [indicator_of_mem hxA]
          have hgt_R : R_lo < g x - dot v x := by
            have h1 : -((n : ℝ) * ‖v‖) ≤ g x - dot v x := by
              linarith [hg0_nn x, le_abs_self (dot v x), abs_dot_le_norm_cube v hx]
            exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          have hrew : (fun r : ℝ => f_int (x, r)) = (Ioi (g x - dot v x)).indicator (fun _ => (1 : ℝ)) := by
            ext r
            by_cases h : g x - dot v x < r
            · have hm : (x, r) ∈ E_lo := ⟨hxA, h⟩
              rw [show f_int (x, r) = 1 from indicator_of_mem hm _, indicator_of_mem h]
            · have hm : (x, r) ∉ E_lo := fun hp => h hp.2
              rw [show f_int (x, r) = 0 from indicator_of_notMem hm _, indicator_of_notMem h]
          rw [hrew, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
            setIntegral_const, smul_eq_mul, mul_one]
          have hinter : Ioi (g x - dot v x) ∩ Ioc R_lo t = Ioc (g x - dot v x) t := by
            ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
            constructor
            · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, hgt_R.trans h1, h2⟩
          rw [hinter, Real.volume_real_Ioc]
          rcases le_total (g x - dot v x) t with h | h
          · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
          · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        · rw [indicator_of_notMem hxA]
          have hzero : (fun r : ℝ => f_int (x, r)) = fun _ => 0 := by
            ext r; exact indicator_of_notMem (fun (hp : (x, r) ∈ E_lo) => hxA hp.1) _
          rw [hzero, integral_zero]
      have hslice_eq : ∀ r : ℝ, (∫ x, f_int (x, r) ∂(cubeProb n)) = H r := fun r => by
        have hrew : (fun x => f_int (x, r)) = (S r).indicator (fun _ => (1 : ℝ)) := by
          ext x
          by_cases h : x ∈ S r
          · have hm : (x, r) ∈ E_lo := h
            rw [show f_int (x, r) = 1 from indicator_of_mem hm _, indicator_of_mem h]
          · have hm : (x, r) ∉ E_lo := h
            rw [show f_int (x, r) = 0 from indicator_of_notMem hm _, indicator_of_notMem h]
        rw [hrew, integral_indicator (hS_open r).measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      have hEw_eq_fub : (∫ x, w_fun A₀ g t v x ∂(cubeProb n)) = ∫ r in Ioc R_lo t, H r := by
        calc ∫ x, w_fun A₀ g t v x ∂(cubeProb n)
            = ∫ x, (∫ r in Ioc R_lo t, f_int (x, r)) ∂(cubeProb n) :=
              integral_congr_ae ((ae_cubeProb_mem n).mono hw_eq_slice)
          _ = ∫ r in Ioc R_lo t, (∫ x, f_int (x, r) ∂(cubeProb n)) :=
              integral_integral_swap (f := fun x r => f_int (x, r)) hf_int
          _ = ∫ r in Ioc R_lo t, H r := setIntegral_congr_fun measurableSet_Ioc fun r _ => hslice_eq r
      rw [hEw_eq_fub]
      have hH_int : IntegrableOn H (Ioc R_lo t) volume :=
        hf_int.integral_prod_right.congr (Eventually.of_forall hslice_eq)
      have hexp_int : IntegrableOn (fun r => (1 - δ) * Real.exp (k * (r - t))) (Ioc R_lo t) volume :=
        ((by fun_prop : Continuous fun r : ℝ => (1 - δ) * Real.exp (k * (r - t))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hH_int hexp_int measurableSet_Ioc fun r _ => hH_exp r
      have heval : (∫ r in Ioc R_lo t, (1 - δ) * Real.exp (k * (r - t))) =
          (1 - δ) * (1 - Real.exp (k * (R_lo - t))) / k := by
        rw [← intervalIntegral.integral_of_le hR_lo_lt.le, intervalIntegral.integral_const_mul]
        have hftc : (∫ r in R_lo..t, Real.exp (k * (r - t))) = (1 - Real.exp (k * (R_lo - t))) / k := by
          have hd : ∀ r ∈ uIcc R_lo t,
              HasDerivAt (fun s => Real.exp (k * (s - t)) / k) (Real.exp (k * (r - t))) r := fun r _ => by
            have hlin : HasDerivAt (fun s => k * (s - t)) k r := by
              simpa using ((hasDerivAt_id r).sub_const t).const_mul k
            have hex := (Real.hasDerivAt_exp (k * (r - t))).comp r hlin
            have hex' : HasDerivAt (fun s => Real.exp (k * (s - t))) (Real.exp (k * (r - t)) * k) r := hex
            convert hex'.div_const k using 1; field_simp [hk_pos.ne']
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun r : ℝ => Real.exp (k * (r - t))).intervalIntegrable _ _)]
          simp only [sub_self, mul_zero, Real.exp_zero]; ring
        rw [hftc]; ring
      rw [heval] at hmono
      have h1 : (1 - δ) * (1 - Real.exp (k * (R_lo - t))) ≤ 1 := by
        have hpos_e := Real.exp_pos (k * (R_lo - t))
        nlinarith
      exact hmono.trans (div_le_div_of_nonneg_right h1 hk_pos.le)
    -- Lower bound U ≥ δ^2 / (16 * k) via Fubini on Ioc t (t + δ / (4 * k))
    set R_hi := t + δ / (4 * k)
    have hR_hi_gt : t < R_hi := by dsimp only [R_hi]; linarith [div_pos hδ0 (by linarith : 0 < 4 * k)]
    have hU_ge : δ ^ 2 / (16 * k) ≤ U := by
      let E_hi : Set (Space n × ℝ) := {p | p.1 ∈ A₀ ∧ p.2 ≤ g p.1 - dot v p.1}
      let f_hi : Space n × ℝ → ℝ := E_hi.indicator (fun _ => (1 : ℝ))
      have hE_hi_m : MeasurableSet E_hi :=
        (hA₀m.preimage measurable_fst).inter
          (measurableSet_le measurable_snd
            ((hg_meas.comp measurable_fst).sub ((continuous_dot v).measurable.comp measurable_fst)))
      have hf_meas : Measurable f_hi := measurable_const.indicator hE_hi_m
      have hfin_I : IsFiniteMeasure (volume.restrict (Ioc t R_hi)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hf_int : Integrable f_hi ((cubeProb n).prod (volume.restrict (Ioc t R_hi))) :=
        Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]; by_cases h : p ∈ E_hi <;> simp [f_hi, h])
      have hpt_hi : ∀ x, (∫ r in Ioc t R_hi, f_hi (x, r)) ≤ max (g x - t - dot v x) 0 := fun x => by
        by_cases hxA : x ∈ A₀
        · have hrew : (fun r : ℝ => f_hi (x, r)) = (Iic (g x - dot v x)).indicator (fun _ => (1 : ℝ)) := by
            ext r
            by_cases h : r ≤ g x - dot v x
            · have hm : (x, r) ∈ E_hi := ⟨hxA, h⟩
              rw [show f_hi (x, r) = 1 from indicator_of_mem hm _, indicator_of_mem h]
            · have hm : (x, r) ∉ E_hi := fun hp => h hp.2
              rw [show f_hi (x, r) = 0 from indicator_of_notMem hm _, indicator_of_notMem h]
          rw [hrew, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
            setIntegral_const, smul_eq_mul, mul_one]
          have hinter : Iic (g x - dot v x) ∩ Ioc t R_hi = Ioc t (min (g x - dot v x) R_hi) := by
            ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
          rw [hinter, Real.volume_real_Ioc]
          rcases le_total (g x - dot v x) t with h | h
          · rw [max_eq_right (by linarith [min_le_left (g x - dot v x) R_hi])]
            exact le_max_right _ _
          · exact le_trans (max_le (by linarith [min_le_left (g x - dot v x) R_hi]) (by linarith))
              (le_max_left _ _)
        · have hzero : (fun r : ℝ => f_hi (x, r)) = fun _ => 0 := by
            ext r; exact indicator_of_notMem (fun (hp : (x, r) ∈ E_hi) => hxA hp.1) _
          rw [hzero, integral_zero]; exact le_max_right _ _
      have hmono := integral_mono hf_int.integral_prod_left hint_U hpt_hi
      rw [integral_integral_swap (f := fun x r => f_hi (x, r)) hf_int] at hmono
      have hslice_ge : ∀ r ∈ Ioc t R_hi, δ / 4 ≤ ∫ x, f_hi (x, r) ∂(cubeProb n) := by
        intro r hr
        have hrew : (fun x => f_hi (x, r)) = (A₀ \ S r).indicator (fun _ => (1 : ℝ)) := by
          ext x
          by_cases hxA : x ∈ A₀
          · by_cases hle : r ≤ g x - dot v x
            · have h1 : (x, r) ∈ E_hi := ⟨hxA, hle⟩
              have h2 : x ∈ A₀ \ S r := ⟨hxA, fun hs => not_lt.mpr hle hs.2⟩
              rw [show f_hi (x, r) = 1 from indicator_of_mem h1 _, indicator_of_mem h2]
            · have h1 : (x, r) ∉ E_hi := fun hp => hle hp.2
              have h2 : x ∉ A₀ \ S r := fun h => h.2 ⟨hxA, not_le.mp hle⟩
              rw [show f_hi (x, r) = 0 from indicator_of_notMem h1 _, indicator_of_notMem h2]
          · have h1 : (x, r) ∉ E_hi := fun hp => hxA hp.1
            have h2 : x ∉ A₀ \ S r := fun h => hxA h.1
            rw [show f_hi (x, r) = 0 from indicator_of_notMem h1 _, indicator_of_notMem h2]
        rw [hrew, integral_indicator (hA₀m.diff (hS_open r).measurableSet), setIntegral_const,
          smul_eq_mul, mul_one]
        have hdiff_eq : (cubeProb n).real (A₀ \ S r) = (cubeProb n).real A₀ - H r := by
          dsimp only [H]
          rw [Measure.real, Measure.real, Measure.real,
            measure_sdiff (fun x (hx : x ∈ S r) => hx.1) (hS_open r).measurableSet.nullMeasurableSet
              (measure_ne_top _ _),
            ENNReal.toReal_sub_of_le (measure_mono fun x (hx : x ∈ S r) => hx.1) (measure_ne_top _ _)]
        rw [hdiff_eq]
        have hkr : k * (r - t) ≤ δ / 4 := by
          have : r - t ≤ δ / (4 * k) := by dsimp only [R_hi] at hr; linarith [hr.2]
          calc k * (r - t) ≤ k * (δ / (4 * k)) := mul_le_mul_of_nonneg_left this hk_pos.le
            _ = δ / 4 := by field_simp [hk_pos.ne']
        have hexp_le : Real.exp (δ / 4) ≤ (1 - δ / 4)⁻¹ := by
          have h1 : 1 - δ / 4 ≤ Real.exp (-(δ / 4)) := by linarith [Real.add_one_le_exp (-(δ / 4))]
          rw [Real.exp_neg] at h1
          have hpos1 : 0 < 1 - δ / 4 := by linarith
          calc Real.exp (δ / 4) = (Real.exp (δ / 4))⁻¹⁻¹ := (inv_inv _).symm
            _ ≤ (1 - δ / 4)⁻¹ := inv_anti₀ hpos1 h1
        have hHr_le : H r ≤ 1 - δ / 2 := by
          calc H r ≤ (1 - δ) * Real.exp (k * (r - t)) := hH_exp r
            _ ≤ (1 - δ) * Real.exp (δ / 4) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkr) (by linarith)
            _ ≤ (1 - δ) * (1 - δ / 4)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by linarith)
            _ ≤ 1 - δ / 2 := by
                rw [mul_inv_le_iff₀ (by linarith : 0 < 1 - δ / 4)]; nlinarith
        have h1B : 1 / B ≤ δ / 4 := by
          rw [div_le_iff₀ hB_pos]
          have := (div_le_iff₀ hδ0).mp hB_4δ; linarith
        linarith
      have hconst_le := setIntegral_mono_on (integrableOn_const (hs := by simp))
        hf_int.integral_prod_right measurableSet_Ioc hslice_ge
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (by linarith)] at hconst_le
      have hprod_eq : (R_hi - t) * (δ / 4) = δ ^ 2 / (16 * k) := by
        dsimp only [R_hi]; ring
      rw [hprod_eq] at hconst_le
      exact hconst_le.trans hmono
    -- Combine E[w] ≤ 1/k ≤ (16/δ^2) * U
    have hEw_U : (∫ x, w_fun A₀ g t v x ∂(cubeProb n)) ≤ (16 / δ ^ 2) * U := by
      have h1 : 1 / k ≤ (16 / δ ^ 2) * (δ ^ 2 / (16 * k)) := by
        field_simp [hk_pos.ne', hδ0.ne']; rfl
      exact hEw_le.trans (h1.trans (mul_le_mul_of_nonneg_left hU_ge (by positivity)))
    rw [hL1_eq]
    have hU_eq : (1 + 16 / δ ^ 2) * U = U + (16 / δ ^ 2) * U := by ring
    have hB_eq : 1 / B ≤ 2 / B := by
      rw [div_le_div_iff₀ hB_pos hB_pos]; linarith
    linarith

/-! ### Section 6: Height-Capped Interpolation (`eq:plane5`), Top Tail, and `lem_affine` -/

private lemma volume_real_Ioo_inter_Ioc (a b c d : ℝ) :
    volume.real (Ioo a b ∩ Ioc c d) = max (min b d - max a c) 0 := by
  have hsub1 : Ioo (max a c) (min b d) ⊆ Ioo a b ∩ Ioc c d := by
    intro u hu
    exact ⟨⟨(le_max_left a c).trans_lt hu.1, hu.2.trans_le (min_le_left b d)⟩,
      ⟨(le_max_right a c).trans_lt hu.1, hu.2.le.trans (min_le_right b d)⟩⟩
  have hsub2 : Ioo a b ∩ Ioc c d ⊆ Ioc (max a c) (min b d) := by
    intro u hu
    exact ⟨max_lt hu.1.1 hu.2.1, le_min hu.1.2.le hu.2.2⟩
  have hle1 : volume (Ioo (max a c) (min b d)) ≤ volume (Ioo a b ∩ Ioc c d) := measure_mono hsub1
  have hle2 : volume (Ioo a b ∩ Ioc c d) ≤ volume (Ioc (max a c) (min b d)) := measure_mono hsub2
  rw [Real.volume_Ioo] at hle1
  rw [Real.volume_Ioc] at hle2
  have heq : volume (Ioo a b ∩ Ioc c d) = ENNReal.ofReal (min b d - max a c) := le_antisymm hle2 hle1
  rw [Measure.real, heq, ENNReal.toReal_ofReal']

private lemma volume_real_Iio_inter_Ioc (y c d : ℝ) :
    volume.real (Iio y ∩ Ioc c d) = max (min y d - c) 0 := by
  have hsub1 : Ioo c (min y d) ⊆ Iio y ∩ Ioc c d := by
    intro u hu
    exact ⟨hu.2.trans_le (min_le_left y d), hu.1, hu.2.le.trans (min_le_right y d)⟩
  have hsub2 : Iio y ∩ Ioc c d ⊆ Ioc c (min y d) := by
    intro u hu
    exact ⟨hu.2.1, le_min hu.1.le hu.2.2⟩
  have hle1 : volume (Ioo c (min y d)) ≤ volume (Iio y ∩ Ioc c d) := measure_mono hsub1
  have hle2 : volume (Iio y ∩ Ioc c d) ≤ volume (Ioc c (min y d)) := measure_mono hsub2
  rw [Real.volume_Ioo] at hle1
  rw [Real.volume_Ioc] at hle2
  have heq : volume (Iio y ∩ Ioc c d) = ENNReal.ofReal (min y d - c) := le_antisymm hle2 hle1
  rw [Measure.real, heq, ENNReal.toReal_ofReal']

private lemma cap_decomp_alg {t B g l : ℝ} (hg : g ≤ B) (htB : t ≤ B / 2) :
    B - g = max (min (t + l) B - g) 0 + min (B - g) (max (B / 2 - l) 0) +
      max (min (B - l) (B / 2) - max (g - l) t) 0 := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma height_capped_wt_bound {n : ℕ}
    {A₀ : Set (Space n)} {g : Space n → ℝ} {B t_star t C_sc : ℝ} {v : Space n}
    (hopen : IsOpen A₀) (hconv : Convex ℝ A₀)
    (hg_meas : Measurable g) (hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ B)
    (hg_conv : ConvexOn ℝ A₀ g) (hg_off : ∀ x, x ∉ A₀ → g x = B)
    (hC_sc_pos : 0 < C_sc)
    (hC_sc : ∀ (f : Space n → ℝ), (∀ x ∈ cube n, 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube n, ∀ y ∈ cube n, ∀ θ : ℝ, 0 < θ → θ < 1 →
        f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) • x + θ • y)) →
      Integrable f (cubeProb n) → 0 < (∫ x, f x ∂(cubeProb n)) →
      -C_sc * (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) / (∫ x, f x ∂(cubeProb n)) ≤
        -(∫ x, totalScore x * f x ∂(cubeProb n)))
    (ht_star_pos : 0 < t_star) (ht_le : t ≤ t_star)
    (hv_sq : sqNorm v ≤ (600 * (t_star + 1)) ^ 2)
    (hfoc : ∀ i : Fin n, (∫ x, x i * w_fun A₀ g t v x ∂(cubeProb n)) = 0)
    (hEw_ge : 1 / B ≤ ∫ x, w_fun A₀ g t v x ∂(cubeProb n))
    (hB_1 : 4 ≤ B) (hB_2 : 2 * t_star ≤ B)
    (hB_3 : 16 * (600 * (t_star + 1)) ^ 3 ≤ B)
    (hB_4 : 128 * C_sc * (600 * (t_star + 1)) ^ 6 ≤ B ^ 2) :
    -(Real.log (Real.exp 1 * B) / B) ≤
      -(∫ x, totalScore x * max (min (t + dot v x) B - g x) 0 ∂(cubeProb n)) := by
  let wt : Space n → ℝ := fun x => max (min (t + dot v x) B - g x) 0
  change -(Real.log (Real.exp 1 * B) / B) ≤ -(∫ x, totalScore x * wt x ∂(cubeProb n))
  haveI := cubeProb_isProbabilityMeasure n
  set M_v := 600 * (t_star + 1)
  have hMv_pos : 0 < M_v := by positivity
  have hB_pos : 0 < B := by linarith
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  have hg0_nn : ∀ x, 0 ≤ g x := fun x => (hg_bd x).1
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * B) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hB_pos.ne', Real.log_exp]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)]
  have hwt_meas : Measurable wt :=
    ((((measurable_const.add (continuous_dot v).measurable).min measurable_const).sub hg_meas).max measurable_const)
  have hwt_bd : ∀ x, 0 ≤ wt x ∧ wt x ≤ B := fun x =>
    ⟨le_max_right _ _, max_le (by linarith [min_le_right (t + dot v x) B, hg0_nn x]) hB_pos.le⟩
  have hmin_conc : ∀ (x y : Space n) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * min (t + dot v x) B + b * min (t + dot v y) B ≤ min (t + dot v (a • x + b • y)) B := by
    intro x y a b ha hb hab
    rw [dot_add_right, dot_smul_right, dot_smul_right]
    refine le_min ?_ ?_
    · have ht_eq : t + (a * dot v x + b * dot v y) = a * (t + dot v x) + b * (t + dot v y) := by
        linear_combination -t * hab
      rw [ht_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · calc a * min (t + dot v x) B + b * min (t + dot v y) B
          ≤ a * B + b * B :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = B := by linear_combination B * hab
  let Swt : Set (Space n) := {x ∈ A₀ | g x < min (t + dot v x) B}
  have hSwt_conv : Convex ℝ Swt := by
    intro x hx y hy a b ha hb hab
    have hcg := hg_conv.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hcg
    have hx2 : g x < min (t + dot v x) B := hx.2
    have hy2 : g y < min (t + dot v y) B := hy.2
    have hmc := hmin_conc x y a b ha hb hab
    refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
    have hlt := convex_combo_lt ha hb hab (show g x - min (t + dot v x) B < 0 by linarith)
      (show g y - min (t + dot v y) B < 0 by linarith)
    linarith
  have hwt_lc : ∀ x ∈ cube n, ∀ y ∈ cube n, ∀ θ : ℝ, 0 < θ → θ < 1 →
      wt x ^ (1 - θ) * wt y ^ θ ≤ wt ((1 - θ) • x + θ • y) := by
    refine logConcave_of_concaveOn_pos (S := Swt) (fun x _ => (hwt_bd x).1) ?_ ?_
    · refine ⟨hSwt_conv, fun x hx y hy a b ha hb hab => ?_⟩
      have hxy : a • x + b • y ∈ Swt := hSwt_conv hx hy ha hb hab
      have hx2 : g x < min (t + dot v x) B := hx.2
      have hy2 : g y < min (t + dot v y) B := hy.2
      have hxy2 : g (a • x + b • y) < min (t + dot v (a • x + b • y)) B := hxy.2
      simp only [wt, smul_eq_mul, max_eq_left (sub_nonneg.mpr hx2.le),
        max_eq_left (sub_nonneg.mpr hy2.le), max_eq_left (sub_nonneg.mpr hxy2.le)]
      have hcg := hg_conv.2 hx.1 hy.1 ha hb hab
      simp only [smul_eq_mul] at hcg
      linarith [hmin_conc x y a b ha hb hab]
    · intro x _ hxS
      dsimp only [wt]
      by_cases hxA : x ∈ A₀
      · have hge : min (t + dot v x) B ≤ g x := by
          by_contra hlt; exact hxS ⟨hxA, not_le.mp hlt⟩
        exact max_eq_right (by linarith)
      · rw [hg_off x hxA]
        exact max_eq_right (by linarith [min_le_right (t + dot v x) B])
  let d : Space n → ℝ := fun x => w_fun A₀ g t v x - wt x
  have hd_bd : ∀ x, 0 ≤ d x ∧ d x ≤ max (dot v x - B / 2) 0 := fun x => by
    dsimp only [d, wt, w_fun]
    by_cases hxA : x ∈ A₀
    · rw [indicator_of_mem hxA]
      constructor
      · have : min (t + dot v x) B - g x ≤ t + dot v x - g x := by linarith [min_le_left (t + dot v x) B]
        exact sub_nonneg.mpr (max_le_max_right 0 this)
      · rcases le_total (t + dot v x) B with h1 | h1
        · rw [min_eq_left h1, sub_self]; exact le_max_right _ _
        · rw [min_eq_right h1]
          have hle : max (t + dot v x - g x) 0 - max (B - g x) 0 ≤ t + dot v x - B := by
            rw [max_eq_left (sub_nonneg.mpr (hg_bd x).2),
              max_eq_left (by linarith [(hg_bd x).2] : 0 ≤ t + dot v x - g x)]; ring_nf; linarith
          exact hle.trans ((by linarith : t + dot v x - B ≤ dot v x - B / 2).trans (le_max_left _ _))
    · rw [indicator_of_notMem hxA, hg_off x hxA,
        max_eq_right (by linarith [min_le_right (t + dot v x) B]), sub_zero]
      exact ⟨le_rfl, le_max_right _ _⟩
  have hwt_int : Integrable wt (cubeProb n) :=
    integrable_of_bound_cubeProb hwt_meas.aestronglyMeasurable B fun x _ => by
      rw [abs_of_nonneg (hwt_bd x).1]; exact (hwt_bd x).2
  have hd_int : Integrable d (cubeProb n) := (w_fun_integrable hA₀m hg_meas hg0_nn t v).sub hwt_int
  have hd_sq_int : Integrable (fun x => (d x) ^ 2) (cubeProb n) :=
    integrable_of_bound_cubeProb
      (((w_fun_measurable hA₀m hg_meas t v).sub hwt_meas).pow_const 2).aestronglyMeasurable
      (((|t| + (n : ℝ) * ‖v‖) + B) ^ 2) fun x hx => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : d x ≤ (|t| + (n : ℝ) * ‖v‖) + B := by
          dsimp only [d]; linarith [w_fun_le_cube (A₀ := A₀) hg0_nn t v hx, (hwt_bd x).1]
        exact pow_le_pow_left₀ (hd_bd x).1 h1 2
  have hd_sq_le : (∫ x, (d x) ^ 2 ∂(cubeProb n)) ≤ 64 * M_v ^ 6 / B ^ 4 := by
    have hint_t2 : Integrable (fun x => (max (dot v x - B / 2) 0) ^ 2) (cubeProb n) :=
      integrable_of_bound_cubeProb
        ((((continuous_dot v).sub continuous_const).max continuous_const).pow 2).aestronglyMeasurable
        (((n : ℝ) * ‖v‖ + B / 2) ^ 2) fun x hx => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (le_max_right _ _)
            (max_le (by linarith [le_abs_self (dot v x), abs_dot_le_norm_cube v hx]) (by positivity)) 2
    have hmono := integral_mono hd_sq_int hint_t2 fun x =>
      pow_le_pow_left₀ (hd_bd x).1 (hd_bd x).2 2
    have htail := subgaussian_tail_pos_sq hMv_pos hv_sq (by linarith : 0 < B / 2)
    have hexp_le : Real.exp (-(B / 2) ^ 2 / (2 * M_v ^ 2)) ≤ 8 * M_v ^ 2 / B ^ 2 := by
      have harg : -(B / 2) ^ 2 / (2 * M_v ^ 2) = -(B ^ 2 / (8 * M_v ^ 2)) := by ring
      rw [harg]
      exact (exp_neg_le_inv (by positivity)).trans_eq (by field_simp [hB_pos.ne', hMv_pos.ne'])
    calc ∫ x, (d x) ^ 2 ∂(cubeProb n)
        ≤ 2 * (M_v ^ 2 / (B / 2)) ^ 2 * Real.exp (-(B / 2) ^ 2 / (2 * M_v ^ 2)) := hmono.trans htail
      _ ≤ 2 * (M_v ^ 2 / (B / 2)) ^ 2 * (8 * M_v ^ 2 / B ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 64 * M_v ^ 6 / B ^ 4 := by field_simp [hB_pos.ne']; ring
  have hd_mean_le : (∫ x, d x ∂(cubeProb n)) ≤ 1 / (2 * B) := by
    have hcs := sq_integral_le_integral_sq_prob hd_int hd_sq_int
    have hsq : (∫ x, d x ∂(cubeProb n)) ^ 2 ≤ (1 / (2 * B)) ^ 2 := by
      refine hcs.trans (hd_sq_le.trans ?_)
      rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos hB_pos 4) (by positivity)]
      have h1 : (16 * M_v ^ 3) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hB_3 2
      nlinarith [sq_nonneg B]
    have hnn : 0 ≤ ∫ x, d x ∂(cubeProb n) := integral_nonneg fun x => (hd_bd x).1
    nlinarith [div_pos one_pos (by linarith : 0 < 2 * B)]
  have hEwt_ge : 1 / (2 * B) ≤ ∫ x, wt x ∂(cubeProb n) := by
    have hsub_eq : (∫ x, d x ∂(cubeProb n)) =
        (∫ x, w_fun A₀ g t v x ∂(cubeProb n)) - ∫ x, wt x ∂(cubeProb n) :=
      integral_sub (w_fun_integrable hA₀m hg_meas hg0_nn t v) hwt_int
    have hhalf : 1 / B - 1 / (2 * B) = 1 / (2 * B) := by field_simp [hB_pos.ne']; ring
    linarith
  have hEwt_pos : 0 < ∫ x, wt x ∂(cubeProb n) := lt_of_lt_of_le (by positivity) hEwt_ge
  have hfm_wt : ∑ i : Fin n, (∫ x, x i * wt x ∂(cubeProb n)) ^ 2 ≤ 64 * M_v ^ 6 / B ^ 4 := by
    have hle_sq := first_moment_sqNorm_le_of_dual (f := wt) (R := Real.sqrt (64 * M_v ^ 6 / B ^ 4))
      (fun i => integrable_of_bound_cubeProb
        ((continuous_apply i).aestronglyMeasurable.mul hwt_meas.aestronglyMeasurable) B fun x hx => by
          rw [abs_mul, abs_of_nonneg (hwt_bd x).1]
          have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
          nlinarith [(hwt_bd x).1, (hwt_bd x).2])
      (Real.sqrt_nonneg _)
      (fun e he => by
        have hint_ew : Integrable (fun x => dot e x * w_fun A₀ g t v x) (cubeProb n) :=
          integrable_of_bound_cubeProb
            ((continuous_dot e).aestronglyMeasurable.mul (w_fun_measurable hA₀m hg_meas t v).aestronglyMeasurable)
            (((n : ℝ) * ‖e‖) * (|t| + (n : ℝ) * ‖v‖)) fun x hx => by
              rw [abs_mul, abs_of_nonneg (w_fun_nonneg _ _ _ _ _)]
              exact mul_le_mul (abs_dot_le_norm_cube e hx) (w_fun_le_cube hg0_nn t v hx)
                (w_fun_nonneg _ _ _ _ _) (by positivity)
        have hint_ewt : Integrable (fun x => dot e x * wt x) (cubeProb n) :=
          integrable_of_bound_cubeProb
            ((continuous_dot e).aestronglyMeasurable.mul hwt_meas.aestronglyMeasurable)
            (((n : ℝ) * ‖e‖) * B) fun x hx => by
              rw [abs_mul, abs_of_nonneg (hwt_bd x).1]
              exact mul_le_mul (abs_dot_le_norm_cube e hx) (hwt_bd x).2 (hwt_bd x).1 (by positivity)
        have hint_ed : Integrable (fun x => dot e x * d x) (cubeProb n) := by
          have hrew : (fun x => dot e x * d x) = fun x => dot e x * w_fun A₀ g t v x - dot e x * wt x := by
            ext x; dsimp only [d]; ring
          rw [hrew]; exact hint_ew.sub hint_ewt
        have hew0 : (∫ x, dot e x * w_fun A₀ g t v x ∂(cubeProb n)) = 0 := by
          have hfun : (fun x => dot e x * w_fun A₀ g t v x) =
              fun x => ∑ i : Fin n, e i * (x i * w_fun A₀ g t v x) := by
            ext x; simp only [dot, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          have hint_xw : ∀ i : Fin n, Integrable (fun x => x i * w_fun A₀ g t v x) (cubeProb n) := fun i =>
            integrable_of_bound_cubeProb
              ((continuous_apply i).aestronglyMeasurable.mul (w_fun_measurable hA₀m hg_meas t v).aestronglyMeasurable)
              (|t| + (n : ℝ) * ‖v‖) fun x hx => by
                rw [abs_mul, abs_of_nonneg (w_fun_nonneg _ _ _ _ _)]
                have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
                nlinarith [w_fun_le_cube (A₀ := A₀) hg0_nn t v hx, w_fun_nonneg A₀ g t v x]
          rw [hfun, integral_finset_sum_local Finset.univ (fun i x => e i * (x i * w_fun A₀ g t v x))
            (fun i _ => (hint_xw i).const_mul (e i))]
          simp_rw [integral_const_mul, hfoc, mul_zero, Finset.sum_const_zero]
        have hneg_eq : (∫ x, dot e x * wt x ∂(cubeProb n)) = -(∫ x, dot e x * d x ∂(cubeProb n)) := by
          have hrew : (fun x => dot e x * d x) = fun x => dot e x * w_fun A₀ g t v x - dot e x * wt x := by
            ext x; dsimp only [d]; ring
          rw [hrew, integral_sub hint_ew hint_ewt, hew0]; ring
        have hint_e2 : Integrable (fun x => (dot e x) ^ 2) (cubeProb n) :=
          integrable_of_bound_cubeProb ((continuous_dot e).pow 2).aestronglyMeasurable (((n : ℝ) * ‖e‖) ^ 2)
            fun x hx => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_norm_cube e hx) 2
        have hcs := sq_integral_mul_le hint_e2 hd_sq_int hint_ed
        rw [integral_dot_sq, he, mul_one] at hcs
        have hsq_le : (∫ x, dot e x * wt x ∂(cubeProb n)) ^ 2 ≤ (Real.sqrt (64 * M_v ^ 6 / B ^ 4)) ^ 2 := by
          rw [hneg_eq, neg_sq, Real.sq_sqrt (by positivity)]
          have hd_nn : 0 ≤ ∫ x, (d x) ^ 2 ∂(cubeProb n) := integral_nonneg fun _ => sq_nonneg _
          linarith
        nlinarith [Real.sqrt_nonneg (64 * M_v ^ 6 / B ^ 4)])
    rwa [Real.sq_sqrt (by positivity)] at hle_sq
  have hsc := hC_sc wt (fun x _ => (hwt_bd x).1) hwt_meas hwt_lc hwt_int hEwt_pos
  have hfrac_le : C_sc * (∑ i : Fin n, (∫ x, x i * wt x ∂(cubeProb n)) ^ 2) / (∫ x, wt x ∂(cubeProb n)) ≤
      Real.log (Real.exp 1 * B) / B := by
    calc C_sc * (∑ i : Fin n, (∫ x, x i * wt x ∂(cubeProb n)) ^ 2) / (∫ x, wt x ∂(cubeProb n))
        ≤ C_sc * (64 * M_v ^ 6 / B ^ 4) / (1 / (2 * B)) := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hfm_wt hC_sc_pos.le)
            (by positivity) hEwt_ge
      _ = 128 * C_sc * M_v ^ 6 / B ^ 3 := by field_simp [hB_pos.ne']; ring
      _ ≤ 1 / B := by
          rw [div_le_div_iff₀ (pow_pos hB_pos 3) hB_pos]; nlinarith
      _ ≤ Real.log (Real.exp 1 * B) / B := div_le_div_of_nonneg_right hlog_ge1 hB_pos.le
  linarith [show -C_sc * (∑ i : Fin n, (∫ x, x i * wt x ∂(cubeProb n)) ^ 2) / (∫ x, wt x ∂(cubeProb n)) =
    -(C_sc * (∑ i : Fin n, (∫ x, x i * wt x ∂(cubeProb n)) ^ 2) / (∫ x, wt x ∂(cubeProb n))) by ring]

private lemma height_capped_hh_bound {n : ℕ}
    {A₀ : Set (Space n)} {g : Space n → ℝ} {B t_star C_sc : ℝ} {v : Space n}
    (hconv : Convex ℝ A₀)
    (hg_meas : Measurable g) (hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ B)
    (hg_conv : ConvexOn ℝ A₀ g) (hg_off : ∀ x, x ∉ A₀ → g x = B)
    (hg_mean : (∫ x, g x ∂(cubeProb n)) = 1)
    (hC_sc_pos : 0 < C_sc)
    (hC_sc : ∀ (f : Space n → ℝ), (∀ x ∈ cube n, 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube n, ∀ y ∈ cube n, ∀ θ : ℝ, 0 < θ → θ < 1 →
        f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) • x + θ • y)) →
      Integrable f (cubeProb n) → 0 < (∫ x, f x ∂(cubeProb n)) →
      -C_sc * (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) / (∫ x, f x ∂(cubeProb n)) ≤
        -(∫ x, totalScore x * f x ∂(cubeProb n)))
    (ht_star_pos : 0 < t_star)
    (hv_sq : sqNorm v ≤ (600 * (t_star + 1)) ^ 2)
    (hB_1 : 4 ≤ B) (hB_5 : 4 * (1 + 600 * (t_star + 1)) ≤ B) :
    -(4 * C_sc * (3 + 600 * (t_star + 1)) ^ 2 * Real.log (Real.exp 1 * B) / B) ≤
      -(∫ x, totalScore x * min (B - g x) (max (B / 2 - dot v x) 0) ∂(cubeProb n)) := by
  let hh : Space n → ℝ := fun x => min (B - g x) (max (B / 2 - dot v x) 0)
  change -(4 * C_sc * (3 + 600 * (t_star + 1)) ^ 2 * Real.log (Real.exp 1 * B) / B) ≤
    -(∫ x, totalScore x * hh x ∂(cubeProb n))
  haveI := cubeProb_isProbabilityMeasure n
  set M_v := 600 * (t_star + 1)
  have hMv_pos : 0 < M_v := by positivity
  have hB_pos : 0 < B := by linarith
  have hg0_nn : ∀ x, 0 ≤ g x := fun x => (hg_bd x).1
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * B) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hB_pos.ne', Real.log_exp]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (Real.exp 1 * B)) :=
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt (Real.log (Real.exp 1 * B)) := Real.sqrt_le_sqrt hlog_ge1
  have hhh_meas : Measurable hh :=
    (measurable_const.sub hg_meas).min ((measurable_const.sub (continuous_dot v).measurable).max measurable_const)
  have hhh_bd : ∀ x, 0 ≤ hh x ∧ hh x ≤ B := fun x =>
    ⟨le_min (by linarith [(hg_bd x).2]) (le_max_right _ _), (min_le_left _ _).trans (by linarith [hg0_nn x])⟩
  let Shh : Set (Space n) := {x ∈ A₀ | g x < B ∧ dot v x < B / 2}
  have hShh_conv : Convex ℝ Shh := by
    intro x hx y hy a b ha hb hab
    have hcg := hg_conv.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hcg
    have hx21 : g x < B := hx.2.1
    have hy21 : g y < B := hy.2.1
    have hx22 : dot v x < B / 2 := hx.2.2
    have hy22 : dot v y < B / 2 := hy.2.2
    have hlin : dot v (a • x + b • y) = a * dot v x + b * dot v y := by
      rw [dot_add_right, dot_smul_right, dot_smul_right]
    refine ⟨hconv hx.1 hy.1 ha hb hab, ?_, ?_⟩
    · exact hcg.trans_lt (convex_combo_lt ha hb hab hx21 hy21)
    · rw [hlin]; exact convex_combo_lt ha hb hab hx22 hy22
  have hhh_lc : ∀ x ∈ cube n, ∀ y ∈ cube n, ∀ θ : ℝ, 0 < θ → θ < 1 →
      hh x ^ (1 - θ) * hh y ^ θ ≤ hh ((1 - θ) • x + θ • y) := by
    refine logConcave_of_concaveOn_pos (S := Shh) (fun x _ => (hhh_bd x).1) ?_ ?_
    · refine ⟨hShh_conv, fun x hx y hy a b ha hb hab => ?_⟩
      have hxy : a • x + b • y ∈ Shh := hShh_conv hx hy ha hb hab
      have hx22 : dot v x < B / 2 := hx.2.2
      have hy22 : dot v y < B / 2 := hy.2.2
      have hxy22 : dot v (a • x + b • y) < B / 2 := hxy.2.2
      have hcg := hg_conv.2 hx.1 hy.1 ha hb hab
      simp only [smul_eq_mul] at hcg
      have hlin : dot v (a • x + b • y) = a * dot v x + b * dot v y := by
        rw [dot_add_right, dot_smul_right, dot_smul_right]
      simp only [hh, smul_eq_mul, max_eq_left (sub_nonneg.mpr hx22.le),
        max_eq_left (sub_nonneg.mpr hy22.le), max_eq_left (sub_nonneg.mpr hxy22.le)]
      refine le_min ?_ ?_
      · have hBeq : B = a * B + b * B := by linear_combination -B * hab
        have h1 := mul_le_mul_of_nonneg_left (min_le_left (B - g x) (B / 2 - dot v x)) ha
        have h2 := mul_le_mul_of_nonneg_left (min_le_left (B - g y) (B / 2 - dot v y)) hb
        linarith
      · rw [hlin]
        have hBeq : B / 2 = a * (B / 2) + b * (B / 2) := by linear_combination -(B / 2) * hab
        have h1 := mul_le_mul_of_nonneg_left (min_le_right (B - g x) (B / 2 - dot v x)) ha
        have h2 := mul_le_mul_of_nonneg_left (min_le_right (B - g y) (B / 2 - dot v y)) hb
        linarith
    · intro x _ hxS
      dsimp only [hh]
      by_cases hxA : x ∈ A₀
      · have hor : B ≤ g x ∨ B / 2 ≤ dot v x := by
          by_contra h; push Not at h; exact hxS ⟨hxA, h.1, h.2⟩
        rcases hor with h1 | h2
        · have hge : g x = B := le_antisymm (hg_bd x).2 h1
          rw [hge, sub_self, min_eq_left (le_max_right _ _)]
        · rw [max_eq_right (by linarith), min_eq_right (by linarith [(hg_bd x).2])]
      · rw [hg_off x hxA, sub_self, min_eq_left (le_max_right _ _)]
  have hdiff_hh : ∀ x, |B / 2 - hh x| ≤ g x + |dot v x| := fun x => by
    dsimp only [hh]
    rw [abs_le]
    constructor
    · have h1 : min (B - g x) (max (B / 2 - dot v x) 0) ≤ max (B / 2 - dot v x) 0 := min_le_right _ _
      have h2 : max (B / 2 - dot v x) 0 ≤ B / 2 + |dot v x| :=
        max_le (by linarith [neg_le_abs (dot v x)]) (by linarith [abs_nonneg (dot v x)])
      linarith [hg0_nn x]
    · have h1 : B / 2 - g x - |dot v x| ≤ min (B - g x) (max (B / 2 - dot v x) 0) :=
        le_min (by linarith [abs_nonneg (dot v x)])
          ((by linarith [le_abs_self (dot v x), hg0_nn x] : B / 2 - g x - |dot v x| ≤ B / 2 - dot v x).trans (le_max_left _ _))
      linarith
  have hhh_int : Integrable hh (cubeProb n) :=
    integrable_of_bound_cubeProb hhh_meas.aestronglyMeasurable B fun x _ => by
      rw [abs_of_nonneg (hhh_bd x).1]; exact (hhh_bd x).2
  have hg_int : Integrable g (cubeProb n) :=
    integrable_of_bound_cubeProb hg_meas.aestronglyMeasurable B fun x _ => by
      rw [abs_of_nonneg (hg0_nn x)]; exact (hg_bd x).2
  have habs_v_int : Integrable (fun x => |dot v x|) (cubeProb n) :=
    integrable_of_bound_cubeProb (continuous_dot v).abs.aestronglyMeasurable ((n : ℝ) * ‖v‖)
      fun x hx => by rw [abs_abs]; exact abs_dot_le_norm_cube v hx
  have hEabsv_le : (∫ x, |dot v x| ∂(cubeProb n)) ≤ M_v := by
    have hint_v2 : Integrable (fun x => |dot v x| ^ 2) (cubeProb n) :=
      integrable_of_bound_cubeProb ((continuous_dot v).abs.pow 2).aestronglyMeasurable (((n : ℝ) * ‖v‖) ^ 2)
        fun x hx => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_norm_cube v hx) 2
    have hcs := sq_integral_le_integral_sq_prob habs_v_int hint_v2
    simp_rw [sq_abs] at hcs
    rw [integral_dot_sq] at hcs
    have hnn : 0 ≤ ∫ x, |dot v x| ∂(cubeProb n) := integral_nonneg fun _ => abs_nonneg _
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i)]
  have hEhh_ge : B / 4 ≤ ∫ x, hh x ∂(cubeProb n) := by
    have hpt : ∀ x, B / 2 - hh x ≤ g x + |dot v x| := fun x => (le_abs_self _).trans (hdiff_hh x)
    have hint_L : Integrable (fun x => B / 2 - hh x) (cubeProb n) := (integrable_const _).sub hhh_int
    have hint_R : Integrable (fun x => g x + |dot v x|) (cubeProb n) := hg_int.add habs_v_int
    have hmono := integral_mono hint_L hint_R hpt
    rw [integral_sub (integrable_const _) hhh_int, integral_add hg_int habs_v_int, hg_mean] at hmono
    simp only [integral_const, probReal_univ, one_smul] at hmono
    linarith
  have hEhh_pos : 0 < ∫ x, hh x ∂(cubeProb n) := lt_of_lt_of_le (by positivity) hEhh_ge
  have hfm_hh : ∑ i : Fin n, (∫ x, x i * hh x ∂(cubeProb n)) ^ 2 ≤
      ((3 + M_v) * Real.sqrt (Real.log (Real.exp 1 * B))) ^ 2 := by
    refine first_moment_sqNorm_le_of_dual (f := hh)
      (fun i => integrable_of_bound_cubeProb
        ((continuous_apply i).aestronglyMeasurable.mul hhh_meas.aestronglyMeasurable) B fun x hx => by
          rw [abs_mul, abs_of_nonneg (hhh_bd x).1]
          have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
          nlinarith [(hhh_bd x).1, (hhh_bd x).2])
      (by positivity)
      (fun e he => ?_)
    have hint_ehh : Integrable (fun x => dot e x * hh x) (cubeProb n) :=
      integrable_of_bound_cubeProb
        ((continuous_dot e).aestronglyMeasurable.mul hhh_meas.aestronglyMeasurable)
        (((n : ℝ) * ‖e‖) * B) fun x hx => by
          rw [abs_mul, abs_of_nonneg (hhh_bd x).1]
          exact mul_le_mul (abs_dot_le_norm_cube e hx) (hhh_bd x).2 (hhh_bd x).1 (by positivity)
    have hint_eB : Integrable (fun x => dot e x * (B / 2)) (cubeProb n) :=
      (integrable_of_bound_cubeProb (continuous_dot e).aestronglyMeasurable ((n : ℝ) * ‖e‖)
        fun x hx => abs_dot_le_norm_cube e hx).mul_const (B / 2)
    have hrew : (∫ x, dot e x * hh x ∂(cubeProb n)) =
        ∫ x, -(dot e x * (B / 2 - hh x)) ∂(cubeProb n) := by
      have hfun : (fun x => -(dot e x * (B / 2 - hh x))) = fun x => dot e x * hh x - dot e x * (B / 2) := by
        ext x; ring
      rw [hfun, integral_sub hint_ehh hint_eB, integral_mul_const, integral_dot_eq_zero, zero_mul, sub_zero]
    rw [hrew]
    have hpt : ∀ x, -(dot e x * (B / 2 - hh x)) ≤ |dot e x| * g x + |dot e x| * |dot v x| := fun x => by
      calc -(dot e x * (B / 2 - hh x)) ≤ |-(dot e x * (B / 2 - hh x))| := le_abs_self _
        _ = |dot e x| * |B / 2 - hh x| := by rw [abs_neg, abs_mul]
        _ ≤ |dot e x| * (g x + |dot v x|) := mul_le_mul_of_nonneg_left (hdiff_hh x) (abs_nonneg _)
        _ = |dot e x| * g x + |dot e x| * |dot v x| := by ring
    have hint_eg : Integrable (fun x => |dot e x| * g x) (cubeProb n) :=
      integrable_of_bound_cubeProb ((continuous_dot e).abs.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
        (((n : ℝ) * ‖e‖) * B) fun x hx => by
          rw [abs_mul, abs_abs, abs_of_nonneg (hg0_nn x)]
          exact mul_le_mul (abs_dot_le_norm_cube e hx) (hg_bd x).2 (hg0_nn x) (by positivity)
    have hint_ev : Integrable (fun x => |dot e x| * |dot v x|) (cubeProb n) :=
      integrable_of_bound_cubeProb
        ((continuous_dot e).abs.aestronglyMeasurable.mul (continuous_dot v).abs.aestronglyMeasurable)
        (((n : ℝ) * ‖e‖) * ((n : ℝ) * ‖v‖)) fun x hx => by
          rw [abs_mul, abs_abs, abs_abs]
          exact mul_le_mul (abs_dot_le_norm_cube e hx) (abs_dot_le_norm_cube v hx) (abs_nonneg _) (by positivity)
    have hint_L : Integrable (fun x => -(dot e x * (B / 2 - hh x))) (cubeProb n) := by
      have hfun : (fun x => -(dot e x * (B / 2 - hh x))) = fun x => dot e x * hh x - dot e x * (B / 2) := by
        ext x; ring
      rw [hfun]; exact hint_ehh.sub hint_eB
    have hint_R : Integrable (fun x => |dot e x| * g x + |dot e x| * |dot v x|) (cubeProb n) :=
      hint_eg.add hint_ev
    have hmono := integral_mono hint_L hint_R hpt
    rw [integral_add hint_eg hint_ev] at hmono
    have h1 := subgaussian_first_moment_bound (by linarith : (1 : ℝ) ≤ B) hg_meas (fun x _ => hg_bd x)
      hg_mean.le he
    have h2 : (∫ x, |dot e x| * |dot v x| ∂(cubeProb n)) ≤ M_v := by
      have hint_e2 : Integrable (fun x => |dot e x| ^ 2) (cubeProb n) :=
        integrable_of_bound_cubeProb ((continuous_dot e).abs.pow 2).aestronglyMeasurable (((n : ℝ) * ‖e‖) ^ 2)
          fun x hx => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_norm_cube e hx) 2
      have hint_v2 : Integrable (fun x => |dot v x| ^ 2) (cubeProb n) :=
        integrable_of_bound_cubeProb ((continuous_dot v).abs.pow 2).aestronglyMeasurable (((n : ℝ) * ‖v‖) ^ 2)
          fun x hx => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_norm_cube v hx) 2
      have hcs := sq_integral_mul_le hint_e2 hint_v2 hint_ev
      simp_rw [sq_abs] at hcs
      rw [integral_dot_sq, integral_dot_sq, he] at hcs
      have hnn : 0 ≤ ∫ x, |dot e x| * |dot v x| ∂(cubeProb n) :=
        integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i)]
    have hMv_le : M_v ≤ M_v * Real.sqrt (Real.log (Real.exp 1 * B)) := by nlinarith
    linarith
  have hsc := hC_sc hh (fun x _ => (hhh_bd x).1) hhh_meas hhh_lc hhh_int hEhh_pos
  have hfrac_le : C_sc * (∑ i : Fin n, (∫ x, x i * hh x ∂(cubeProb n)) ^ 2) / (∫ x, hh x ∂(cubeProb n)) ≤
      4 * C_sc * (3 + M_v) ^ 2 * Real.log (Real.exp 1 * B) / B := by
    have hsq_eq : ((3 + M_v) * Real.sqrt (Real.log (Real.exp 1 * B))) ^ 2 =
        (3 + M_v) ^ 2 * Real.log (Real.exp 1 * B) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [hsq_eq] at hfm_hh
    calc C_sc * (∑ i : Fin n, (∫ x, x i * hh x ∂(cubeProb n)) ^ 2) / (∫ x, hh x ∂(cubeProb n))
        ≤ C_sc * ((3 + M_v) ^ 2 * Real.log (Real.exp 1 * B)) / (B / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hfm_hh hC_sc_pos.le)
            (by positivity) hEhh_ge
      _ = 4 * C_sc * (3 + M_v) ^ 2 * Real.log (Real.exp 1 * B) / B := by field_simp [hB_pos.ne']
  linarith [show -C_sc * (∑ i : Fin n, (∫ x, x i * hh x ∂(cubeProb n)) ^ 2) / (∫ x, hh x ∂(cubeProb n)) =
    -(C_sc * (∑ i : Fin n, (∫ x, x i * hh x ∂(cubeProb n)) ^ 2) / (∫ x, hh x ∂(cubeProb n))) by ring]

private lemma height_capped_interpolation {n : ℕ}
    {A₀ : Set (Space n)} {g : Space n → ℝ} {B δ t_star t C_sc : ℝ} {v : Space n}
    (hopen : IsOpen A₀) (hconv : Convex ℝ A₀) (hsub : A₀ ⊆ cube n)
    (hg_meas : Measurable g) (hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ B)
    (hg_conv : ConvexOn ℝ A₀ g) (hg_off : ∀ x, x ∉ A₀ → g x = B)
    (hg_mean : (∫ x, g x ∂(cubeProb n)) = 1)
    (hδ0 : 0 < δ) (hC_sc_pos : 0 < C_sc)
    (hC_sc : ∀ (f : Space n → ℝ), (∀ x ∈ cube n, 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube n, ∀ y ∈ cube n, ∀ θ : ℝ, 0 < θ → θ < 1 →
        f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) • x + θ • y)) →
      Integrable f (cubeProb n) → 0 < (∫ x, f x ∂(cubeProb n)) →
      -C_sc * (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) / (∫ x, f x ∂(cubeProb n)) ≤
        -(∫ x, totalScore x * f x ∂(cubeProb n)))
    (hnear : ∀ K : Set (Space n), Convex ℝ K → K ⊆ cube n → missingFrac K ≤ 2 * δ →
      missingFrac K ≤ missingTrace K)
    (ht_star_pos : 0 < t_star) (ht_le : t ≤ t_star)
    (hv_sq : sqNorm v ≤ (600 * (t_star + 1)) ^ 2)
    (hfoc : ∀ i : Fin n, (∫ x, x i * w_fun A₀ g t v x ∂(cubeProb n)) = 0)
    (hEw_ge : 1 / B ≤ ∫ x, w_fun A₀ g t v x ∂(cubeProb n))
    (hP_ge : 1 - δ ≤ (cubeProb n).real {x | 0 < w_fun A₀ g t v x})
    (hB_1 : 4 ≤ B) (hB_2 : 2 * t_star ≤ B)
    (hB_3 : 16 * (600 * (t_star + 1)) ^ 3 ≤ B)
    (hB_4 : 128 * C_sc * (600 * (t_star + 1)) ^ 6 ≤ B ^ 2)
    (hB_5 : 4 * (1 + 600 * (t_star + 1)) ≤ B)
    (hB_6 : 8 * (600 * (t_star + 1)) ^ 2 / δ ≤ B ^ 2) :
    (∫ x, max (g x - t - dot v x) 0 ∂(cubeProb n)) -
      (∫ x, max (g x - B / 2 - dot v x) 0 ∂(cubeProb n)) ≤
      (∫ x, totalScore x * g x ∂(cubeProb n)) +
        (1 + 4 * C_sc * (3 + 600 * (t_star + 1)) ^ 2) * Real.log (Real.exp 1 * B) / B := by
  haveI := cubeProb_isProbabilityMeasure n
  set M_v := 600 * (t_star + 1)
  have hMv_pos : 0 < M_v := by positivity
  have hB_pos : 0 < B := by linarith
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  have hg0_nn : ∀ x, 0 ≤ g x := fun x => (hg_bd x).1
  let wt : Space n → ℝ := fun x => max (min (t + dot v x) B - g x) 0
  let hh : Space n → ℝ := fun x => min (B - g x) (max (B / 2 - dot v x) 0)
  let Su : ℝ → Set (Space n) := fun u => {x ∈ A₀ | g x < u + dot v x ∧ u + dot v x < B}
  have hSu_meas : ∀ u, MeasurableSet (Su u) := fun u =>
    hA₀m.inter ((measurableSet_lt hg_meas (measurable_const.add (continuous_dot v).measurable)).inter
      (measurableSet_lt (measurable_const.add (continuous_dot v).measurable) measurable_const))
  have hSu_conv : ∀ u, Convex ℝ (Su u) := fun u => by
    intro x hx y hy a b ha hb hab
    have hlin : dot v (a • x + b • y) = a * dot v x + b * dot v y := by
      rw [dot_add_right, dot_smul_right, dot_smul_right]
    have hcg := hg_conv.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hcg
    have hx21 : g x < u + dot v x := hx.2.1
    have hy21 : g y < u + dot v y := hy.2.1
    have hx22 : u + dot v x < B := hx.2.2
    have hy22 : u + dot v y < B := hy.2.2
    refine ⟨hconv hx.1 hy.1 ha hb hab, ?_, ?_⟩
    · rw [hlin]
      have hlt := convex_combo_lt ha hb hab (show g x - dot v x < u by linarith) (show g y - dot v y < u by linarith)
      linarith
    · rw [hlin]
      have hlt := convex_combo_lt ha hb hab hx22 hy22
      have hu_eq : u = a * u + b * u := by linear_combination -u * hab
      linarith
  let E_cap : Set (Space n × ℝ) := {p | p.1 ∈ A₀ ∧ g p.1 < p.2 + dot v p.1 ∧ p.2 + dot v p.1 < B}
  have hE_cap_m : MeasurableSet E_cap :=
    (hA₀m.preimage measurable_fst).inter
      ((measurableSet_lt (hg_meas.comp measurable_fst)
          (measurable_snd.add ((continuous_dot v).measurable.comp measurable_fst))).inter
        (measurableSet_lt (measurable_snd.add ((continuous_dot v).measurable.comp measurable_fst))
          measurable_const))
  have hpt_decomp : ∀ x,
      B - g x = wt x + hh x + ∫ u in Ioc t (B / 2), E_cap.indicator (fun _ => (1 : ℝ)) (x, u) := by
    intro x
    by_cases hxA : x ∈ A₀
    · have hrew : (fun u : ℝ => E_cap.indicator (fun _ => (1 : ℝ)) (x, u)) =
          (Ioo (g x - dot v x) (B - dot v x)).indicator (fun _ => (1 : ℝ)) := by
        ext u
        by_cases hu : g x - dot v x < u ∧ u < B - dot v x
        · have h1 : (x, u) ∈ E_cap := ⟨hxA, by linarith, by linarith⟩
          rw [indicator_of_mem h1, indicator_of_mem hu]
        · have h1 : (x, u) ∉ E_cap := fun hp => hu ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
          rw [indicator_of_notMem h1, indicator_of_notMem hu]
      rw [hrew, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        setIntegral_const, smul_eq_mul, mul_one, volume_real_Ioo_inter_Ioc]
      exact cap_decomp_alg (hg_bd x).2 (by linarith)
    · have hgx : g x = B := hg_off x hxA
      have hzero : (fun u : ℝ => E_cap.indicator (fun _ => (1 : ℝ)) (x, u)) = fun _ => 0 := by
        ext u; exact indicator_of_notMem (fun (hp : (x, u) ∈ E_cap) => hxA hp.1) _
      rw [hzero, integral_zero]
      dsimp only [wt, hh]
      rw [hgx, sub_self, min_eq_left (le_max_right _ _), max_eq_right (by linarith [min_le_right (t + dot v x) B])]
      ring
  have hwt_meas : Measurable wt :=
    ((((measurable_const.add (continuous_dot v).measurable).min measurable_const).sub hg_meas).max measurable_const)
  have hhh_meas : Measurable hh :=
    (measurable_const.sub hg_meas).min ((measurable_const.sub (continuous_dot v).measurable).max measurable_const)
  have hwt_bd : ∀ x, 0 ≤ wt x ∧ wt x ≤ B := fun x =>
    ⟨le_max_right _ _, max_le (by linarith [min_le_right (t + dot v x) B, hg0_nn x]) hB_pos.le⟩
  have hhh_bd : ∀ x, 0 ≤ hh x ∧ hh x ≤ B := fun x =>
    ⟨le_min (by linarith [(hg_bd x).2]) (le_max_right _ _), (min_le_left _ _).trans (by linarith [hg0_nn x])⟩
  have hfin_I : IsFiniteMeasure (volume.restrict (Ioc t (B / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let f_fub : Space n × ℝ → ℝ := fun p => (-totalScore p.1) * E_cap.indicator (fun _ => (1 : ℝ)) p
  have hf_fub_int : Integrable f_fub ((cubeProb n).prod (volume.restrict (Ioc t (B / 2)))) := by
    have hm : Measurable f_fub :=
      (continuous_totalScore.measurable.comp measurable_fst).neg.mul (measurable_const.indicator hE_cap_m)
    refine Integrable.of_bound hm.aestronglyMeasurable (2 * (n : ℝ)) ?_
    have hae_prod : ∀ᵐ p ∂((cubeProb n).prod (volume.restrict (Ioc t (B / 2)))), p.1 ∈ cube n := by
      rw [Measure.ae_prod_iff_ae_ae]
      · filter_upwards [ae_cubeProb_mem n] with x hx
        exact Eventually.of_forall fun _ => hx
      · exact (Witnesses.cube_symmBody n).compact.isClosed.measurableSet.preimage measurable_fst
    filter_upwards [hae_prod] with p hp
    rw [Real.norm_eq_abs]; dsimp only [f_fub]
    rw [abs_mul, abs_neg]
    by_cases hE : p ∈ E_cap
    · rw [indicator_of_mem hE, abs_one, mul_one]; exact abs_totalScore_le hp
    · rw [indicator_of_notMem hE, abs_zero, mul_zero]; positivity
  have hZ_decomp : (∫ x, totalScore x * g x ∂(cubeProb n)) =
      -(∫ x, totalScore x * wt x ∂(cubeProb n)) +
      -(∫ x, totalScore x * hh x ∂(cubeProb n)) +
      ∫ u in Ioc t (B / 2), missingTrace (Su u) := by
    have hint_Dg : Integrable (fun x => totalScore x * g x) (cubeProb n) :=
      integrable_of_bound_cubeProb (continuous_totalScore.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
        (2 * (n : ℝ) * B) fun x hx => by
          rw [abs_mul, abs_of_nonneg (hg0_nn x)]
          exact mul_le_mul (abs_totalScore_le hx) (hg_bd x).2 (hg0_nn x) (by positivity)
    have hint_Dwt : Integrable (fun x => totalScore x * wt x) (cubeProb n) :=
      integrable_of_bound_cubeProb (continuous_totalScore.aestronglyMeasurable.mul hwt_meas.aestronglyMeasurable)
        (2 * (n : ℝ) * B) fun x hx => by
          rw [abs_mul, abs_of_nonneg (hwt_bd x).1]
          exact mul_le_mul (abs_totalScore_le hx) (hwt_bd x).2 (hwt_bd x).1 (by positivity)
    have hint_Dhh : Integrable (fun x => totalScore x * hh x) (cubeProb n) :=
      integrable_of_bound_cubeProb (continuous_totalScore.aestronglyMeasurable.mul hhh_meas.aestronglyMeasurable)
        (2 * (n : ℝ) * B) fun x hx => by
          rw [abs_mul, abs_of_nonneg (hhh_bd x).1]
          exact mul_le_mul (abs_totalScore_le hx) (hhh_bd x).2 (hhh_bd x).1 (by positivity)
    have hint_DB : Integrable (fun x => totalScore x * B) (cubeProb n) :=
      (integrable_of_bound_cubeProb continuous_totalScore.aestronglyMeasurable (2 * (n : ℝ))
        fun x hx => abs_totalScore_le hx).mul_const B
    have hZ_eq_T : (∫ x, totalScore x * g x ∂(cubeProb n)) =
        ∫ x, (-totalScore x) * (B - g x) ∂(cubeProb n) := by
      have hfun : (fun x => (-totalScore x) * (B - g x)) = fun x => totalScore x * g x - totalScore x * B := by
        ext x; ring
      rw [hfun, integral_sub hint_Dg hint_DB, integral_mul_const, integral_totalScore_cubeProb, zero_mul, sub_zero]
    rw [hZ_eq_T]
    have hpt_mul : ∀ x, (-totalScore x) * (B - g x) =
        (-(totalScore x * wt x) + -(totalScore x * hh x)) +
          ∫ u in Ioc t (B / 2), f_fub (x, u) := fun x => by
      rw [hpt_decomp x, mul_add, mul_add]
      have hpull : (-totalScore x) * (∫ u in Ioc t (B / 2), E_cap.indicator (fun _ => (1 : ℝ)) (x, u)) =
          ∫ u in Ioc t (B / 2), f_fub (x, u) := by
        dsimp only [f_fub]; rw [← integral_const_mul]
      rw [hpull]; ring
    simp_rw [hpt_mul]
    have h1_neg : Integrable (fun x => -(totalScore x * wt x)) (cubeProb n) := hint_Dwt.neg
    have h2_neg : Integrable (fun x => -(totalScore x * hh x)) (cubeProb n) := hint_Dhh.neg
    have hint_12 : Integrable (fun x => -(totalScore x * wt x) + -(totalScore x * hh x)) (cubeProb n) :=
      h1_neg.add h2_neg
    rw [integral_add hint_12 hf_fub_int.integral_prod_left,
      integral_add h1_neg h2_neg, integral_neg, integral_neg,
      integral_integral_swap (f := fun x u => f_fub (x, u)) hf_fub_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rw [missingTrace_eq_neg_integral (hSu_meas u), ← integral_neg]
    congr 1; ext x; dsimp only [f_fub]
    by_cases h : x ∈ Su u
    · have hm : (x, u) ∈ E_cap := h
      rw [indicator_of_mem hm, indicator_of_mem h]; ring
    · have hm : (x, u) ∉ E_cap := h
      rw [indicator_of_notMem hm, indicator_of_notMem h]; ring
  have hT_wt := height_capped_wt_bound hopen hconv hg_meas hg_bd hg_conv hg_off hC_sc_pos hC_sc
    ht_star_pos ht_le hv_sq hfoc hEw_ge hB_1 hB_2 hB_3 hB_4
  have hT_hh := height_capped_hh_bound hconv hg_meas hg_bd hg_conv hg_off hg_mean hC_sc_pos hC_sc
    ht_star_pos hv_sq hB_1 hB_5
  -- Term 3: ∫ u in Ioc t (B/2), missingTrace (Su u) ≥ U - E[(g - B/2 - dot v)_+]
  have hT_slices : (∫ x, max (g x - t - dot v x) 0 ∂(cubeProb n)) -
      (∫ x, max (g x - B / 2 - dot v x) 0 ∂(cubeProb n)) ≤
      ∫ u in Ioc t (B / 2), missingTrace (Su u) := by
    let E_gt : Set (Space n × ℝ) := {p | p.2 + dot v p.1 < g p.1}
    have hE_gt_m : MeasurableSet E_gt :=
      measurableSet_lt (measurable_snd.add ((continuous_dot v).measurable.comp measurable_fst))
        (hg_meas.comp measurable_fst)
    let f_gt : Space n × ℝ → ℝ := E_gt.indicator (fun _ => (1 : ℝ))
    have hf_gt_int : Integrable f_gt ((cubeProb n).prod (volume.restrict (Ioc t (B / 2)))) :=
      Integrable.of_bound (measurable_const.indicator hE_gt_m).aestronglyMeasurable 1
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]; by_cases h : p ∈ E_gt <;> simp [f_gt, h])
    have hslice_le : ∀ u ∈ Ioc t (B / 2),
        (∫ x, f_gt (x, u) ∂(cubeProb n)) ≤ missingTrace (Su u) := by
      intro u hu
      have hSu_sub : Su u ⊆ cube n := fun x hx => hsub hx.1
      have hSu_nm : NullMeasurableSet (Su u) volume := (hSu_conv u).nullMeasurableSet (μ := volume)
      have hmiss_le : missingFrac (Su u) ≤ 2 * δ := by
        rw [missingFrac_eq_compl hSu_sub hSu_nm]
        have hsub_c : (Su u)ᶜ ⊆ {x | ¬ (0 < w_fun A₀ g t v x)} ∪ {x | B / 2 ≤ dot v x} := by
          intro x hx
          by_cases hw : 0 < w_fun A₀ g t v x
          · right
            by_contra hlt
            have hlt' : dot v x < B / 2 := not_le.mp hlt
            apply hx
            have hxA : x ∈ A₀ := by
              by_contra hnot; unfold w_fun at hw; rw [indicator_of_notMem hnot] at hw; exact lt_irrefl 0 hw
            have hgx : g x < t + dot v x := by
              unfold w_fun at hw; rw [indicator_of_mem hxA, lt_max_iff] at hw
              rcases hw with h | h
              · linarith
              · exact absurd h (lt_irrefl 0)
            exact ⟨hxA, by linarith [hu.1], by linarith [hu.2]⟩
          · left; exact hw
        have hw_compl : (cubeProb n).real {x | ¬ (0 < w_fun A₀ g t v x)} ≤ δ := by
          have hm : MeasurableSet {x | 0 < w_fun A₀ g t v x} :=
            measurableSet_lt measurable_const (w_fun_measurable hA₀m hg_meas t v)
          have hun := measure_add_measure_compl hm (μ := cubeProb n)
          rw [measure_univ] at hun
          have hadd := congrArg ENNReal.toReal hun
          rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hadd
          change (cubeProb n).real {x | 0 < w_fun A₀ g t v x} +
            (cubeProb n).real {x | ¬ (0 < w_fun A₀ g t v x)} = 1 at hadd
          linarith
        have htail_p : (cubeProb n).real {x | B / 2 ≤ dot v x} ≤ δ := by
          have ht := subgaussian_tail_prob hMv_pos hv_sq (by linarith : 0 < B / 2)
          have hexp_le : Real.exp (-(B / 2) ^ 2 / (2 * M_v ^ 2)) ≤ 8 * M_v ^ 2 / B ^ 2 := by
            have harg : -(B / 2) ^ 2 / (2 * M_v ^ 2) = -(B ^ 2 / (8 * M_v ^ 2)) := by ring
            rw [harg]
            exact (exp_neg_le_inv (by positivity)).trans_eq (by field_simp [hB_pos.ne', hMv_pos.ne'])
          have hdiv : 8 * M_v ^ 2 / B ^ 2 ≤ δ := by
            rw [div_le_iff₀ (pow_pos hB_pos 2)]
            have := (div_le_iff₀ hδ0).mp hB_6; linarith
          exact ht.trans (hexp_le.trans hdiv)
        calc (cubeProb n).real (Su u)ᶜ
            ≤ (cubeProb n).real ({x | ¬ (0 < w_fun A₀ g t v x)} ∪ {x | B / 2 ≤ dot v x}) :=
              measureReal_mono hsub_c (measure_ne_top _ _)
          _ ≤ (cubeProb n).real {x | ¬ (0 < w_fun A₀ g t v x)} + (cubeProb n).real {x | B / 2 ≤ dot v x} :=
              measureReal_union_le _ _
          _ ≤ δ + δ := add_le_add hw_compl htail_p
          _ = 2 * δ := by ring
      have htr_ge := hnear (Su u) (hSu_conv u) hSu_sub hmiss_le
      rw [missingFrac_eq_compl hSu_sub hSu_nm] at htr_ge
      have hrew : (fun x => f_gt (x, u)) = ({x | u + dot v x < g x}).indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases h : u + dot v x < g x
        · have hm : (x, u) ∈ E_gt := h
          rw [show f_gt (x, u) = 1 from indicator_of_mem hm _, indicator_of_mem h]
        · have hm : (x, u) ∉ E_gt := h
          rw [show f_gt (x, u) = 0 from indicator_of_notMem hm _, indicator_of_notMem h]
      have hmeas_gt : MeasurableSet {x : Space n | u + dot v x < g x} :=
        measurableSet_lt (continuous_const.add (continuous_dot v)).measurable hg_meas
      rw [hrew, integral_indicator hmeas_gt, setIntegral_const, smul_eq_mul, mul_one]
      have hsub_gt : {x | u + dot v x < g x} ⊆ (Su u)ᶜ := fun x hx hs => lt_asymm hx hs.2.1
      exact (measureReal_mono hsub_gt (measure_ne_top _ _)).trans htr_ge
    have htr_int : IntegrableOn (fun u => missingTrace (Su u)) (Ioc t (B / 2)) volume := by
      refine hf_fub_int.integral_prod_right.congr (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [missingTrace_eq_neg_integral (hSu_meas u), ← integral_neg]
      congr 1; ext x; dsimp only [f_fub]
      by_cases h : x ∈ Su u
      · have hm : (x, u) ∈ E_cap := h
        rw [indicator_of_mem hm, indicator_of_mem h]; ring
      · have hm : (x, u) ∉ E_cap := h
        rw [indicator_of_notMem hm, indicator_of_notMem h]; ring
    have hmono := setIntegral_mono_on hf_gt_int.integral_prod_right htr_int measurableSet_Ioc hslice_le
    rw [← integral_integral_swap (f := fun x u => f_gt (x, u)) hf_gt_int] at hmono
    have hinner : ∀ x, (∫ u in Ioc t (B / 2), f_gt (x, u)) =
        max (g x - t - dot v x) 0 - max (g x - B / 2 - dot v x) 0 := fun x => by
      have hrew : (fun u : ℝ => f_gt (x, u)) = (Iio (g x - dot v x)).indicator (fun _ => (1 : ℝ)) := by
        ext u
        by_cases h : u < g x - dot v x
        · have hm : (x, u) ∈ E_gt := by change u + dot v x < g x; linarith
          rw [show f_gt (x, u) = 1 from indicator_of_mem hm _, indicator_of_mem h]
        · have hm : (x, u) ∉ E_gt := fun hp => h (by linarith [show u + dot v x < g x from hp])
          rw [show f_gt (x, u) = 0 from indicator_of_notMem hm _, indicator_of_notMem h]
      rw [hrew, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        setIntegral_const, smul_eq_mul, mul_one, volume_real_Iio_inter_Ioc]
      have ht_half : t ≤ B / 2 := by linarith
      rcases le_total (g x - dot v x) t with h1 | h1
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]; ring
      · rcases le_total (g x - dot v x) (B / 2) with h2 | h2
        · rw [min_eq_left h2, max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_right (by linarith)]; ring
        · rw [min_eq_right h2, max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith)]; ring
    simp_rw [hinner] at hmono
    have hint_U1 : Integrable (fun x => max (g x - t - dot v x) 0) (cubeProb n) :=
      integrable_of_bound_cubeProb
        (((hg_meas.sub measurable_const).sub (continuous_dot v).measurable).max measurable_const).aestronglyMeasurable
        (B + |t| + (n : ℝ) * ‖v‖) fun x hx => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [(hg_bd x).2, neg_le_abs t, neg_le_abs (dot v x), abs_dot_le_norm_cube v hx])
            (by positivity)
    have hint_U2 : Integrable (fun x => max (g x - B / 2 - dot v x) 0) (cubeProb n) :=
      integrable_of_bound_cubeProb
        (((hg_meas.sub measurable_const).sub (continuous_dot v).measurable).max measurable_const).aestronglyMeasurable
        (B + B / 2 + (n : ℝ) * ‖v‖) fun x hx => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [(hg_bd x).2, neg_le_abs (dot v x), abs_dot_le_norm_cube v hx])
            (by positivity)
    rw [integral_sub hint_U1 hint_U2] at hmono
    exact hmono
  have hcomb : (1 + 4 * C_sc * (3 + M_v) ^ 2) * Real.log (Real.exp 1 * B) / B =
      Real.log (Real.exp 1 * B) / B + 4 * C_sc * (3 + M_v) ^ 2 * Real.log (Real.exp 1 * B) / B := by ring
  linarith

private lemma top_tail_bound {n : ℕ} (hn : 1 ≤ n)
    {A₀ : Set (Space n)} {g : Space n → ℝ} {B δ C_sc : ℝ}
    (hopen : IsOpen A₀) (hconv : Convex ℝ A₀) (hsub : A₀ ⊆ cube n)
    (hg_meas : Measurable g) (hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ B)
    (hg_conv : ConvexOn ℝ A₀ g) (hg_off : ∀ x, x ∉ A₀ → g x = B)
    (hg_mean : (∫ x, g x ∂(cubeProb n)) = 1)
    (hδ0 : 0 < δ) (hC_sc_pos : 0 < C_sc)
    (hC_sc : ∀ (f : Space n → ℝ), (∀ x ∈ cube n, 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube n, ∀ y ∈ cube n, ∀ θ : ℝ, 0 < θ → θ < 1 →
        f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) • x + θ • y)) →
      Integrable f (cubeProb n) → 0 < (∫ x, f x ∂(cubeProb n)) →
      -C_sc * (∑ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) ^ 2) / (∫ x, f x ∂(cubeProb n)) ≤
        -(∫ x, totalScore x * f x ∂(cubeProb n)))
    (hnear : ∀ K : Set (Space n), Convex ℝ K → K ⊆ cube n → missingFrac K ≤ 2 * δ →
      missingFrac K ≤ missingTrace K)
    (hB_8 : 8 ≤ B) (hB_2δ : 2 / δ ≤ B) :
    (∫ x, max (g x - B / 4) 0 ∂(cubeProb n)) ≤
      (∫ x, totalScore x * g x ∂(cubeProb n)) + 72 * C_sc * Real.log (Real.exp 1 * B) / B := by
  haveI := cubeProb_isProbabilityMeasure n
  set s := B / 4
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hB_pos : 0 < B := by linarith
  have hA₀m : MeasurableSet A₀ := hopen.measurableSet
  have hg0_nn : ∀ x, 0 ≤ g x := fun x => (hg_bd x).1
  have hg_int : Integrable g (cubeProb n) :=
    integrable_of_bound_cubeProb hg_meas.aestronglyMeasurable B fun x _ => by
      rw [abs_of_nonneg (hg0_nn x)]; exact (hg_bd x).2
  let gp : Space n → ℝ := fun x => max (g x - s) 0
  let gm : Space n → ℝ := fun x => max (s - g x) 0
  have hgp_meas : Measurable gp := (hg_meas.sub measurable_const).max measurable_const
  have hgm_meas : Measurable gm := (measurable_const.sub hg_meas).max measurable_const
  have hgp_bd : ∀ x, 0 ≤ gp x ∧ gp x ≤ B := fun x =>
    ⟨le_max_right _ _, max_le (by linarith [(hg_bd x).2]) hB_pos.le⟩
  have hgm_bd : ∀ x, 0 ≤ gm x ∧ gm x ≤ B := fun x =>
    ⟨le_max_right _ _, max_le (by dsimp only [s]; linarith [hg0_nn x]) hB_pos.le⟩
  have hZ_split : (∫ x, totalScore x * g x ∂(cubeProb n)) =
      (∫ x, totalScore x * gp x ∂(cubeProb n)) + -(∫ x, totalScore x * gm x ∂(cubeProb n)) := by
    have hpt : ∀ x, totalScore x * g x =
        (totalScore x * gp x - totalScore x * gm x) + totalScore x * s := fun x => by
      dsimp only [gp, gm]
      rcases le_total s (g x) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hint_Dgp : Integrable (fun x => totalScore x * gp x) (cubeProb n) :=
      integrable_of_bound_cubeProb (continuous_totalScore.aestronglyMeasurable.mul hgp_meas.aestronglyMeasurable)
        (2 * (n : ℝ) * B) fun x hx => by
          rw [abs_mul, abs_of_nonneg (hgp_bd x).1]
          exact mul_le_mul (abs_totalScore_le hx) (hgp_bd x).2 (hgp_bd x).1 (by positivity)
    have hint_Dgm : Integrable (fun x => totalScore x * gm x) (cubeProb n) :=
      integrable_of_bound_cubeProb (continuous_totalScore.aestronglyMeasurable.mul hgm_meas.aestronglyMeasurable)
        (2 * (n : ℝ) * B) fun x hx => by
          rw [abs_mul, abs_of_nonneg (hgm_bd x).1]
          exact mul_le_mul (abs_totalScore_le hx) (hgm_bd x).2 (hgm_bd x).1 (by positivity)
    have hint_Ds : Integrable (fun x => totalScore x * s) (cubeProb n) :=
      (integrable_of_bound_cubeProb continuous_totalScore.aestronglyMeasurable (2 * (n : ℝ))
        fun x hx => abs_totalScore_le hx).mul_const s
    simp_rw [hpt]
    have h12 : Integrable (fun x => totalScore x * gp x - totalScore x * gm x) (cubeProb n) :=
      hint_Dgp.sub hint_Dgm
    rw [integral_add h12 hint_Ds, integral_sub hint_Dgp hint_Dgm, integral_mul_const,
      integral_totalScore_cubeProb, zero_mul, add_zero, sub_eq_add_neg]
  -- Part 1: ∫ totalScore * gp ≥ ∫ gp via Fubini on Ioc s B
  have hpart1 : (∫ x, gp x ∂(cubeProb n)) ≤ ∫ x, totalScore x * gp x ∂(cubeProb n) := by
    let E_r : Set (Space n × ℝ) := {p | p.2 ≤ g p.1}
    have hE_r_m : MeasurableSet E_r := measurableSet_le measurable_snd (hg_meas.comp measurable_fst)
    have hfin_I : IsFiniteMeasure (volume.restrict (Ioc s B)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    let f1 : Space n × ℝ → ℝ := E_r.indicator (fun _ => (1 : ℝ))
    let f2 : Space n × ℝ → ℝ := fun p => totalScore p.1 * E_r.indicator (fun _ => (1 : ℝ)) p
    have hf1_int : Integrable f1 ((cubeProb n).prod (volume.restrict (Ioc s B))) :=
      Integrable.of_bound (measurable_const.indicator hE_r_m).aestronglyMeasurable 1
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]; by_cases h : p ∈ E_r <;> simp [f1, h])
    have hf2_int : Integrable f2 ((cubeProb n).prod (volume.restrict (Ioc s B))) := by
      have hm : Measurable f2 :=
        (continuous_totalScore.measurable.comp measurable_fst).mul (measurable_const.indicator hE_r_m)
      refine Integrable.of_bound hm.aestronglyMeasurable (2 * (n : ℝ)) ?_
      have hae_prod : ∀ᵐ p ∂((cubeProb n).prod (volume.restrict (Ioc s B))), p.1 ∈ cube n := by
        rw [Measure.ae_prod_iff_ae_ae]
        · filter_upwards [ae_cubeProb_mem n] with x hx
          exact Eventually.of_forall fun _ => hx
        · exact (Witnesses.cube_symmBody n).compact.isClosed.measurableSet.preimage measurable_fst
      filter_upwards [hae_prod] with p hp
      rw [Real.norm_eq_abs]; dsimp only [f2]
      rw [abs_mul]
      by_cases hE : p ∈ E_r
      · rw [indicator_of_mem hE, abs_one, mul_one]; exact abs_totalScore_le hp
      · rw [indicator_of_notMem hE, abs_zero, mul_zero]; positivity
    have hgp_eq : ∀ x, gp x = ∫ r in Ioc s B, f1 (x, r) := fun x => by
      have hrew : (fun r : ℝ => f1 (x, r)) = (Iic (g x)).indicator (fun _ => (1 : ℝ)) := by
        ext r; by_cases h : r ≤ g x
        · have hm : (x, r) ∈ E_r := h
          rw [show f1 (x, r) = 1 from indicator_of_mem hm _, indicator_of_mem h]
        · have hm : (x, r) ∉ E_r := h
          rw [show f1 (x, r) = 0 from indicator_of_notMem hm _, indicator_of_notMem h]
      rw [hrew, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        setIntegral_const, smul_eq_mul, mul_one]
      have hinter : Iic (g x) ∩ Ioc s B = Ioc s (g x) := by
        ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans (hg_bd x).2⟩⟩
      rw [hinter, Real.volume_real_Ioc]
    have hDgp_eq : ∀ x, totalScore x * gp x = ∫ r in Ioc s B, f2 (x, r) := fun x => by
      rw [hgp_eq x]; dsimp only [f1, f2]; rw [← integral_const_mul]
    have hslice_le : ∀ r ∈ Ioc s B, (∫ x, f1 (x, r) ∂(cubeProb n)) ≤ ∫ x, f2 (x, r) ∂(cubeProb n) := by
      intro r hr
      let Kr : Set (Space n) := {x ∈ A₀ | g x < r}
      have hKr_conv : Convex ℝ Kr := by
        intro x hx y hy a b ha hb hab
        have hcg := hg_conv.2 hx.1 hy.1 ha hb hab
        simp only [smul_eq_mul] at hcg
        have hx2 : g x < r := hx.2
        have hy2 : g y < r := hy.2
        refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
        exact hcg.trans_lt (convex_combo_lt ha hb hab hx2 hy2)
      have hKr_sub : Kr ⊆ cube n := fun x hx => hsub hx.1
      have hKr_m : MeasurableSet Kr := hA₀m.inter (measurableSet_lt hg_meas measurable_const)
      have hKr_compl : Krᶜ = {x | r ≤ g x} := by
        ext x; simp only [Kr, mem_compl_iff, mem_ofPred_eq]
        constructor
        · intro h
          by_cases hxA : x ∈ A₀
          · exact not_lt.mp fun hlt => h ⟨hxA, hlt⟩
          · rw [hg_off x hxA]; exact hr.2
        · intro h ⟨_, hlt⟩; exact not_lt.mpr h hlt
      have hmiss_le : missingFrac Kr ≤ 2 * δ := by
        rw [missingFrac_eq_compl hKr_sub hKr_m.nullMeasurableSet, hKr_compl]
        have hr_pos : 0 < r := hs_pos.trans hr.1
        have hmarkov : r * (cubeProb n).real {x | r ≤ g x} ≤ ∫ x, g x ∂(cubeProb n) := by
          have hpt : ∀ x, ({x | r ≤ g x}).indicator (fun _ => r) x ≤ g x := fun x => by
            by_cases h : r ≤ g x
            · rw [indicator_of_mem h]; exact h
            · rw [indicator_of_notMem h]; exact hg0_nn x
          have hmono := integral_mono ((integrable_const r).indicator (measurableSet_le measurable_const hg_meas))
            hg_int hpt
          rw [integral_indicator (measurableSet_le measurable_const hg_meas), setIntegral_const,
            smul_eq_mul, mul_comm] at hmono
          exact hmono
        rw [hg_mean] at hmarkov
        have hle1 : (cubeProb n).real {x | r ≤ g x} ≤ 1 / r := (le_div_iff₀ hr_pos).mpr (by linarith)
        have hle2 : 1 / r ≤ 1 / s := one_div_le_one_div_of_le hs_pos hr.1.le
        have hle3 : 1 / s ≤ 2 * δ := by
          dsimp only [s]; rw [div_le_iff₀ (by linarith : 0 < B / 4)]
          have := (div_le_iff₀ hδ0).mp hB_2δ; linarith
        exact hle1.trans (hle2.trans hle3)
      have htr_ge := hnear Kr hKr_conv hKr_sub hmiss_le
      rw [missingFrac_eq_compl hKr_sub hKr_m.nullMeasurableSet,
        missingTrace_eq_compl_integral hKr_m, hKr_compl] at htr_ge
      have h1_eq : (∫ x, f1 (x, r) ∂(cubeProb n)) = (cubeProb n).real {x | r ≤ g x} := by
        have hrew : (fun x => f1 (x, r)) = ({x | r ≤ g x}).indicator (fun _ => (1 : ℝ)) := by
          ext x; by_cases h : r ≤ g x
          · have hm : (x, r) ∈ E_r := h
            rw [show f1 (x, r) = 1 from indicator_of_mem hm _, indicator_of_mem h]
          · have hm : (x, r) ∉ E_r := h
            rw [show f1 (x, r) = 0 from indicator_of_notMem hm _, indicator_of_notMem h]
        rw [hrew, integral_indicator (measurableSet_le measurable_const hg_meas), setIntegral_const,
          smul_eq_mul, mul_one]
      have h2_eq : (∫ x, f2 (x, r) ∂(cubeProb n)) = ∫ x, ({x | r ≤ g x}).indicator totalScore x ∂(cubeProb n) := by
        congr 1; ext x; dsimp only [f2]
        by_cases h : r ≤ g x
        · have hm : (x, r) ∈ E_r := h
          rw [indicator_of_mem hm, indicator_of_mem h, mul_one]
        · have hm : (x, r) ∉ E_r := h
          rw [indicator_of_notMem hm, indicator_of_notMem h, mul_zero]
      rw [h1_eq, h2_eq]; exact htr_ge
    calc ∫ x, gp x ∂(cubeProb n)
        = ∫ x, (∫ r in Ioc s B, f1 (x, r)) ∂(cubeProb n) := by simp_rw [hgp_eq]
      _ = ∫ r in Ioc s B, (∫ x, f1 (x, r) ∂(cubeProb n)) :=
          integral_integral_swap (f := fun x r => f1 (x, r)) hf1_int
      _ ≤ ∫ r in Ioc s B, (∫ x, f2 (x, r) ∂(cubeProb n)) :=
          setIntegral_mono_on hf1_int.integral_prod_right hf2_int.integral_prod_right measurableSet_Ioc hslice_le
      _ = ∫ x, (∫ r in Ioc s B, f2 (x, r)) ∂(cubeProb n) :=
          (integral_integral_swap (f := fun x r => f2 (x, r)) hf2_int).symm
      _ = ∫ x, totalScore x * gp x ∂(cubeProb n) := by simp_rw [hDgp_eq]
  -- Part 2: -(∫ totalScore * gm) ≥ -72 * C_sc * log(e * B) / B
  have hpart2 : -(72 * C_sc * Real.log (Real.exp 1 * B) / B) ≤ -(∫ x, totalScore x * gm x ∂(cubeProb n)) := by
    let Sgm : Set (Space n) := {x ∈ A₀ | g x < s}
    have hgm_lc : ∀ x ∈ cube n, ∀ y ∈ cube n, ∀ θ : ℝ, 0 < θ → θ < 1 →
        gm x ^ (1 - θ) * gm y ^ θ ≤ gm ((1 - θ) • x + θ • y) := by
      refine logConcave_of_concaveOn_pos (S := Sgm) (fun x _ => (hgm_bd x).1) ?_ ?_
      · refine ⟨?_, ?_⟩
        · intro x hx y hy a b ha hb hab
          have hcg := hg_conv.2 hx.1 hy.1 ha hb hab
          simp only [smul_eq_mul] at hcg
          refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith [hy.2]
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have ha1 : a = 1 := by linarith
              subst ha1; linarith [hx.2]
            · nlinarith [hx.2, hy.2]
        · intro x hx y hy a b ha hb hab
          have hcg := hg_conv.2 hx.1 hy.1 ha hb hab
          simp only [smul_eq_mul] at hcg
          have hxy : g (a • x + b • y) < s := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              subst hb1; linarith [hy.2]
            · rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have ha1 : a = 1 := by linarith
                subst ha1; linarith [hx.2]
              · nlinarith [hx.2, hy.2]
          simp only [gm, smul_eq_mul, max_eq_left (sub_nonneg.mpr hx.2.le),
            max_eq_left (sub_nonneg.mpr hy.2.le), max_eq_left (sub_nonneg.mpr hxy.le)]
          have : s = a * s + b * s := by linear_combination -s * hab
          linarith
      · intro x _ hxS
        dsimp only [gm]
        by_cases hxA : x ∈ A₀
        · have hge : s ≤ g x := by by_contra hlt; exact hxS ⟨hxA, not_le.mp hlt⟩
          exact max_eq_right (by linarith)
        · rw [hg_off x hxA]; exact max_eq_right (by dsimp only [s]; linarith)
    have hgm_int : Integrable gm (cubeProb n) :=
      integrable_of_bound_cubeProb hgm_meas.aestronglyMeasurable B fun x _ => by
        rw [abs_of_nonneg (hgm_bd x).1]; exact (hgm_bd x).2
    have hEgm_ge : B / 8 ≤ ∫ x, gm x ∂(cubeProb n) := by
      have hpt : ∀ x, s - g x ≤ gm x := fun x => le_max_left _ _
      have hint_L : Integrable (fun x => s - g x) (cubeProb n) := (integrable_const s).sub hg_int
      have hmono := integral_mono hint_L hgm_int hpt
      rw [integral_sub (integrable_const s) hg_int, hg_mean] at hmono
      simp only [integral_const, probReal_univ, one_smul] at hmono
      dsimp only [s] at hmono; linarith
    have hEgm_pos : 0 < ∫ x, gm x ∂(cubeProb n) := lt_of_lt_of_le (by positivity) hEgm_ge
    have hfm_gm : ∑ i : Fin n, (∫ x, x i * gm x ∂(cubeProb n)) ^ 2 ≤
        (3 * Real.sqrt (Real.log (Real.exp 1 * B))) ^ 2 := by
      refine first_moment_sqNorm_le_of_dual (f := gm)
        (fun i => integrable_of_bound_cubeProb
          ((continuous_apply i).aestronglyMeasurable.mul hgm_meas.aestronglyMeasurable) B fun x hx => by
            rw [abs_mul, abs_of_nonneg (hgm_bd x).1]
            have hxi : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
            nlinarith [(hgm_bd x).1, (hgm_bd x).2])
        (by positivity)
        (fun e he => ?_)
      let gmin : Space n → ℝ := fun x => min s (g x)
      have hgmin_eq : ∀ x, gm x = s - gmin x := fun x => by
        dsimp only [gm, gmin]
        rcases le_total (g x) s with h | h
        · rw [max_eq_left (by linarith), min_eq_right h]
        · rw [max_eq_right (by linarith), min_eq_left h]; ring
      have hgmin_meas : Measurable gmin := measurable_const.min hg_meas
      have hgmin_bd : ∀ x, 0 ≤ gmin x ∧ gmin x ≤ B := fun x =>
        ⟨le_min hs_pos.le (hg0_nn x), (min_le_right _ _).trans (hg_bd x).2⟩
      have hint_es : Integrable (fun x => dot e x * s) (cubeProb n) :=
        (integrable_of_bound_cubeProb (continuous_dot e).aestronglyMeasurable ((n : ℝ) * ‖e‖)
          fun x hx => abs_dot_le_norm_cube e hx).mul_const s
      have hint_egmin : Integrable (fun x => dot e x * gmin x) (cubeProb n) :=
        integrable_of_bound_cubeProb
          ((continuous_dot e).aestronglyMeasurable.mul hgmin_meas.aestronglyMeasurable)
          (((n : ℝ) * ‖e‖) * B) fun x hx => by
            rw [abs_mul, abs_of_nonneg (hgmin_bd x).1]
            exact mul_le_mul (abs_dot_le_norm_cube e hx) (hgmin_bd x).2 (hgmin_bd x).1 (by positivity)
      have hrew : (∫ x, dot e x * gm x ∂(cubeProb n)) = -(∫ x, dot e x * gmin x ∂(cubeProb n)) := by
        have hfun : (fun x => dot e x * gm x) = fun x => dot e x * s - dot e x * gmin x := by
          ext x; rw [hgmin_eq x]; ring
        rw [hfun, integral_sub hint_es hint_egmin, integral_mul_const, integral_dot_eq_zero, zero_mul, zero_sub]
      rw [hrew]
      have hgmin_int : Integrable gmin (cubeProb n) :=
        integrable_of_bound_cubeProb hgmin_meas.aestronglyMeasurable B fun x _ => by
          rw [abs_of_nonneg (hgmin_bd x).1]; exact (hgmin_bd x).2
      have hgmin_mean : (∫ x, gmin x ∂(cubeProb n)) ≤ 1 := by
        rw [← hg_mean]; exact integral_mono hgmin_int hg_int fun x => min_le_right _ _
      have hint_abs : Integrable (fun x => |dot e x| * gmin x) (cubeProb n) :=
        integrable_of_bound_cubeProb
          ((continuous_dot e).abs.aestronglyMeasurable.mul hgmin_meas.aestronglyMeasurable)
          (((n : ℝ) * ‖e‖) * B) fun x hx => by
            rw [abs_mul, abs_abs, abs_of_nonneg (hgmin_bd x).1]
            exact mul_le_mul (abs_dot_le_norm_cube e hx) (hgmin_bd x).2 (hgmin_bd x).1 (by positivity)
      have hle_abs : -(∫ x, dot e x * gmin x ∂(cubeProb n)) ≤ ∫ x, |dot e x| * gmin x ∂(cubeProb n) := by
        rw [← integral_neg]
        exact integral_mono hint_egmin.neg hint_abs fun x => by
          have : -(dot e x * gmin x) = (-dot e x) * gmin x := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (neg_le_abs _) (hgmin_bd x).1
      exact hle_abs.trans (subgaussian_first_moment_bound (by linarith : (1 : ℝ) ≤ B) hgmin_meas
        (fun x _ => hgmin_bd x) hgmin_mean he)
    have hsc := hC_sc gm (fun x _ => (hgm_bd x).1) hgm_meas hgm_lc hgm_int hEgm_pos
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 * B) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hB_pos.ne', Real.log_exp]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)]
    have hsq_eq : (3 * Real.sqrt (Real.log (Real.exp 1 * B))) ^ 2 = 9 * Real.log (Real.exp 1 * B) := by
      rw [mul_pow, Real.sq_sqrt hlog_nn]; ring
    rw [hsq_eq] at hfm_gm
    have hfrac_le : C_sc * (∑ i : Fin n, (∫ x, x i * gm x ∂(cubeProb n)) ^ 2) / (∫ x, gm x ∂(cubeProb n)) ≤
        72 * C_sc * Real.log (Real.exp 1 * B) / B := by
      calc C_sc * (∑ i : Fin n, (∫ x, x i * gm x ∂(cubeProb n)) ^ 2) / (∫ x, gm x ∂(cubeProb n))
          ≤ C_sc * (9 * Real.log (Real.exp 1 * B)) / (B / 8) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hfm_gm hC_sc_pos.le)
              (by positivity) hEgm_ge
        _ = 72 * C_sc * Real.log (Real.exp 1 * B) / B := by field_simp [hB_pos.ne']; ring
    linarith [show -C_sc * (∑ i : Fin n, (∫ x, x i * gm x ∂(cubeProb n)) ^ 2) / (∫ x, gm x ∂(cubeProb n)) =
      -(C_sc * (∑ i : Fin n, (∫ x, x i * gm x ∂(cubeProb n)) ^ 2) / (∫ x, gm x ∂(cubeProb n))) by ring]
  linarith

set_option maxHeartbeats 800000 in
/-- **Lemma 6.1 (§6 `lem:affine`).**
Given `Inputs.Goel278G` (via `theorem_1_3_proof`), there exist absolute constants `b₀ > 0`
and `C > 0` such that for every `n ≥ 1`, every convex `A ⊆ cube n`, and every measurable
`F : Space n → ℝ` with `0 ≤ F ≤ 1`, concave on `A`, and `0` off `A`, putting
`b = ∫ x, (1 - F x) ∂(cubeProb n)` and `S = ∫ x, totalScore x * (1 - F x) ∂(cubeProb n)`:
if `0 < b ≤ b₀`, there exist `d₀ : ℝ` and `β : Space n` such that
`(∫ x, |(1 - F x) - (d₀ + ∑ i, β i * x i)| ∂(cubeProb n)) ≤ C * max S 0 + C * b ^ 2 * Real.log (Real.exp 1 / b)`. -/
theorem lem_affine (hG : Inputs.Goel278G) :
    ∃ b₀ C : ℝ, 0 < b₀ ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (A : Set (Space n)) (F : Space n → ℝ),
        Convex ℝ A → A ⊆ cube n → Measurable F →
        (∀ x ∈ cube n, 0 ≤ F x ∧ F x ≤ 1) →
        ConcaveOn ℝ A F →
        (∀ x ∈ cube n, x ∉ A → F x = 0) →
        let b : ℝ := ∫ x, (1 - F x) ∂(cubeProb n)
        let S : ℝ := ∫ x, totalScore x * (1 - F x) ∂(cubeProb n)
        0 < b → b ≤ b₀ →
        ∃ (d₀ : ℝ) (β : Space n),
          (∫ x, |(1 - F x) - (d₀ + ∑ i : Fin n, β i * x i)| ∂(cubeProb n)) ≤
            C * max S 0 + C * b ^ 2 * Real.log (Real.exp 1 / b) := by
  classical
  obtain ⟨⟨C₁₃, hC₁₃_pos, h13⟩, _⟩ := RandomRestrict.theorem_1_3_proof hG
  obtain ⟨C_sc, hC_sc_pos, hC_sc⟩ := ScalarMarginals.cube_logConcave_trace_lower
  -- Fix absolute δ ∈ (0, 1/16] so that missingFrac K ≤ 2*δ → missingFrac K ≤ missingTrace K
  set M₁₃ := max C₁₃ 1
  have hM₁₃_ge1 : 1 ≤ M₁₃ := le_max_right _ _
  have hM₁₃_pos : 0 < M₁₃ := by linarith
  set δ := min (1 / 16 : ℝ) (1 / (2 * M₁₃ ^ 8))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 16 := min_le_left _ _
  have hnear_all : ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
      missingFrac K ≤ 2 * δ → missingFrac K ≤ missingTrace K := by
    intro n hn K hKc hKsub hle
    have h0 := h13 n hn K hKc hKsub
    have ha_nn : 0 ≤ missingFrac K := by
      rw [missingFrac, volFrac, vol, Measure.real]
      have hvol : volume K ≤ volume (cube n) := measure_mono hKsub
      have hfin : volume (cube n) ≠ ∞ := (Witnesses.cube_symmBody n).compact.measure_lt_top.ne
      have hto : (volume K).toReal ≤ (2 : ℝ) ^ n := by
        calc (volume K).toReal ≤ (volume (cube n)).toReal := ENNReal.toReal_mono hfin hvol
          _ = (2 : ℝ) ^ n := Witnesses.vol_cube n
      have : (volume K).toReal / (2 : ℝ) ^ n ≤ 1 := (div_le_one (by positivity)).mpr hto
      linarith
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · rw [← ha0, Real.zero_rpow (by norm_num : ((9 : ℝ) / 8) ≠ 0), mul_zero, mul_zero, sub_zero] at h0
      rw [← ha0]; exact h0
    · have h2δ_le : 2 * δ ≤ (M₁₃⁻¹) ^ 8 := by
        have h1 : δ ≤ 1 / (2 * M₁₃ ^ 8) := min_le_right _ _
        calc 2 * δ ≤ 2 * (1 / (2 * M₁₃ ^ 8)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = (M₁₃⁻¹) ^ 8 := by rw [inv_pow]; field_simp [hM₁₃_pos.ne']
      have ha8 : (missingFrac K) ^ ((1 : ℝ) / 8) ≤ M₁₃⁻¹ := by
        have hpow : ((missingFrac K) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) ≤ (M₁₃⁻¹) ^ (8 : ℕ) := by
          rw [← Real.rpow_natCast ((missingFrac K) ^ ((1 : ℝ) / 8)) 8,
            ← Real.rpow_mul ha_nn]
          norm_num
          rw [← inv_pow]
          exact hle.trans h2δ_le
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (inv_nonneg.mpr hM₁₃_pos.le) (by omega : 8 ≠ 0)
        linarith
      have hC_ha : C₁₃ * (missingFrac K) ^ ((1 : ℝ) / 8) ≤ 1 := by
        calc C₁₃ * (missingFrac K) ^ ((1 : ℝ) / 8)
            ≤ M₁₃ * M₁₃⁻¹ := mul_le_mul (le_max_left _ _) ha8 (Real.rpow_nonneg ha_nn _) hM₁₃_pos.le
          _ = 1 := mul_inv_cancel₀ hM₁₃_pos.ne'
      have hrpow_split : (missingFrac K) ^ ((9 : ℝ) / 8) =
          missingFrac K * (missingFrac K) ^ ((1 : ℝ) / 8) := by
        rw [show ((9 : ℝ) / 8) = 1 + (1 : ℝ) / 8 by norm_num, Real.rpow_add ha_pos, Real.rpow_one]
      rw [hrpow_split] at h0
      have hmul : C₁₃ * (missingFrac K * (missingFrac K) ^ ((1 : ℝ) / 8)) ≤ missingFrac K := by
        have : C₁₃ * (missingFrac K * (missingFrac K) ^ ((1 : ℝ) / 8)) =
            missingFrac K * (C₁₃ * (missingFrac K) ^ ((1 : ℝ) / 8)) := by ring
        rw [this]; nlinarith
      linarith
  -- Fix absolute constants t_star, M_v, B_min, b₀, C
  set t_star := max (4 / δ) 10
  have ht_star_pos : 0 < t_star := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) (le_max_right _ _)
  set M_v := 600 * (t_star + 1)
  have hMv_pos : 0 < M_v := by positivity
  set B_min := max (max ((600 : ℝ) ^ 2) (max (16 / δ) ((2400 * (t_star + 1) / δ) ^ 2)))
    (max (max (16 * M_v ^ 3) (128 * C_sc * M_v ^ 6 + 1))
      (max (128 * M_v ^ 4 + 1) (8 * M_v ^ 2 / δ + 1)))
  have hB_min_ge1 : 1 ≤ B_min := by
    have h1 : (600 : ℝ) ^ 2 ≤ B_min := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hB_min_pos : 0 < B_min := by linarith
  set C₄ := 1 + 16 / δ ^ 2
  set C₅ := 1 + 4 * C_sc * (3 + M_v) ^ 2
  set C₆ := C₅ + 72 * C_sc + 1
  set C := max (2 * C₄) (C₄ * C₆ + 2)
  have hC₄_pos : 0 < C₄ := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * C₄) (le_max_left _ _)
  refine ⟨1 / B_min, C, div_pos one_pos hB_min_pos, hC_pos, ?_⟩
  intro n hn A F hA_conv hA_sub hF_meas hF_bd hF_conc hF_off b S hb_pos hb_le
  haveI := cubeProb_isProbabilityMeasure n
  set B := 1 / b
  have hB_pos : 0 < B := div_pos one_pos hb_pos
  have hB_ge_min : B_min ≤ B := by
    dsimp only [B]; rw [le_div_iff₀ hb_pos]
    have := (le_div_iff₀ hB_min_pos).mp hb_le; linarith
  have hB_plane : max ((600 : ℝ) ^ 2) (max (16 / δ) ((2400 * (t_star + 1) / δ) ^ 2)) ≤ B :=
    (le_max_left _ _).trans hB_ge_min
  have hB_600 : (600 : ℝ) ^ 2 ≤ B := (le_max_left _ _).trans hB_plane
  have hB_16δ : 16 / δ ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB_plane
  have hB_Mv3 : 16 * M_v ^ 3 ≤ B :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB_ge_min
  have hB_Csc : 128 * C_sc * M_v ^ 6 + 1 ≤ B :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB_ge_min
  have hB_Mv4 : 128 * M_v ^ 4 + 1 ≤ B :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB_ge_min
  have hB_tail : 8 * M_v ^ 2 / δ + 1 ≤ B :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB_ge_min
  have hB_ge8 : 8 ≤ B := by linarith
  have hB_ge1 : 1 ≤ B := by linarith
  have hB_ge_Bsq : B ≤ B ^ 2 := by nlinarith
  have hB_2t : 2 * t_star ≤ B := by
    have : 2 * t_star ≤ 16 * M_v ^ 3 := by dsimp only [M_v]; nlinarith
    linarith
  have hB_4Mv2 : 4 * M_v ^ 2 ≤ B := by
    have hMv_ge1 : 1 ≤ M_v := by dsimp only [M_v]; linarith
    have : 4 * M_v ^ 2 ≤ 16 * M_v ^ 3 := by nlinarith
    linarith
  have hB_4Mv : 4 * (1 + M_v) ≤ B := by
    have hMv_ge1 : 1 ≤ M_v := by dsimp only [M_v]; linarith
    have : 4 * (1 + M_v) ≤ 16 * M_v ^ 3 := by nlinarith
    linarith
  -- Replace A by A₀ = interior A and define g
  set A₀ := interior A
  have hA₀_open : IsOpen A₀ := isOpen_interior
  have hA₀_conv : Convex ℝ A₀ := hA_conv.interior
  have hA₀_sub : A₀ ⊆ cube n := interior_subset.trans hA_sub
  let g : Space n → ℝ := fun x => if x ∈ A₀ then B * (1 - F x) else B
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun x : Space n => B * (1 - F x)) :=
      measurable_const.mul (measurable_const.sub hF_meas)
    exact Measurable.ite hA₀_open.measurableSet h1 measurable_const
  have hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ B := fun x => by
    dsimp only [g]
    by_cases hx : x ∈ A₀
    · simp only [hx, ↓reduceIte]
      have hF := hF_bd x (hA₀_sub hx)
      exact ⟨mul_nonneg hB_pos.le (by linarith), by nlinarith⟩
    · simp only [hx, ↓reduceIte]; exact ⟨hB_pos.le, le_rfl⟩
  have hg_conv : ConvexOn ℝ A₀ g := by
    refine ⟨hA₀_conv, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : a • x + b • y ∈ A₀ := hA₀_conv hx hy ha hb hab
    dsimp only [g]
    simp only [hx, hy, hxy, ↓reduceIte]
    have hFc := hF_conc.2 (interior_subset hx) (interior_subset hy) ha hb hab
    simp only [smul_eq_mul] at hFc ⊢
    have : a * (B * (1 - F x)) + b * (B * (1 - F y)) - B * (1 - F (a • x + b • y)) =
        B * (F (a • x + b • y) - (a * F x + b * F y)) + B * (a + b - 1) := by ring
    nlinarith
  have hg_off : ∀ x, x ∉ A₀ → g x = B := fun x hx => by
    dsimp only [g]; simp only [hx, ↓reduceIte]
  have hdiff_null : cubeProb n (A \ A₀) = 0 := by
    have hsub_fr : A \ A₀ ⊆ frontier A := fun x hx => ⟨subset_closure hx.1, hx.2⟩
    exact cubeProb_null_of_volume_null (measure_mono_null hsub_fr (hA_conv.addHaar_frontier volume))
  have hg_ae : g =ᵐ[cubeProb n] fun x => B * (1 - F x) := by
    have hae_not_diff : ∀ᵐ x ∂(cubeProb n), x ∉ A \ A₀ := by
      rw [ae_iff]
      convert hdiff_null using 2; ext x; simp
    filter_upwards [ae_cubeProb_mem n, hae_not_diff] with x hxQ hxd
    dsimp only [g]
    by_cases hx0 : x ∈ A₀
    · simp only [hx0, ↓reduceIte]
    · simp only [hx0, ↓reduceIte]
      have hxA : x ∉ A := fun h => hxd ⟨h, hx0⟩
      rw [hF_off x hxQ hxA]; ring
  have hg_mean : (∫ x, g x ∂(cubeProb n)) = 1 := by
    rw [integral_congr_ae hg_ae, integral_const_mul]
    change B * b = 1; dsimp only [B]; exact one_div_mul_cancel hb_pos.ne'
  have hZ_eq : (∫ x, totalScore x * g x ∂(cubeProb n)) = B * S := by
    have hae_Z : (fun x => totalScore x * g x) =ᵐ[cubeProb n] fun x => B * (totalScore x * (1 - F x)) :=
      hg_ae.mono fun x hx => by dsimp only at hx ⊢; rw [hx]; ring
    rw [integral_congr_ae hae_Z, integral_const_mul]
  -- Choose the affine plane (t, v)
  obtain ⟨t, v, ht0, ht_le, hv_sq, hfoc, hEw_ge, hP_ge, heq_or⟩ :=
    choose_affine_plane hA₀_open hA₀_conv hA₀_sub hg_meas hg_bd hg_conv hg_off hg_mean hδ0 hδ_le hB_plane
  have hAc_le : (cubeProb n).real A₀ᶜ ≤ 1 / B := by
    have hg_int : Integrable g (cubeProb n) :=
      integrable_of_bound_cubeProb hg_meas.aestronglyMeasurable B fun x _ => by
        rw [abs_of_nonneg (hg_bd x).1]; exact (hg_bd x).2
    have hpt : ∀ x, A₀ᶜ.indicator (fun _ => B) x ≤ g x := fun x => by
      by_cases hx : x ∈ A₀ᶜ
      · rw [indicator_of_mem hx, hg_off x hx]
      · rw [indicator_of_notMem hx]; exact (hg_bd x).1
    have hmono := integral_mono ((integrable_const B).indicator hA₀_open.measurableSet.compl) hg_int hpt
    rw [integral_indicator hA₀_open.measurableSet.compl, setIntegral_const, smul_eq_mul, mul_comm, hg_mean] at hmono
    rw [le_div_iff₀ hB_pos]; linarith
  have h0_mem : (0 : Space n) ∈ A₀ := by
    apply zero_mem_of_prob_gt_half hA₀_open hA₀_conv
    have hun := measure_add_measure_compl hA₀_open.measurableSet (μ := cubeProb n)
    rw [measure_univ] at hun
    have hadd := congrArg ENNReal.toReal hun
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hadd
    change (cubeProb n).real A₀ + (cubeProb n).real A₀ᶜ = 1 at hadd
    have : 1 / B < 1 / 2 := by rw [div_lt_div_iff₀ hB_pos (by norm_num)]; linarith
    linarith
  have hg_cont : ContinuousOn g A₀ := convexOn_open_continuousOn hA₀_open hg_conv hB_pos fun x _ => hg_bd x
  have hL1 := l1_bound_of_plane hA₀_open hA₀_conv hA₀_sub hg_meas hg_bd hg_conv hg_off hg_mean
    hδ0 hδ_le ht_star_pos ht0 ht_le h0_mem hg_cont hv_sq
    (max_le hB_2t (max_le (by linarith [show 4 / δ ≤ 16 / δ by gcongr; norm_num]) hB_4Mv2)) heq_or
  have hInterp := height_capped_interpolation hA₀_open hA₀_conv hA₀_sub hg_meas hg_bd hg_conv hg_off hg_mean
    hδ0 hC_sc_pos (fun f hf0 hfm hflc hfi hfpos => hC_sc n hn f hf0 hfm hflc hfi hfpos)
    (hnear_all n hn) ht_star_pos ht_le hv_sq hfoc hEw_ge hP_ge
    (by linarith) hB_2t hB_Mv3 (by linarith) hB_4Mv (by linarith)
  have hTop := top_tail_bound hn hA₀_open hA₀_conv hA₀_sub hg_meas hg_bd hg_conv hg_off hg_mean
    hδ0 hC_sc_pos (fun f hf0 hfm hflc hfi hfpos => hC_sc n hn f hf0 hfm hflc hfi hfpos)
    (hnear_all n hn) hB_ge8 (by linarith [show 2 / δ ≤ 16 / δ by gcongr; norm_num])
  have hsplit_half : (∫ x, max (g x - B / 2 - dot v x) 0 ∂(cubeProb n)) ≤
      (∫ x, max (g x - B / 4) 0 ∂(cubeProb n)) + 1 / B := by
    have hpt : ∀ x, max (g x - B / 2 - dot v x) 0 ≤ max (g x - B / 4) 0 + max (dot (-v) x - B / 4) 0 := fun x => by
      rw [dot_neg_left]
      exact max_le (by linarith [le_max_left (g x - B / 4) 0, le_max_left (-dot v x - B / 4) 0])
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have hint1 : Integrable (fun x => max (g x - B / 2 - dot v x) 0) (cubeProb n) :=
      integrable_of_bound_cubeProb
        (((hg_meas.sub measurable_const).sub (continuous_dot v).measurable).max measurable_const).aestronglyMeasurable
        (B + B / 2 + (n : ℝ) * ‖v‖) fun x hx => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [(hg_bd x).2, neg_le_abs (dot v x), abs_dot_le_norm_cube v hx])
            (by positivity)
    have hint2 : Integrable (fun x => max (g x - B / 4) 0) (cubeProb n) :=
      integrable_of_bound_cubeProb ((hg_meas.sub measurable_const).max measurable_const).aestronglyMeasurable
        B fun x _ => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [(hg_bd x).2]) hB_pos.le
    have hint3 : Integrable (fun x => max (dot (-v) x - B / 4) 0) (cubeProb n) :=
      integrable_of_bound_cubeProb (((continuous_dot (-v)).sub continuous_const).max continuous_const).aestronglyMeasurable
        ((n : ℝ) * ‖-v‖ + B / 4) fun x hx => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [le_abs_self (dot (-v) x), abs_dot_le_norm_cube (-v) hx]) (by positivity)
    have hint23 : Integrable (fun x => max (g x - B / 4) 0 + max (dot (-v) x - B / 4) 0) (cubeProb n) :=
      hint2.add hint3
    have hmono := integral_mono hint1 hint23 hpt
    rw [integral_add hint2 hint3] at hmono
    have hnv_sq : sqNorm (-v) ≤ M_v ^ 2 := by simpa [sqNorm] using hv_sq
    have ht_neg := subgaussian_tail_pos hMv_pos hnv_sq (by linarith : 0 < B / 4)
    have hexp_le : Real.exp (-(B / 4) ^ 2 / (2 * M_v ^ 2)) ≤ 32 * M_v ^ 2 / B ^ 2 := by
      have harg : -(B / 4) ^ 2 / (2 * M_v ^ 2) = -(B ^ 2 / (32 * M_v ^ 2)) := by ring
      rw [harg]
      exact (exp_neg_le_inv (by positivity)).trans_eq (by field_simp [hB_pos.ne', hMv_pos.ne'])
    have htail_le : (∫ x, max (dot (-v) x - B / 4) 0 ∂(cubeProb n)) ≤ 1 / B := by
      calc ∫ x, max (dot (-v) x - B / 4) 0 ∂(cubeProb n)
          ≤ (M_v ^ 2 / (B / 4)) * Real.exp (-(B / 4) ^ 2 / (2 * M_v ^ 2)) := ht_neg
        _ ≤ (M_v ^ 2 / (B / 4)) * (32 * M_v ^ 2 / B ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 128 * M_v ^ 4 / B ^ 3 := by field_simp [hB_pos.ne']; ring
        _ ≤ 1 / B := by
            rw [div_le_div_iff₀ (pow_pos hB_pos 3) hB_pos]; nlinarith
    linarith
  set Z := ∫ x, totalScore x * g x ∂(cubeProb n)
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * B) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hB_pos.ne', Real.log_exp]
    linarith [Real.log_nonneg hB_ge1]
  have h1B_le_log : 1 / B ≤ Real.log (Real.exp 1 * B) / B := div_le_div_of_nonneg_right hlog_ge1 hB_pos.le
  have hU_le : (∫ x, max (g x - t - dot v x) 0 ∂(cubeProb n)) ≤
      2 * max Z 0 + C₆ * Real.log (Real.exp 1 * B) / B := by
    have hZ_le : Z ≤ max Z 0 := le_max_left _ _
    have hC6_eq : C₆ * Real.log (Real.exp 1 * B) / B =
        C₅ * Real.log (Real.exp 1 * B) / B + 72 * C_sc * Real.log (Real.exp 1 * B) / B +
          Real.log (Real.exp 1 * B) / B := by dsimp only [C₆]; ring
    linarith
  have hL1_final : (∫ x, |g x - (t + dot v x)| ∂(cubeProb n)) ≤
      (2 * C₄) * max Z 0 + (C₄ * C₆ + 2) * Real.log (Real.exp 1 * B) / B := by
    have h1 : C₄ * (∫ x, max (g x - t - dot v x) 0 ∂(cubeProb n)) ≤
        C₄ * (2 * max Z 0 + C₆ * Real.log (Real.exp 1 * B) / B) :=
      mul_le_mul_of_nonneg_left hU_le hC₄_pos.le
    have h2 : 2 / B ≤ 2 * Real.log (Real.exp 1 * B) / B := by
      have : 2 / B = 2 * (1 / B) := by ring
      have : 2 * Real.log (Real.exp 1 * B) / B = 2 * (Real.log (Real.exp 1 * B) / B) := by ring
      linarith
    have h3 : C₄ * (2 * max Z 0 + C₆ * Real.log (Real.exp 1 * B) / B) +
        2 * Real.log (Real.exp 1 * B) / B =
        (2 * C₄) * max Z 0 + (C₄ * C₆ + 2) * Real.log (Real.exp 1 * B) / B := by ring
    linarith
  refine ⟨t / B, fun i => v i / B, ?_⟩
  have hrew_F : (fun x : Space n => |(1 - F x) - (t / B + ∑ i : Fin n, (v i / B) * x i)|) =ᵐ[cubeProb n]
      fun x => B⁻¹ * |g x - (t + dot v x)| := by
    filter_upwards [hg_ae] with x hx
    have hgx : g x = B * (1 - F x) := hx
    have hsum : (∑ i : Fin n, (v i / B) * x i) = dot v x / B := by
      rw [dot, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hgx]
    have hfactor : (1 - F x) - (t / B + dot v x / B) = B⁻¹ * (B * (1 - F x) - (t + dot v x)) := by
      field_simp [hB_pos.ne']
    rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
  rw [integral_congr_ae hrew_F, integral_const_mul]
  have hmaxZ : max Z 0 = B * max S 0 := by
    rw [hZ_eq, mul_max_of_nonneg _ _ hB_pos.le, mul_zero]
  have hlog_eq : Real.log (Real.exp 1 * B) = Real.log (Real.exp 1 / b) := by
    dsimp only [B]; rw [mul_one_div]
  calc B⁻¹ * ∫ x, |g x - (t + dot v x)| ∂(cubeProb n)
      ≤ B⁻¹ * ((2 * C₄) * max Z 0 + (C₄ * C₆ + 2) * Real.log (Real.exp 1 * B) / B) :=
        mul_le_mul_of_nonneg_left hL1_final (inv_nonneg.mpr hB_pos.le)
    _ = (2 * C₄) * max S 0 + (C₄ * C₆ + 2) * b ^ 2 * Real.log (Real.exp 1 / b) := by
        rw [hmaxZ, hlog_eq]; dsimp only [B]; field_simp [hb_pos.ne']
    _ ≤ C * max S 0 + C * b ^ 2 * Real.log (Real.exp 1 / b) := by
        have h1 : (2 * C₄) * max S 0 ≤ C * max S 0 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_right _ _)
        have h2 : (C₄ * C₆ + 2) * b ^ 2 * Real.log (Real.exp 1 / b) ≤
            C * b ^ 2 * Real.log (Real.exp 1 / b) := by
          have hlog_nn : 0 ≤ Real.log (Real.exp 1 / b) := by rw [← hlog_eq]; linarith
          have hcoeff : C₄ * C₆ + 2 ≤ C := le_max_right _ _
          have hb2 : 0 ≤ b ^ 2 * Real.log (Real.exp 1 / b) := mul_nonneg (sq_nonneg b) hlog_nn
          nlinarith
        linarith

end CubeTV.Proofs.AffineFit
