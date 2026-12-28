-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.ScalarMarginals

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.FaceStrips

/-- Retained centroid of `K ⊆ cube n` (equals `0` when `volFrac K = 0`). -/
def retainedCentroid {n : ℕ} (K : Set (Space n)) : Space n :=
  if volFrac K = 0 then 0
  else fun i => (∫ x, K.indicator (fun y => y i) x ∂(cubeProb n)) / volFrac K

/-- Corrected trace `H(B, K) = T + B * p * |m|^2` used in Sections 2–4. -/
def correctedTrace {n : ℕ} (B : ℝ) (K : Set (Space n)) : ℝ :=
  missingTrace K + B * volFrac K * sqNorm (retainedCentroid K)

/-! ### Module 1: Basic cube, product measure, and convex closure helpers -/

private lemma ae_cubeProb_mem (n : ℕ) : ∀ᵐ x ∂(cubeProb n), x ∈ cube n := by
  rw [ae_iff]; unfold cubeProb
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have h : {a : Space n | a ∉ cube n} ∩ cube n = ∅ := by ext a; simp
  rw [h, measure_empty, smul_zero]

private lemma integral_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a t ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add ht_int, by rw [integral_add ha_int ht_int, ht_eq]⟩

private lemma integrable_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cubeProb_real_eq {n : ℕ} {S : Set (Space n)} (hS : S ⊆ cube n) :
    (cubeProb n).real S = volume.real S / (2 : ℝ) ^ n := by
  unfold Measure.real cubeProb
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
    inter_eq_left.mpr hS, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]

private lemma cubeProb_real_inter_cube {n : ℕ} (S : Set (Space n)) :
    (cubeProb n).real S = volume.real (S ∩ cube n) / (2 : ℝ) ^ n := by
  unfold Measure.real cubeProb
  rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]

private lemma volFrac_eq_cubeProb {n : ℕ} {S : Set (Space n)} (hS : S ⊆ cube n) :
    volFrac S = (cubeProb n).real S := by
  rw [volFrac, vol, cubeProb_real_eq hS]

private lemma missingFrac_eq_cubeProb {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S)
    (hS : S ⊆ cube n) :
    missingFrac S = (cubeProb n).real Sᶜ := by
  have := cubeProb_isProbabilityMeasure n
  rw [missingFrac, volFrac_eq_cubeProb hS]
  unfold Measure.real
  rw [prob_compl_eq_one_sub hSm, ENNReal.toReal_sub_of_le prob_le_one (by simp),
    ENNReal.toReal_one]

private lemma convex_ae_eq_closure {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K) :
    K =ᵐ[volume] closure K := by
  rw [ae_eq_set]
  constructor
  · have h0 : K \ closure K = ∅ := by
      ext x; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
      exact fun ⟨hx, hnc⟩ => hnc (subset_closure hx)
    rw [h0, measure_empty]
  · refine measure_mono_null (fun x hx => ?_) (hK.addHaar_frontier volume)
    exact ⟨hx.1, fun hxint => hx.2 (interior_subset hxint)⟩

private lemma ae_eq_cubeProb_of_ae_eq_volume {n : ℕ} {s t : Set (Space n)}
    (h : s =ᵐ[volume] t) : s =ᵐ[cubeProb n] t := by
  rw [ae_eq_set] at h ⊢
  unfold cubeProb
  constructor
  · rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
      measure_mono_null inter_subset_left h.1, smul_zero]
  · rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet,
      measure_mono_null inter_subset_left h.2, smul_zero]

private lemma closure_invariants {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K) (hsub : K ⊆ cube n) :
    IsClosed (closure K) ∧ Convex ℝ (closure K) ∧ closure K ⊆ cube n ∧
    volFrac K = volFrac (closure K) ∧
    missingFrac K = missingFrac (closure K) ∧
    missingTrace K = missingTrace (closure K) ∧
    retainedCentroid K = retainedCentroid (closure K) := by
  have haeV : K =ᵐ[volume] closure K := convex_ae_eq_closure hK
  have haeP : K =ᵐ[cubeProb n] closure K := ae_eq_cubeProb_of_ae_eq_volume haeV
  have hvol : volFrac K = volFrac (closure K) := by
    unfold volFrac vol Measure.real
    rw [measure_congr haeV]
  have hmiss : missingFrac K = missingFrac (closure K) := by
    unfold missingFrac; rw [hvol]
  have htrace : missingTrace K = missingTrace (closure K) := by
    unfold missingTrace missingTraceCoord
    refine Finset.sum_congr rfl fun i _ => ?_
    refine integral_congr_ae ?_
    have haec : Kᶜ =ᵐ[cubeProb n] (closure K)ᶜ := haeP.compl
    filter_upwards [haec] with x hx
    change (x ∈ Kᶜ ↔ x ∈ (closure K)ᶜ) at hx
    by_cases h1 : x ∈ Kᶜ
    · rw [indicator_of_mem h1, indicator_of_mem (hx.mp h1)]
    · rw [indicator_of_notMem h1, indicator_of_notMem (mt hx.mpr h1)]
  have hcent : retainedCentroid K = retainedCentroid (closure K) := by
    unfold retainedCentroid
    rw [hvol]
    split_ifs with h0
    · rfl
    · ext i
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [haeP] with x hx
      change (x ∈ K ↔ x ∈ closure K) at hx
      by_cases h1 : x ∈ K
      · rw [indicator_of_mem h1, indicator_of_mem (hx.mp h1)]
      · rw [indicator_of_notMem h1, indicator_of_notMem (mt hx.mpr h1)]
  exact ⟨isClosed_closure, hK.closure,
    closure_minimal hsub (Witnesses.cube_symmBody n).compact.isClosed,
    hvol, hmiss, htrace, hcent⟩

private lemma integral_fintype_prod_cubeProb (n : ℕ) (f : Fin n → ℝ → ℝ) :
    (∫ x, ∏ k : Fin n, f k (x k) ∂(cubeProb n)) =
      ∏ k : Fin n, (∫ t in Icc (-1 : ℝ) 1, f k t) / 2 := by
  unfold cubeProb
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have hfun : (cube n).indicator (fun x : Space n => ∏ k : Fin n, f k (x k)) =
      fun x => ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (f k) (x k) := by
    ext x
    by_cases hx : x ∈ cube n
    · rw [indicator_of_mem hx]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [indicator_of_mem ((Witnesses.cube_eq_pi n ▸ hx) k (mem_univ k))]
    · rw [indicator_of_notMem hx]
      have hex : ∃ k : Fin n, x k ∉ Icc (-1 : ℝ) 1 := by
        by_contra hall; push Not at hall
        exact hx (Witnesses.cube_eq_pi n ▸ fun k _ => hall k)
      obtain ⟨k, hk⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)).symm
  rw [hfun, show (volume : Measure (Space n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))]
  simp_rw [integral_indicator measurableSet_Icc]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_eq_mul_inv, mul_comm]

private lemma integral_Icc_one : (∫ _t in Icc (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]; norm_num

private lemma integral_Icc_id : (∫ t in Icc (-1 : ℝ) 1, t) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp

private lemma integral_Icc_sq : (∫ t in Icc (-1 : ℝ) 1, t ^ 2) = 2 / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_pow]
  norm_num

private lemma integral_coord_cubeProb (n : ℕ) (i : Fin n) :
    (∫ x, x i ∂(cubeProb n)) = 0 := by
  have hfun : (fun x : Space n => x i) = fun x => ∏ k : Fin n, (if k = i then x k else 1) := by
    ext x; simp [Finset.prod_ite_eq']
  rw [hfun, integral_fintype_prod_cubeProb n (fun k t => if k = i then t else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [integral_Icc_id]

private lemma integral_coord_sq_cubeProb (n : ℕ) (i : Fin n) :
    (∫ x, (x i) ^ 2 ∂(cubeProb n)) = 1 / 3 := by
  have hfun : (fun x : Space n => (x i) ^ 2) =
      fun x => ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) := by
    ext x; simp [Finset.prod_ite_eq']
  rw [hfun, integral_fintype_prod_cubeProb n (fun k t => if k = i then t ^ 2 else 1)]
  have hterm : ∀ k : Fin n, (∫ t in Icc (-1 : ℝ) 1, if k = i then t ^ 2 else 1) / 2 =
      if k = i then 1 / 3 else 1 := by
    intro k; by_cases hk : k = i
    · subst hk; simp [integral_Icc_sq]; norm_num
    · simp [hk]
  simp_rw [hterm]
  simp [Finset.prod_ite_eq']

private lemma integral_coord_mul_cubeProb (n : ℕ) (i j : Fin n) :
    (∫ x, x i * x j ∂(cubeProb n)) = if i = j then 1 / 3 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ← sq]; exact integral_coord_sq_cubeProb n i
  · simp only [hij, ↓reduceIte]
    have hfun : (fun x : Space n => x i * x j) =
        fun x => ∏ k : Fin n, (if k = i then x k else if k = j then x k else 1) := by
      ext x
      have hsplit : (∏ k : Fin n, (if k = i then x k else if k = j then x k else 1)) =
          x i * ∏ k ∈ Finset.univ.erase i, (if k = i then x k else if k = j then x k else 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp
      rw [hsplit]
      congr 1
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hj]
      simp only [Ne.symm hij, ↓reduceIte]
      have h1 : (∏ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then x k else if k = j then x k else 1)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hk1, hk2]
      rw [h1, mul_one]
    rw [hfun, integral_fintype_prod_cubeProb n (fun k t => if k = i then t else if k = j then t else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [integral_Icc_id]

private lemma integral_coordScore_cubeProb (n : ℕ) (i : Fin n) :
    (∫ x, coordScore i x ∂(cubeProb n)) = 0 := by
  have := cubeProb_isProbabilityMeasure n
  have h1 : Integrable (fun x : Space n => (x i) ^ 2) (cubeProb n) := by
    unfold cubeProb
    exact (((continuous_apply i).pow 2).continuousOn.integrableOn_compact
      (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
  have hrew : coordScore i = fun x : Space n => 3 * (x i) ^ 2 - 1 := rfl
  rw [hrew, integral_sub (h1.const_mul 3) (integrable_const 1), integral_const_mul,
    integral_coord_sq_cubeProb, integral_const]
  simp

private lemma integral_totalScore_cubeProb (n : ℕ) :
    (∫ x, totalScore x ∂(cubeProb n)) = 0 := by
  unfold totalScore
  rw [integral_finset_sum_local Finset.univ (fun i x => coordScore i x)]
  · simp [integral_coordScore_cubeProb]
  · intro i _
    unfold cubeProb
    have hc : Continuous (coordScore i) := by unfold coordScore; fun_prop
    exact (hc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure
      (by simp)

private lemma missingTrace_eq_integral_totalScore {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S) :
    missingTrace S = ∫ x, Sᶜ.indicator totalScore x ∂(cubeProb n) := by
  unfold missingTrace missingTraceCoord totalScore
  have hfun : Sᶜ.indicator (fun x : Space n => ∑ i : Fin n, coordScore i x) =
      fun x => ∑ i : Fin n, Sᶜ.indicator (coordScore i) x := by
    ext x; by_cases hx : x ∈ Sᶜ <;> simp [hx]
  rw [hfun, integral_finset_sum_local Finset.univ (fun i x => Sᶜ.indicator (coordScore i) x)]
  intro i _
  have hc : Continuous (coordScore i) := by unfold coordScore; fun_prop
  have hi : Integrable (coordScore i) (cubeProb n) := by
    unfold cubeProb
    exact (hc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure
      (by simp)
  exact hi.indicator hSm.compl

/-! ### Module 2: Diagonal affine rescaling on boxes -/

private def diagAffineEquiv {k : ℕ} (c lam : Fin k → ℝ) (hlam : ∀ j, 0 < lam j) :
    Space k ≃ᵐ Space k where
  toFun y j := c j + lam j * y j
  invFun x j := (x j - c j) / lam j
  left_inv y := by ext j; dsimp; field_simp [(hlam j).ne']; ring
  right_inv x := by ext j; dsimp; field_simp [(hlam j).ne']; ring
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma map_volume_affine_1d (c lam : ℝ) (hlam : 0 < lam) :
    Measure.map (fun t : ℝ => c + lam * t) (ENNReal.ofReal lam • (volume : Measure ℝ)) = volume := by
  have hm : Measurable (fun t : ℝ => c + lam * t) := by fun_prop
  have hlf : IsLocallyFiniteMeasure
      (Measure.map (fun t : ℝ => c + lam * t) (ENNReal.ofReal lam • (volume : Measure ℝ))) := by
    refine ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [Measure.map_apply hm measurableSet_Ioo, smul_apply, smul_eq_mul]
    have hpre : (fun t : ℝ => c + lam * t) ⁻¹' Ioo (x - 1) (x + 1) =
        Ioo ((x - 1 - c) / lam) ((x + 1 - c) / lam) := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(div_lt_iff₀ hlam).mpr (by linarith), (lt_div_iff₀ hlam).mpr (by linarith)⟩
      · rintro ⟨h1, h2⟩
        have h1' := (div_lt_iff₀ hlam).mp h1
        have h2' := (lt_div_iff₀ hlam).mp h2
        exact ⟨by linarith, by linarith⟩
    rw [hpre, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine Measure.ext_of_Ioc _ _ fun a b _hab => ?_
  rw [Measure.map_apply hm measurableSet_Ioc, smul_apply, smul_eq_mul]
  have hpre : (fun t : ℝ => c + lam * t) ⁻¹' Ioc a b = Ioc ((a - c) / lam) ((b - c) / lam) := by
    ext t; simp only [mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ hlam).mpr (by linarith), (le_div_iff₀ hlam).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have h1' := (div_lt_iff₀ hlam).mp h1
      have h2' := (le_div_iff₀ hlam).mp h2
      exact ⟨by linarith, by linarith⟩
  rw [hpre, Real.volume_Ioc, Real.volume_Ioc, ← ENNReal.ofReal_mul hlam.le]
  congr 1; field_simp [hlam.ne']; ring

private lemma diagAffineEquiv_measurePreserving {k : ℕ} (c lam : Fin k → ℝ) (hlam : ∀ j, 0 < lam j) :
    MeasurePreserving (diagAffineEquiv c lam hlam)
      (ENNReal.ofReal (∏ j : Fin k, lam j) • (volume : Measure (Space k))) volume := by
  refine ⟨(diagAffineEquiv c lam hlam).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (diagAffineEquiv c lam hlam).measurable (MeasurableSet.univ_pi hs),
    smul_apply, smul_eq_mul]
  have hpre : (diagAffineEquiv c lam hlam) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun j => (fun t : ℝ => c j + lam j * t) ⁻¹' s j) := by
    ext y; simp [diagAffineEquiv]
  rw [hpre, show (volume : Measure (Space k)) = Measure.pi (fun _ => volume) from rfl,
    Measure.pi_pi]
  have hprod_ofReal : ENNReal.ofReal (∏ j : Fin k, lam j) = ∏ j : Fin k, ENNReal.ofReal (lam j) := by
    have hind : ∀ t : Finset (Fin k),
        ENNReal.ofReal (∏ j ∈ t, lam j) = ∏ j ∈ t, ENNReal.ofReal (lam j) := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.ofReal_mul (hlam a).le, ih]
    exact hind Finset.univ
  rw [hprod_ofReal, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1d := map_volume_affine_1d (c j) (lam j) (hlam j)
  have hm : Measurable (fun t : ℝ => c j + lam j * t) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have happ := congrArg (fun μ => μ (s j)) h1d
  rw [Measure.map_apply hm (hs j), smul_apply, smul_eq_mul] at happ
  exact happ

private lemma diagAffineEquiv_mem_box_iff {k : ℕ} (c lam : Fin k → ℝ) (hlam : ∀ j, 0 < lam j)
    (y : Space k) :
    diagAffineEquiv c lam hlam y ∈ Set.univ.pi (fun j => Icc (c j - lam j) (c j + lam j)) ↔
      y ∈ cube k := by
  simp only [diagAffineEquiv, Witnesses.cube_eq_pi, mem_univ_pi, mem_Icc]
  refine forall_congr' fun j => ?_
  change (c j - lam j ≤ c j + lam j * y j ∧ c j + lam j * y j ≤ c j + lam j) ↔
    (-1 ≤ y j ∧ y j ≤ 1)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith [hlam j], by nlinarith [hlam j]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith [hlam j], by nlinarith [hlam j]⟩

private lemma integral_box_diagAffine {k : ℕ} (c lam : Fin k → ℝ) (hlam : ∀ j, 0 < lam j)
    (f : Space k → ℝ) :
    (∫ x in Set.univ.pi (fun j => Icc (c j - lam j) (c j + lam j)), f x) =
      (∏ j : Fin k, lam j) * ∫ y in cube k, f (diagAffineEquiv c lam hlam y) := by
  let B : Set (Space k) := Set.univ.pi (fun j => Icc (c j - lam j) (c j + lam j))
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hmp := diagAffineEquiv_measurePreserving c lam hlam
  rw [← integral_indicator hBm,
    ← hmp.integral_comp (diagAffineEquiv c lam hlam).measurableEmbedding (B.indicator f),
    integral_smul_measure, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => (hlam j).le),
    smul_eq_mul]
  congr 1
  have hfun : (fun y => B.indicator f (diagAffineEquiv c lam hlam y)) =
      (cube k).indicator (fun y => f (diagAffineEquiv c lam hlam y)) := by
    ext y
    by_cases hy : y ∈ cube k
    · rw [indicator_of_mem hy, indicator_of_mem ((diagAffineEquiv_mem_box_iff c lam hlam y).mpr hy)]
    · rw [indicator_of_notMem hy,
        indicator_of_notMem (mt (diagAffineEquiv_mem_box_iff c lam hlam y).mp hy)]
  rw [hfun, integral_indicator (Witnesses.cube_symmBody k).compact.isClosed.measurableSet]

private lemma integral_box_diagAffine_cubeProb {k : ℕ} (c lam : Fin k → ℝ) (hlam : ∀ j, 0 < lam j)
    (hsub : Set.univ.pi (fun j => Icc (c j - lam j) (c j + lam j)) ⊆ cube k)
    (f : Space k → ℝ) :
    (∫ x in Set.univ.pi (fun j => Icc (c j - lam j) (c j + lam j)), f x ∂(cubeProb k)) =
      (∏ j : Fin k, lam j) * ∫ y, f (diagAffineEquiv c lam hlam y) ∂(cubeProb k) := by
  let B : Set (Space k) := Set.univ.pi (fun j => Icc (c j - lam j) (c j + lam j))
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  unfold cubeProb
  rw [Measure.restrict_smul, Measure.restrict_restrict hBm, inter_eq_left.mpr hsub,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul, integral_box_diagAffine c lam hlam f]
  ring

private lemma volume_real_preimage_diagAffine {k : ℕ} (c lam : Fin k → ℝ) (hlam : ∀ j, 0 < lam j)
    {S : Set (Space k)} (hSm : MeasurableSet S) :
    volume.real S = (∏ j : Fin k, lam j) * volume.real ((diagAffineEquiv c lam hlam) ⁻¹' S) := by
  have hmp := diagAffineEquiv_measurePreserving c lam hlam
  have h := hmp.measure_preimage hSm.nullMeasurableSet
  unfold Measure.real
  rw [← h, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => (hlam j).le)]

/-! ### Module 3: Slice volume and `condMissingProb` helpers (`n = m + 1`) -/

private def succAboveEquiv {m : ℕ} (i : Fin (m + 1)) : Fin m ≃ {j : Fin (m + 1) // j ≠ i} :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, i.succAbove_ne j⟩)
    ⟨fun a b hab => i.succAbove_right_injective (congrArg Subtype.val hab),
     fun ⟨k, hk⟩ => by
       obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
       exact ⟨j, rfl⟩⟩

private lemma coordSlice_vol_eq {m : ℕ} (K : Set (Space (m + 1))) (i : Fin (m + 1)) (t : ℝ) :
    volume.real (coordSlice K i t) =
      volume.real {y : Space m | (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y) ∈ K} := by
  let e_sub : ({j : Fin (m + 1) // j ≠ i} → ℝ) ≃ᵐ Space m :=
    { toFun := fun z j => z (succAboveEquiv i j)
      invFun := fun y k => y ((succAboveEquiv i).symm k)
      left_inv := fun z => by ext k; simp
      right_inv := fun y => by ext j; simp
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have hmp : MeasurePreserving e_sub volume volume := by
    refine ⟨e_sub.measurable, ?_⟩
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply e_sub.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e_sub ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun k : {j : Fin (m + 1) // j ≠ i} => s ((succAboveEquiv i).symm k)) := by
      ext z; simp only [mem_preimage, mem_univ_pi, e_sub, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h k; simpa using h ((succAboveEquiv i).symm k)
      · intro h j; simpa using h (succAboveEquiv i j)
    rw [hpre, show (volume : Measure ({j : Fin (m + 1) // j ≠ i} → ℝ)) =
        Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
    exact Fintype.prod_equiv (succAboveEquiv i).symm _ _ fun _ => rfl
  have hpre : e_sub ⁻¹' {y : Space m |
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y) ∈ K} = coordSlice K i t := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, coordSlice]
    have heq : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, e_sub z) =
        insertCoord i t z := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [insertCoord]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp only [insertCoord, hki, ↓reduceDIte, MeasurableEquiv.piFinSuccAbove_symm_apply]
        change (Fin.insertNth (α := fun _ => ℝ) i t (e_sub z)) (i.succAbove j) =
          z ⟨i.succAbove j, hki⟩
        rw [Fin.insertNth_apply_succAbove]
        rfl
    rw [heq]
  unfold Measure.real
  rw [← hpre, hmp.measure_preimage_equiv]

private lemma condMissingProb_eq_integral {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) (t : ℝ) :
    condMissingProb K i t =
      1 - (∫ y in cube m, K.indicator (fun _ => (1 : ℝ))
        ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y))) / (2 : ℝ) ^ m := by
  unfold condMissingProb
  rw [show m + 1 - 1 = m by omega, coordSlice_vol_eq]
  congr 2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hslice_sub : {y : Space m | e.symm (t, y) ∈ K} ⊆ cube m := by
    intro y hy
    have hQ := hsub hy
    rw [Witnesses.cube_eq_pi] at hQ ⊢
    intro j _
    simpa [e] using hQ (i.succAbove j) (mem_univ _)
  have hslice_m : MeasurableSet {y : Space m | e.symm (t, y) ∈ K} :=
    (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hKm
  have hfun : (fun y : Space m => K.indicator (fun _ => (1 : ℝ)) (e.symm (t, y))) =
      {y : Space m | e.symm (t, y) ∈ K}.indicator (fun _ => (1 : ℝ)) := by
    ext y; by_cases hy : e.symm (t, y) ∈ K <;> simp [hy]
  rw [hfun, integral_indicator hslice_m, Measure.restrict_restrict hslice_m,
    inter_eq_left.mpr hslice_sub, setIntegral_const, smul_eq_mul, mul_one]

private lemma condMissingProb_bounds {m : ℕ} {K : Set (Space (m + 1))}
    (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) (t : ℝ) :
    0 ≤ condMissingProb K i t ∧ condMissingProb K i t ≤ 1 := by
  unfold condMissingProb
  rw [show m + 1 - 1 = m by omega, coordSlice_vol_eq]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hslice_sub : {y : Space m | e.symm (t, y) ∈ K} ⊆ cube m := by
    intro y hy
    have hQ := hsub hy
    rw [Witnesses.cube_eq_pi] at hQ ⊢
    intro j _; simpa [e] using hQ (i.succAbove j) (mem_univ _)
  have hle : volume.real {y : Space m | e.symm (t, y) ∈ K} ≤ (2 : ℝ) ^ m := by
    rw [← Witnesses.vol_cube m, vol]
    exact measureReal_mono hslice_sub (Witnesses.cube_symmBody m).compact.measure_lt_top.ne
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hnn : 0 ≤ volume.real {y : Space m | e.symm (t, y) ∈ K} := ENNReal.toReal_nonneg
  constructor
  · have : volume.real {y : Space m | e.symm (t, y) ∈ K} / (2 : ℝ) ^ m ≤ 1 :=
      (div_le_one h2pos).mpr hle
    linarith
  · have : 0 ≤ volume.real {y : Space m | e.symm (t, y) ∈ K} / (2 : ℝ) ^ m :=
      div_nonneg hnn h2pos.le
    linarith

private lemma measurable_condMissingProb {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1)) :
    Measurable (condMissingProb K i) := by
  have heq : condMissingProb K i = fun t =>
      1 - (∫ y : Space m, (Set.univ ×ˢ cube m).indicator
        (fun q : ℝ × Space m => K.indicator (fun _ => (1 : ℝ))
          ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm q)) (t, y)) / (2 : ℝ) ^ m := by
    ext t
    rw [condMissingProb_eq_integral hKm hsub i t]
    congr 2
    rw [← integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet]
    congr 1; ext y; by_cases hy : y ∈ cube m <;> simp [hy]
  rw [heq]
  have hm_prod : Measurable (fun q : ℝ × Space m => (Set.univ ×ˢ cube m).indicator
      (fun q => K.indicator (fun _ => (1 : ℝ))
        ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm q)) q) :=
    ((measurable_const.indicator hKm).comp
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable).indicator
      (MeasurableSet.univ.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
  exact measurable_const.sub ((hm_prod.stronglyMeasurable.integral_prod_right'.measurable).div_const _)

private lemma integral_condMissingProb_on {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1))
    {J : Set ℝ} (hJm : MeasurableSet J) (hJsub : J ⊆ Icc (-1 : ℝ) 1) :
    (cubeProb (m + 1)).real ({x ∈ cube (m + 1) | x i ∈ J} \ K) =
      (1 / 2 : ℝ) * ∫ t in J, condMissingProb K i t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  let S : Set (ℝ × Space m) := J ×ˢ cube m
  have hSm : MeasurableSet S := hJm.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
  have hpre : {x ∈ cube (m + 1) | x i ∈ J} = e ⁻¹' S := by
    ext x; simp only [S, e, mem_ofPred_eq, mem_preimage, mem_prod, Witnesses.cube_eq_pi,
      mem_univ_pi, MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨hx, hxi⟩; exact ⟨hxi, fun j => hx (i.succAbove j)⟩
    · rintro ⟨hxi, hrest⟩
      refine ⟨fun k => ?_, hxi⟩
      by_cases hki : k = i
      · subst hki; exact hJsub hxi
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; exact hrest j
  have hsubQ : {x ∈ cube (m + 1) | x i ∈ J} \ K ⊆ cube (m + 1) := fun _ hx => hx.1.1
  rw [cubeProb_real_eq hsubQ]
  have hsetm : MeasurableSet ({x ∈ cube (m + 1) | x i ∈ J} \ K) :=
    ((Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet.inter
      ((measurable_pi_apply i) hJm)).diff hKm
  have hvol_eq : volume.real ({x ∈ cube (m + 1) | x i ∈ J} \ K) =
      ∫ x, ({x ∈ cube (m + 1) | x i ∈ J} \ K).indicator (fun _ => (1 : ℝ)) x := by
    rw [integral_indicator hsetm, setIntegral_const, smul_eq_mul, mul_one]
  rw [hvol_eq]
  have hcomp : (∫ x, ({x ∈ cube (m + 1) | x i ∈ J} \ K).indicator (fun _ => (1 : ℝ)) x) =
      ∫ q : ℝ × Space m, S.indicator (fun q => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm q)) q
        ∂(volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hmp.integral_comp e.measurableEmbedding]
    congr 1; ext x
    have hx : x ∈ {x ∈ cube (m + 1) | x i ∈ J} ↔ e x ∈ S := by rw [hpre]; rfl
    by_cases h1 : x ∈ {x ∈ cube (m + 1) | x i ∈ J}
    · rw [indicator_of_mem (hx.mp h1), e.symm_apply_apply]
      by_cases h2 : x ∈ K <;> simp [h1, h2]
    · rw [indicator_of_notMem (mt hx.mpr h1)]
      have : x ∉ {x ∈ cube (m + 1) | x i ∈ J} \ K := fun h => h1 h.1
      rw [indicator_of_notMem this]
  rw [hcomp]
  have hintS : Integrable (S.indicator fun q : ℝ × Space m =>
      Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm q)) (volume.prod volume) := by
    rw [integrable_indicator_iff hSm]
    have hfinS : (volume.prod volume) S < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top ((measure_mono hJsub).trans_lt isCompact_Icc.measure_lt_top)
        (Witnesses.cube_symmBody m).compact.measure_lt_top
    have : IsFiniteMeasure ((volume.prod volume).restrict S) := ⟨by simpa using hfinS⟩
    refine Integrable.of_bound
      ((measurable_const.indicator hKm.compl).comp e.symm.measurable).aestronglyMeasurable 1 ?_
    filter_upwards with q
    by_cases hq : e.symm q ∈ Kᶜ <;> simp [hq]
  rw [integral_prod _ hintS]
  have hinner : ∀ t : ℝ, (∫ y : Space m, S.indicator
      (fun q => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm q)) (t, y)) =
      J.indicator (fun s => (2 : ℝ) ^ m * condMissingProb K i s) t := by
    intro t
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      have hfun : (fun y : Space m => S.indicator
          (fun q => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm q)) (t, y)) =
          (cube m).indicator (fun y => (1 : ℝ) - K.indicator (fun _ => (1 : ℝ)) (e.symm (t, y))) := by
        ext y
        by_cases hy : y ∈ cube m
        · rw [indicator_of_mem (⟨ht, hy⟩ : (t, y) ∈ S), indicator_of_mem hy]
          by_cases hK : e.symm (t, y) ∈ K <;> simp [hK]
        · rw [indicator_of_notMem (fun h : (t, y) ∈ S => hy h.2), indicator_of_notMem hy]
      rw [hfun, integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet]
      have hfinm : IsFiniteMeasure (volume.restrict (cube m)) :=
        ⟨by simpa using (Witnesses.cube_symmBody m).compact.measure_lt_top⟩
      have hintK : IntegrableOn (fun y : Space m => K.indicator (fun _ => (1 : ℝ)) (e.symm (t, y)))
          (cube m) volume := by
        refine Integrable.of_bound
          ((measurable_const.indicator hKm).comp
            (e.symm.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1 ?_
        filter_upwards with y; by_cases hK : e.symm (t, y) ∈ K <;> simp [hK]
      rw [integral_sub (integrable_const 1) hintK, setIntegral_const, smul_eq_mul, mul_one,
        show volume.real (cube m) = (2 : ℝ) ^ m from Witnesses.vol_cube m,
        condMissingProb_eq_integral hKm hsub i t]
      have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      dsimp only [e]
      field_simp [h2ne]
    · rw [indicator_of_notMem ht]
      have hzero : (fun y : Space m => S.indicator
          (fun q => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm q)) (t, y)) = 0 := by
        ext y; simp [S, ht]
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator hJm, integral_const_mul, pow_succ]
  have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2ne]

private lemma retainedSlice_logConcave {m : ℕ} {K : Set (Space (m + 1))}
    (hKm : MeasurableSet K) (hKc : Convex ℝ K) (hsub : K ⊆ cube (m + 1)) (i : Fin (m + 1))
    (t₁ t₂ : ℝ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (1 - condMissingProb K i t₁) ^ (1 - θ) * (1 - condMissingProb K i t₂) ^ θ ≤
      1 - condMissingProb K i ((1 - θ) * t₁ + θ * t₂) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have h1θ : 0 < 1 - θ := by linarith
  set t := (1 - θ) * t₁ + θ * t₂ with ht_def
  let S : ℝ → Set (Space m) := fun s => {y : Space m | e.symm (s, y) ∈ K}
  have hSm : ∀ s, MeasurableSet (S s) := fun s =>
    (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hKm
  have hSsub : ∀ s, S s ⊆ cube m := fun s y hy => by
    have hQ := hsub hy; rw [Witnesses.cube_eq_pi] at hQ ⊢
    intro j _; simpa [e] using hQ (i.succAbove j) (mem_univ _)
  have hPL := PDE.PrekopaLeindlerProof.ennreal_vec m h1θ (by linarith : 1 - θ < 1)
    (f := (S t₁).indicator (1 : Space m → ℝ≥0∞))
    (g := (S t₂).indicator (1 : Space m → ℝ≥0∞))
    (k := (S t).indicator (1 : Space m → ℝ≥0∞))
    (measurable_const.indicator (hSm t₁))
    (measurable_const.indicator (hSm t₂))
    (measurable_const.indicator (hSm t))
    (fun x y => by
      have h11 : 1 - (1 - θ) = θ := by ring
      rw [h11]
      by_cases hx : x ∈ S t₁
      · by_cases hy : y ∈ S t₂
        · have hlin : e.symm (t, (1 - θ) • x + θ • y) =
              (1 - θ) • e.symm (t₁, x) + θ • e.symm (t₂, y) := by
            ext k; by_cases hki : k = i
            · subst hki; simp [e, ht_def]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [e]
          have hxy : (1 - θ) • x + θ • y ∈ S t := by
            change e.symm (t, (1 - θ) • x + θ • y) ∈ K
            rw [hlin]
            exact hKc hx hy h1θ.le hθ0.le (by ring)
          simp [hx, hy, hxy]
        · simp [hy, ENNReal.zero_rpow_of_pos hθ0]
      · simp [hx, ENNReal.zero_rpow_of_pos h1θ])
  have h11 : 1 - (1 - θ) = θ := by ring
  rw [h11] at hPL
  simp_rw [lintegral_indicator_one (hSm _)] at hPL
  have hfin : ∀ s, volume (S s) ≠ ⊤ := fun s =>
    ((measure_mono (hSsub s)).trans_lt (Witnesses.cube_symmBody m).compact.measure_lt_top).ne
  have hPL_real : volume.real (S t₁) ^ (1 - θ) * volume.real (S t₂) ^ θ ≤ volume.real (S t) := by
    have h1 : volume (S t₁) = ENNReal.ofReal (volume.real (S t₁)) :=
      (ENNReal.ofReal_toReal (hfin t₁)).symm
    have h2 : volume (S t₂) = ENNReal.ofReal (volume.real (S t₂)) :=
      (ENNReal.ofReal_toReal (hfin t₂)).symm
    have h3 : volume (S t) = ENNReal.ofReal (volume.real (S t)) :=
      (ENNReal.ofReal_toReal (hfin t)).symm
    rw [h1, h2, h3, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg h1θ.le,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hθ0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at hPL
    exact hPL
  have hq_eq : ∀ s, 1 - condMissingProb K i s = volume.real (S s) / (2 : ℝ) ^ m := by
    intro s; unfold condMissingProb; rw [show m + 1 - 1 = m by omega, coordSlice_vol_eq]; ring
  rw [hq_eq t₁, hq_eq t₂, hq_eq t]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [Real.div_rpow measureReal_nonneg h2pos.le, Real.div_rpow measureReal_nonneg h2pos.le,
    div_mul_div_comm, ← Real.rpow_add h2pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
  exact div_le_div_of_nonneg_right hPL_real h2pos.le

/-! ### Module 4: Elementary real & 1D convexity inequalities -/

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have hale := hle a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have htle := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale htle ht0 (ha0.trans hale)

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha' := hx a (Finset.mem_insert_self a t)
    have ht := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg fun i hi => (hx i (Finset.mem_insert_of_mem hi)).1
    have hprod_ge : (1 - x a) * (1 - ∑ i ∈ t, x i) ≤ (1 - x a) * ∏ i ∈ t, (1 - x i) :=
      mul_le_mul_of_nonneg_left ht (by linarith [ha'.2])
    nlinarith [ha'.1, hsum_nn]

private lemma mul_log_div_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x * Real.log (Real.exp 1 / x) ≤ y * Real.log (Real.exp 1 / y) := by
  have hmono : MonotoneOn (fun t : ℝ => t * (1 - Real.log t)) (Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · refine continuousOn_id.mul (continuousOn_const.sub ?_)
      exact Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1
    · refine differentiableOn_id.mul (differentiableOn_const _ |>.sub ?_)
      intro t ht; rw [interior_Ioc] at ht
      exact (Real.differentiableAt_log (ne_of_gt ht.1)).differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have hd : HasDerivAt (fun s : ℝ => s * (1 - Real.log s)) (-Real.log t) t := by
        have h1 := (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log ht.1.ne'))
        convert h1 using 1
        · ext s; simp
        · simp only [Pi.sub_apply, id_eq, zero_sub]; field_simp [ht.1.ne']; ring
      rw [hd.deriv]
      linarith [Real.log_nonpos ht.1.le ht.2.le]
  have h := hmono ⟨hx, hxy.trans hy⟩ ⟨lt_of_lt_of_le hx hxy, hy⟩ hxy
  rw [Real.log_div (Real.exp_pos 1).ne' hx.ne', Real.log_exp,
    Real.log_div (Real.exp_pos 1).ne' (lt_of_lt_of_le hx hxy).ne', Real.log_exp]
  exact h

private lemma tau_mul_log_le_a_pow {a : ℝ} (ha0 : 0 < a) :
    a ^ ((1 : ℝ) / 6) * Real.log (Real.exp 1 / a ^ ((1 : ℝ) / 6)) ≤ 8 * a ^ ((1 : ℝ) / 8) := by
  set τ := a ^ ((1 : ℝ) / 6)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ha0 _
  have hu0 : 0 < Real.exp 1 / τ := div_pos (Real.exp_pos 1) hτ0
  have hlog : Real.log (Real.exp 1 / τ) ≤ 4 * (Real.exp 1 / τ) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 ((1 : ℝ) / 4))
    rw [Real.log_rpow hu0] at h1
    linarith
  have he14 : (Real.exp 1) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have he4 : Real.exp 1 ≤ 2 ^ (4 : ℝ) := by
      have hthird : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
      have he13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        rw [Real.exp_neg] at hthird
        rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hthird; linarith
      have he1 : Real.exp 1 ≤ 27 / 8 := by
        have : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
          rw [← Real.exp_natCast_mul]; congr 1; norm_num
        rw [this]
        calc (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
              pow_le_pow_left₀ (Real.exp_pos _).le he13 3
          _ = 27 / 8 := by norm_num
      have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      linarith
    calc (Real.exp 1) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le he4 (by norm_num)
      _ = 2 := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpow_eq : τ * (τ ^ ((1 : ℝ) / 4))⁻¹ = a ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_neg hτ0.le, ← Real.rpow_one_add' hτ0.le (by norm_num : (1 : ℝ) + -((1 : ℝ) / 4) ≠ 0)]
    change (a ^ ((1 : ℝ) / 6)) ^ ((1 : ℝ) + -((1 : ℝ) / 4)) = a ^ ((1 : ℝ) / 8)
    rw [← Real.rpow_mul ha0.le]; congr 1; norm_num
  calc τ * Real.log (Real.exp 1 / τ)
      ≤ τ * (4 * (Real.exp 1 / τ) ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hlog hτ0.le
    _ = 4 * (Real.exp 1) ^ ((1 : ℝ) / 4) * (τ * (τ ^ ((1 : ℝ) / 4))⁻¹) := by
        rw [Real.div_rpow (Real.exp_pos 1).le hτ0.le, div_eq_mul_inv]; ring
    _ = 4 * (Real.exp 1) ^ ((1 : ℝ) / 4) * a ^ ((1 : ℝ) / 8) := by rw [hpow_eq]
    _ ≤ 4 * 2 * a ^ ((1 : ℝ) / 8) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha0.le _)
        linarith
    _ = 8 * a ^ ((1 : ℝ) / 8) := by ring

private lemma volume_real_convex_1d {U : Set ℝ} (hUc : Convex ℝ U) (hne : U.Nonempty)
    (hba : BddAbove U) (hbb : BddBelow U) :
    volume.real U = sSup U - sInf U := by
  have hle : sInf U ≤ sSup U := by
    obtain ⟨x, hx⟩ := hne; exact (csInf_le hbb hx).trans (le_csSup hba hx)
  have hsub1 : Ioo (sInf U) (sSup U) ⊆ U := by
    intro x hx
    obtain ⟨u, huU, hux⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨v, hvU, hxv⟩ := exists_lt_of_lt_csSup hne hx.2
    have huv : 0 < v - u := by linarith
    set θ := (x - u) / (v - u)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) huv.le
    have hθ1 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one huv).mpr (by linarith)
      linarith
    have hcomb : (1 - θ) • u + θ • v = x := by
      simp only [smul_eq_mul, θ]; field_simp [huv.ne']; ring
    rw [← hcomb]
    exact hUc huU hvU hθ1 hθ0 (by ring)
  have hsub2 : U ⊆ Icc (sInf U) (sSup U) := fun x hx => ⟨csInf_le hbb hx, le_csSup hba hx⟩
  have hv1 : volume.real (Ioo (sInf U) (sSup U)) ≤ volume.real U :=
    measureReal_mono hsub1 (by
      exact ((measure_mono hsub2).trans_lt isCompact_Icc.measure_lt_top).ne)
  have hv2 : volume.real U ≤ volume.real (Icc (sInf U) (sSup U)) :=
    measureReal_mono hsub2 isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_real_Ioo_of_le hle] at hv1
  rw [Real.volume_real_Icc_of_le hle] at hv2
  linarith

/-! ### Module 5: 1D case (`n = 1`) -/

private lemma lem_trim_summary_one {a₀ C : ℝ} (ha₀ : a₀ ≤ (1 / 2 : ℝ) ^ 48) (hC : 10 ≤ C)
    (K : Set (Space 1)) (hKc : Convex ℝ K) (hKcl : IsClosed K) (hsub : K ⊆ cube 1)
    (ha0 : 0 < missingFrac K) (ha1 : missingFrac K ≤ a₀) :
    let a := missingFrac K
    let τ := a ^ ((1 : ℝ) / 6)
    ∃ (K' : Set (Space 1)) (v A L : ℝ),
      Convex ℝ K' ∧ K' ⊆ cube 1 ∧
      0 < v ∧ v ≤ 1 ∧ 0 ≤ A ∧ 0 ≤ L ∧
      L ≤ C * A / τ ^ 3 ∧
      1 - v ≤ L ∧
      a = A + v * missingFrac K' ∧
      (∀ i : Fin 1, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
        condMissingProb K' i t ≤ 2 * τ) ∧
      v * missingTrace K' + (2 - C * a ^ ((1 : ℝ) / 8)) * A ≤ missingTrace K ∧
      |volFrac K * sqNorm (retainedCentroid K) -
        v * volFrac K' * sqNorm (retainedCentroid K')| ≤
        C * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := by
  intro a τ
  have ha_small : a ≤ 1 / 16 := by
    have : ((1 / 2 : ℝ) ^ 48) ≤ 1 / 16 := by norm_num
    linarith
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ha0 _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one ha0.le (by linarith) (by norm_num)
  refine ⟨cube 1, 1 - a, a, a, (Witnesses.cube_symmBody 1).convex, Subset.rfl,
    by linarith, by linarith, ha0.le, ha0.le, ?_, by linarith, ?_, ?_, ?_, ?_⟩
  · -- L ≤ C * A / τ^3
    have hτ3_pos : 0 < τ ^ 3 := pow_pos hτ0 3
    have hτ3_le1 : τ ^ 3 ≤ 1 := pow_le_one₀ hτ0.le hτ1
    rw [le_div_iff₀ hτ3_pos]
    nlinarith [ha0, hC]
  · -- a = A + v * missingFrac (cube 1)
    rw [Witnesses.cube_missingFrac 1, mul_zero, add_zero]
  · -- ∀ i, ∀ᵐ t ∈ [-1, 1], condMissingProb (cube 1) i t ≤ 2 * τ
    intro i
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h0 : condMissingProb (cube 1) i t = 0 := by
      unfold condMissingProb
      rw [show (1 : ℕ) - 1 = 0 by omega, pow_zero, div_one]
      have hsub_u : coordSlice (cube 1) i t = Set.univ := by
        ext y; simp only [coordSlice, mem_ofPred_eq, mem_univ, iff_true]
        rw [Witnesses.cube_eq_pi]; intro k _
        have hki : k = i := Subsingleton.elim k i
        subst hki; simpa [insertCoord] using ht
      rw [hsub_u]
      have h1 : volume.real (Set.univ : Set ({j : Fin 1 // j ≠ i} → ℝ)) = 1 := by
        have : IsEmpty {j : Fin 1 // j ≠ i} := ⟨fun ⟨j, hj⟩ => hj (Subsingleton.elim j i)⟩
        unfold Measure.real
        rw [show (volume : Measure ({j : Fin 1 // j ≠ i} → ℝ)) = Measure.pi (fun _ => volume) from rfl,
          Measure.pi_univ]
        simp
      rw [h1, sub_self]
    rw [h0]; linarith
  · -- Trace bound for 1D closed convex K ⊆ cube 1
    have htr_cube : missingTrace (cube 1) = 0 := by
      rw [missingTrace_eq_integral_totalScore (Witnesses.cube_symmBody 1).compact.isClosed.measurableSet]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_cubeProb_mem 1] with x hx
      simp [hx]
    rw [htr_cube, mul_zero, zero_add]
    let e1 : Space 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
    let U : Set ℝ := {t : ℝ | e1.symm t ∈ K}
    have hUc : Convex ℝ U := by
      intro x hx y hy r s hr hs hrs
      change e1.symm (r • x + s • y) ∈ K
      have heq : e1.symm (r • x + s • y) = r • e1.symm x + s • e1.symm y := by
        ext k; simp [e1]
      rw [heq]; exact hKc hx hy hr hs hrs
    have hUcl : IsClosed U := hKcl.preimage (continuous_pi fun _ => continuous_id)
    have hUsub : U ⊆ Icc (-1 : ℝ) 1 := fun t ht => by
      have hQ := hsub ht
      exact (Witnesses.cube_eq_pi 1 ▸ hQ) 0 (mem_univ 0)
    have hK_vol : volFrac K = volume.real U / 2 := by
      unfold volFrac vol Measure.real
      rw [pow_one]
      congr 2
      have hpre : e1 ⁻¹' U = K := by ext x; simp [U]
      rw [← hpre, hmp1.measure_preimage_equiv]
    have hUne : U.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have : volFrac K = 0 := by rw [hK_vol, hne]; simp
      have : a = 1 := by change missingFrac K = 1; unfold missingFrac; linarith
      linarith
    set u := sInf U
    set w := sSup U
    have hUba : BddAbove U := ⟨1, fun _ hx => (hUsub hx).2⟩
    have hUbb : BddBelow U := ⟨-1, fun _ hx => (hUsub hx).1⟩
    have hu_mem : u ∈ U := hUcl.csInf_mem hUne hUbb
    have hw_mem : w ∈ U := hUcl.csSup_mem hUne hUba
    have hu1 : -1 ≤ u := (hUsub hu_mem).1
    have hw1 : w ≤ 1 := (hUsub hw_mem).2
    have huw : u ≤ w := csInf_le hUbb hw_mem
    have hU_eq : U = Icc u w := by
      ext t; constructor
      · intro ht; exact ⟨csInf_le hUbb ht, le_csSup hUba ht⟩
      · intro ht
        rcases eq_or_lt_of_le ht.1 with rfl | hlt1
        · exact hu_mem
        · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
          · exact hw_mem
          · have huv : 0 < w - u := by linarith
            set θ := (t - u) / (w - u)
            have hcomb : (1 - θ) • u + θ • w = t := by
              simp only [smul_eq_mul, θ]; field_simp [huv.ne']; ring
            rw [← hcomb]
            exact hUc hu_mem hw_mem (by have : θ ≤ 1 := (div_le_one huv).mpr (by linarith); linarith)
              (div_nonneg (by linarith) huv.le) (by ring)
    have hvolU : volume.real U = w - u := by rw [hU_eq, Real.volume_real_Icc_of_le huw]
    have ha_eq : w - u = 2 - 2 * a := by
      have : a = 1 - (w - u) / 2 := by change missingFrac K = _; unfold missingFrac; rw [hK_vol, hvolU]
      linarith
    -- Compute missingTrace K explicitly via 1D integral!
    have htr_val : missingTrace K = ((u ^ 3 - u) - (w ^ 3 - w)) / 2 := by
      rw [missingTrace_eq_integral_totalScore hKcl.measurableSet]
      unfold cubeProb
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        pow_one, smul_eq_mul, ← integral_indicator (Witnesses.cube_symmBody 1).compact.isClosed.measurableSet]
      have htot : ∀ x : Space 1, totalScore x = 3 * (e1 x) ^ 2 - 1 := fun x => by
        simp [totalScore, coordScore, e1]
      have hcomp : (∫ x, (cube 1).indicator (Kᶜ.indicator totalScore) x) =
          ∫ t in Icc (-1 : ℝ) 1, Uᶜ.indicator (fun s : ℝ => 3 * s ^ 2 - 1) t := by
        rw [← integral_indicator measurableSet_Icc,
          ← hmp1.integral_comp e1.measurableEmbedding
            ((Icc (-1 : ℝ) 1).indicator (Uᶜ.indicator (fun s : ℝ => 3 * s ^ 2 - 1)))]
        congr 1; ext x
        have hxQ : x ∈ cube 1 ↔ e1 x ∈ Icc (-1 : ℝ) 1 := by
          rw [Witnesses.cube_eq_pi, mem_univ_pi]
          simp only [mem_Icc, e1, MeasurableEquiv.funUnique_apply]
          exact ⟨fun h => h 0, fun h k => by rw [Subsingleton.elim k 0]; exact h⟩
        have hxK : x ∈ K ↔ e1 x ∈ U := by simp [U]
        by_cases h1 : x ∈ cube 1
        · rw [indicator_of_mem h1, indicator_of_mem (hxQ.mp h1)]
          by_cases h2 : x ∈ K
          · rw [indicator_of_notMem (not_not.mpr h2), indicator_of_notMem (not_not.mpr (hxK.mp h2))]
          · rw [indicator_of_mem h2, indicator_of_mem (mt hxK.mpr h2), htot]
        · rw [indicator_of_notMem h1, indicator_of_notMem (mt hxQ.mpr h1)]
      rw [hcomp]
      have hsc_int : IntegrableOn (fun s : ℝ => 3 * s ^ 2 - 1) (Icc (-1 : ℝ) 1) volume :=
        (by fun_prop : Continuous fun s : ℝ => 3 * s ^ 2 - 1).continuousOn.integrableOn_compact isCompact_Icc
      have hsplit : (∫ t in Icc (-1 : ℝ) 1, Uᶜ.indicator (fun s : ℝ => 3 * s ^ 2 - 1) t) =
          (∫ t in Icc (-1 : ℝ) 1, (3 * t ^ 2 - 1 : ℝ)) - ∫ t in U, (3 * t ^ 2 - 1 : ℝ) := by
        have hadd : (∫ t in Icc (-1 : ℝ) 1, U.indicator (fun s : ℝ => 3 * s ^ 2 - 1) t) +
            (∫ t in Icc (-1 : ℝ) 1, Uᶜ.indicator (fun s : ℝ => 3 * s ^ 2 - 1) t) =
            ∫ t in Icc (-1 : ℝ) 1, (3 * t ^ 2 - 1 : ℝ) := by
          rw [← integral_add (hsc_int.indicator hUcl.measurableSet)
            (hsc_int.indicator hUcl.measurableSet.compl)]
          congr 1; ext t; by_cases ht : t ∈ U <;> simp [ht]
        have hU_int : (∫ t in Icc (-1 : ℝ) 1, U.indicator (fun s : ℝ => 3 * s ^ 2 - 1) t) =
            ∫ t in U, (3 * t ^ 2 - 1 : ℝ) := by
          rw [integral_indicator hUcl.measurableSet, Measure.restrict_restrict hUcl.measurableSet,
            inter_eq_left.mpr hUsub]
        linarith
      have hfull0 : (∫ t in Icc (-1 : ℝ) 1, (3 * t ^ 2 - 1 : ℝ)) = 0 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ => 3 * t ^ 2).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
        norm_num
      have hU_val : (∫ t in U, (3 * t ^ 2 - 1 : ℝ)) = (w ^ 3 - w) - (u ^ 3 - u) := by
        rw [hU_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huw,
          intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ => 3 * t ^ 2).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
        ring
      rw [hsplit, hfull0, hU_val]; ring
    rw [htr_val]
    set α := u + 1
    set β := 1 - w
    have hα0 : 0 ≤ α := by linarith
    have hβ0 : 0 ≤ β := by linarith
    have hαβ : α + β = 2 * a := by linarith
    have halg : ((u ^ 3 - u) - (w ^ 3 - w)) / 2 =
        2 * a - (3 / 2 : ℝ) * (α ^ 2 + β ^ 2) + (1 / 2 : ℝ) * (α ^ 3 + β ^ 3) := by
      have hu' : u = α - 1 := by linarith
      have hw' : w = 1 - β := by linarith
      rw [hu', hw']; linear_combination hαβ
    have hsq : α ^ 2 + β ^ 2 ≤ 4 * a ^ 2 := by nlinarith
    have hcub : 0 ≤ α ^ 3 + β ^ 3 := by positivity
    have ha_pow : a ≤ a ^ ((1 : ℝ) / 8) := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge ha0 (by linarith : a ≤ 1) (by norm_num : (1 : ℝ) / 8 ≤ 1)
      rwa [Real.rpow_one] at h1
    have h6 : 6 * a ^ 2 ≤ C * a ^ ((1 : ℝ) / 8) * a := by
      have h1 : 6 * a ≤ C * a ^ ((1 : ℝ) / 8) := by nlinarith [hC, ha_pow, ha0]
      nlinarith [ha0]
    nlinarith [halg, hsq, hcub, h6]
  · -- Centroid difference bound for 1D closed convex K ⊆ cube 1
    have hcent_cube : retainedCentroid (cube 1) = 0 := by
      unfold retainedCentroid
      rw [Witnesses.cube_volFrac 1]; simp only [one_ne_zero, ↓reduceIte]
      ext i; rw [integral_indicator (Witnesses.cube_symmBody 1).compact.isClosed.measurableSet]
      have h1 : (∫ x in cube 1, x i ∂(cubeProb 1)) = ∫ x, x i ∂(cubeProb 1) := by
        rw [← integral_indicator (Witnesses.cube_symmBody 1).compact.isClosed.measurableSet]
        exact integral_congr_ae ((ae_cubeProb_mem 1).mono fun x hx => indicator_of_mem hx _)
      rw [h1, integral_coord_cubeProb, zero_div]; rfl
    rw [hcent_cube, show sqNorm (0 : Space 1) = 0 by simp [sqNorm], mul_zero, sub_zero]
    have hp : volFrac K = 1 - a := by change volFrac K = 1 - missingFrac K; unfold missingFrac; ring
    have hp_pos : 0 < volFrac K := by linarith
    have hp_ge : 1 / 2 ≤ volFrac K := by linarith
    have hcent_bd : |retainedCentroid K 0| ≤ 2 * a := by
      unfold retainedCentroid
      rw [ite_eq_right_iff.mpr (fun h => absurd h hp_pos.ne')]
      have hcomp_eq : (∫ x, K.indicator (fun y => y 0) x ∂(cubeProb 1)) =
          -(∫ x, Kᶜ.indicator (fun y => y 0) x ∂(cubeProb 1)) := by
        have h0 := integral_coord_cubeProb 1 0
        have hint : Integrable (fun x : Space 1 => x 0) (cubeProb 1) := by
          unfold cubeProb
          exact ((continuous_apply 0).continuousOn.integrableOn_compact
            (Witnesses.cube_symmBody 1).compact).smul_measure (by simp)
        have hadd : (∫ x, K.indicator (fun y => y 0) x ∂(cubeProb 1)) +
            (∫ x, Kᶜ.indicator (fun y => y 0) x ∂(cubeProb 1)) = ∫ x, x 0 ∂(cubeProb 1) := by
          rw [← integral_add (hint.indicator hKcl.measurableSet) (hint.indicator hKcl.measurableSet.compl)]
          congr 1; ext x; by_cases hx : x ∈ K <;> simp [hx]
        linarith
      rw [hcomp_eq, abs_div, abs_neg, abs_of_pos hp_pos]
      have hnum : |∫ x, Kᶜ.indicator (fun y => y 0) x ∂(cubeProb 1)| ≤ a := by
        calc |∫ x, Kᶜ.indicator (fun y => y 0) x ∂(cubeProb 1)|
            ≤ ∫ x, |Kᶜ.indicator (fun y => y 0) x| ∂(cubeProb 1) := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun x : Space 1 => Kᶜ.indicator (fun y => y 0) x)
          _ ≤ ∫ x, Kᶜ.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb 1) := by
              have hint1 : Integrable (fun x : Space 1 => |Kᶜ.indicator (fun y => y 0) x|) (cubeProb 1) := by
                have hint : Integrable (fun x : Space 1 => x 0) (cubeProb 1) := by
                  unfold cubeProb
                  exact ((continuous_apply 0).continuousOn.integrableOn_compact
                    (Witnesses.cube_symmBody 1).compact).smul_measure (by simp)
                exact (hint.indicator hKcl.measurableSet.compl).abs
              have hint2 : Integrable (Kᶜ.indicator (fun _ => (1 : ℝ))) (cubeProb 1) := by
                have := cubeProb_isProbabilityMeasure 1
                exact (integrable_const 1).indicator hKcl.measurableSet.compl
              refine integral_mono_ae hint1 hint2 ((ae_cubeProb_mem 1).mono fun x hx => ?_)
              by_cases hxK : x ∈ K
              · simp [hxK]
              · simp only [mem_compl_iff, hxK, not_false_eq_true, indicator_of_mem]
                exact abs_le.mpr ((Witnesses.cube_eq_pi 1 ▸ hx) 0 (mem_univ 0))
          _ = a := by
              rw [integral_indicator hKcl.measurableSet.compl, setIntegral_const, smul_eq_mul,
                mul_one, ← missingFrac_eq_cubeProb hKcl.measurableSet hsub]
      rw [div_le_iff₀ hp_pos]; nlinarith
    have hsq_bd : sqNorm (retainedCentroid K) ≤ 4 * a ^ 2 := by
      unfold sqNorm; rw [Fin.sum_univ_one]
      have : (retainedCentroid K 0) ^ 2 = |retainedCentroid K 0| ^ 2 := (sq_abs _).symm
      rw [this]; nlinarith [abs_nonneg (retainedCentroid K 0)]
    have hlog1 : 1 ≤ Real.log (Real.exp 1 / a) := by
      rw [Real.log_div (Real.exp_pos 1).ne' ha0.ne', Real.log_exp]
      linarith [Real.log_nonpos ha0.le (by linarith : a ≤ 1)]
    have ha_le_sqrt : a ≤ Real.sqrt (a * Real.log (Real.exp 1 / a)) := by
      rw [Real.le_sqrt ha0.le (mul_nonneg ha0.le (by linarith))]
      nlinarith
    have hsq_nn : 0 ≤ sqNorm (retainedCentroid K) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_of_nonneg (mul_nonneg hp_pos.le hsq_nn)]
    have hvp1 : volFrac K ≤ 1 := by linarith
    calc volFrac K * sqNorm (retainedCentroid K)
        ≤ 1 * (4 * a ^ 2) := mul_le_mul hvp1 hsq_bd hsq_nn zero_le_one
      _ = 4 * a * a := by ring
      _ ≤ C * a * Real.sqrt (a * Real.log (Real.exp 1 / a)) :=
          mul_le_mul (by nlinarith) ha_le_sqrt ha0.le (by nlinarith)

/-! ### Module 6: Face strip trace lower bound (`n = m + 1`, `1 ≤ m`) -/

private lemma totalScore_diagAffine_diff {k : ℕ} (c lam : Fin k → ℝ)
    (hlam : ∀ j, 0 < lam j ∧ lam j ≤ 1 ∧ |c j| ≤ 1 - lam j)
    {y : Space k} (hy : y ∈ cube k) :
    |totalScore (diagAffineEquiv c lam (fun j => (hlam j).1) y) - totalScore y| ≤
      12 * ∑ j : Fin k, (1 - lam j) := by
  unfold totalScore
  rw [← Finset.sum_sub_distrib]
  calc |∑ j : Fin k, (coordScore j (diagAffineEquiv c lam (fun j => (hlam j).1) y) - coordScore j y)|
      ≤ ∑ j : Fin k, |coordScore j (diagAffineEquiv c lam (fun j => (hlam j).1) y) - coordScore j y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, (12 * (1 - lam j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hyj : |y j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hy) j (mem_univ j))
        have hcj := (hlam j).2.2
        have hl1 := (hlam j).2.1
        have hl0 := (hlam j).1
        set xj := c j + lam j * y j
        have hxj1 : |xj| ≤ 1 := by
          calc |c j + lam j * y j| ≤ |c j| + |lam j * y j| := abs_add_le _ _
            _ = |c j| + lam j * |y j| := by rw [abs_mul, abs_of_pos hl0]
            _ ≤ (1 - lam j) + lam j * 1 := by nlinarith
            _ = 1 := by ring
        have hdiff : |xj - y j| ≤ 2 * (1 - lam j) := by
          have heq : xj - y j = c j + (-(1 - lam j)) * y j := by simp only [xj]; ring
          have hterm : |-(1 - lam j) * y j| = (1 - lam j) * |y j| := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by linarith)]
          rw [heq]
          calc |c j + -(1 - lam j) * y j| ≤ |c j| + |-(1 - lam j) * y j| := abs_add_le _ _
            _ = |c j| + (1 - lam j) * |y j| := by rw [hterm]
            _ ≤ (1 - lam j) + (1 - lam j) * 1 := by nlinarith
            _ = 2 * (1 - lam j) := by ring
        have hsum2 : |xj + y j| ≤ 2 := by
          calc |xj + y j| ≤ |xj| + |y j| := abs_add_le _ _
            _ ≤ 1 + 1 := by linarith
            _ = 2 := by norm_num
        have hrew : coordScore j (diagAffineEquiv c lam (fun j => (hlam j).1) y) - coordScore j y =
            3 * ((xj - y j) * (xj + y j)) := by
          simp only [coordScore, diagAffineEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, xj]
          ring
        rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        nlinarith [abs_nonneg (xj - y j), abs_nonneg (xj + y j)]
    _ = 12 * ∑ j : Fin k, (1 - lam j) := by rw [Finset.mul_sum]

set_option maxHeartbeats 800000 in
private lemma strip_trace_lower {m : ℕ} (_hm : 1 ≤ m) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hLC : ∀ (f : Space m → ℝ),
      (∀ x ∈ cube m, 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube m, ∀ y ∈ cube m, ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
      Integrable f (cubeProb m) → 0 < (∫ x, f x ∂(cubeProb m)) →
      -C₁ * (∑ k : Fin m, (∫ x, x k * f x ∂(cubeProb m)) ^ 2) / (∫ x, f x ∂(cubeProb m)) ≤
        -(∫ x, totalScore x * f x ∂(cubeProb m)))
    (hBM : ∀ (h : Space m → ℝ),
      Measurable h → (∀ x ∈ cube m, 0 ≤ h x ∧ h x ≤ 1) →
      let b : ℝ := ∫ x, h x ∂(cubeProb m)
      0 < b →
      ∑ k : Fin m, (∫ x, x k * h x ∂(cubeProb m)) ^ 2 ≤
        (C₂ * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2)
    {K : Set (Space (m + 1))} (hKcl : IsClosed K) (hKc : Convex ℝ K) (hKsub : K ⊆ cube (m + 1))
    (i : Fin (m + 1))
    {aJ bJ τ L : ℝ} (hab : aJ < bJ)
    (J : Set ℝ) (hJm : MeasurableSet J) (hJc : Convex ℝ J)
    (hJ1 : Ioo aJ bJ ⊆ J) (hJ2 : J ⊆ Icc aJ bJ) (hJsub : J ⊆ Icc (-1 : ℝ) 1)
    (hJabs : ∀ t ∈ J, 1 - (bJ - aJ) ≤ |t|)
    (hJmiss : (∫ t in J, condMissingProb K i t) ≤ 2 * τ * (bJ - aJ))
    (c' lam' : Fin m → ℝ)
    (hlam' : ∀ k, 0 < lam' k ∧ lam' k ≤ 1 ∧ |c' k| ≤ 1 - lam' k)
    (hLsum : ∑ k : Fin m, (1 - lam' k) ≤ L)
    (hw_ge : (1 / 2 : ℝ) ≤ ∏ k : Fin m, lam' k)
    (hτ0 : 0 < τ) (hτ_small : 4 * τ ≤ 1 / 2)
    (_hL0 : 0 ≤ L) (hℓ_le : bJ - aJ ≤ 2 * L) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
    let Btr : Set (Space m) := Set.univ.pi (fun k => Icc (c' k - lam' k) (c' k + lam' k))
    let S : Set (Space (m + 1)) := e ⁻¹' (J ×ˢ Btr)
    let AS : ℝ := (cubeProb (m + 1)).real (S \ K)
    (2 - 24 * L - 8 * C₁ * C₂ ^ 2 * τ * Real.log (Real.exp 1 / τ)) * AS ≤
      ∫ x in S, Kᶜ.indicator totalScore x ∂(cubeProb (m + 1)) := by
  intro e Btr S AS
  set ℓ := bJ - aJ with hℓ_def
  have hℓ_pos : 0 < ℓ := sub_pos.mpr hab
  have hvolJ : volume.real J = ℓ := by
    have h1 : volume.real (Ioo aJ bJ) ≤ volume.real J :=
      measureReal_mono hJ1 ((measure_mono hJ2).trans_lt isCompact_Icc.measure_lt_top).ne
    have h2 : volume.real J ≤ volume.real (Icc aJ bJ) :=
      measureReal_mono hJ2 isCompact_Icc.measure_lt_top.ne
    rw [Real.volume_real_Ioo_of_le hab.le] at h1
    rw [Real.volume_real_Icc_of_le hab.le] at h2
    linarith
  have hBtr_m : MeasurableSet Btr := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBtr_sub : Btr ⊆ cube m := by
    intro z hz; rw [Witnesses.cube_eq_pi]; intro k _
    have hk := hz k (mem_univ k)
    have hck := abs_le.mp (hlam' k).2.2
    exact ⟨by linarith [hk.1, hck.1], by linarith [hk.2, hck.2]⟩
  have hSm : MeasurableSet S := e.measurable (hJm.prod hBtr_m)
  have hSsub : S ⊆ cube (m + 1) := by
    intro x hx
    rw [Witnesses.cube_eq_pi]; intro k _
    by_cases hki : k = i
    · subst hki; exact hJsub hx.1
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      exact (Witnesses.cube_eq_pi m ▸ hBtr_sub hx.2) j (mem_univ j)
  have hAS_nn : 0 ≤ AS := measureReal_nonneg
  by_cases hAS0 : AS = 0
  · have hnull : cubeProb (m + 1) (S \ K) = 0 := by
      have := cubeProb_isProbabilityMeasure (m + 1)
      have hto : ((cubeProb (m + 1)) (S \ K)).toReal = 0 := hAS0
      rw [ENNReal.toReal_eq_zero_iff] at hto
      exact hto.resolve_right (measure_ne_top _ _)
    have hae0 : ∀ᵐ x ∂((cubeProb (m + 1)).restrict S), Kᶜ.indicator totalScore x = 0 := by
      rw [ae_restrict_iff' hSm]
      have hnot : ∀ᵐ x ∂(cubeProb (m + 1)), x ∉ S \ K := by
        rw [ae_iff]
        exact measure_mono_null (fun x hx => by simpa only [mem_ofPred_eq, not_not] using hx) hnull
      filter_upwards [hnot] with x hx hxS
      have hxK : x ∈ K := by by_contra h; exact hx ⟨hxS, h⟩
      simp [hxK]
    rw [hAS0, mul_zero, integral_eq_zero_of_ae hae0]
  have hAS_pos : 0 < AS := lt_of_le_of_ne hAS_nn (Ne.symm hAS0)
  -- Split totalScore x = coordScore i x + totalScore (e x).2
  have htot_split : ∀ x : Space (m + 1), totalScore x = coordScore i x + totalScore (e x).2 := by
    intro x; unfold totalScore
    rw [Fin.sum_univ_succAbove _ i]; rfl
  have hint_ci : IntegrableOn (Kᶜ.indicator (coordScore i)) S (cubeProb (m + 1)) := by
    have hc : Continuous (coordScore i) := by unfold coordScore; fun_prop
    have hi : Integrable (coordScore i) (cubeProb (m + 1)) := by
      unfold cubeProb
      exact (hc.continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
    exact (hi.indicator hKcl.measurableSet.compl).integrableOn
  have hint_tr : IntegrableOn (Kᶜ.indicator (fun x => totalScore (e x).2)) S (cubeProb (m + 1)) := by
    have hc : Continuous (fun x : Space (m + 1) => totalScore (e x).2) := by
      have hrew : (fun x : Space (m + 1) => totalScore (e x).2) =
          fun x => ∑ k : Fin m, coordScore (i.succAbove k) x := by
        ext x; unfold totalScore coordScore; rfl
      rw [hrew]; unfold coordScore; fun_prop
    have hi : Integrable (fun x : Space (m + 1) => totalScore (e x).2) (cubeProb (m + 1)) := by
      unfold cubeProb
      exact (hc.continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
    exact (hi.indicator hKcl.measurableSet.compl).integrableOn
  have hsplit_int : (∫ x in S, Kᶜ.indicator totalScore x ∂(cubeProb (m + 1))) =
      (∫ x in S, Kᶜ.indicator (coordScore i) x ∂(cubeProb (m + 1))) +
      (∫ x in S, Kᶜ.indicator (fun x => totalScore (e x).2) x ∂(cubeProb (m + 1))) := by
    have hfun : Kᶜ.indicator totalScore =
        fun x => Kᶜ.indicator (coordScore i) x + Kᶜ.indicator (fun z => totalScore (e z).2) x := by
      ext x; by_cases hx : x ∈ K <;> simp [hx, htot_split]
    rw [hfun, integral_add hint_ci hint_tr]
  -- Part 1: coordinate i score on S \ K is ≥ 2 - 12 * L
  have hterm1 : (2 - 12 * L) * AS ≤ ∫ x in S, Kᶜ.indicator (coordScore i) x ∂(cubeProb (m + 1)) := by
    have hint_const : IntegrableOn (Kᶜ.indicator (fun _ : Space (m + 1) => 2 - 12 * L)) S (cubeProb (m + 1)) := by
      have := cubeProb_isProbabilityMeasure (m + 1)
      exact ((integrable_const (2 - 12 * L)).indicator hKcl.measurableSet.compl).integrableOn
    have hle := integral_mono_ae hint_const hint_ci (by
      change ∀ᵐ x ∂((cubeProb (m + 1)).restrict S),
        Kᶜ.indicator (fun _ : Space (m + 1) => 2 - 12 * L) x ≤ Kᶜ.indicator (coordScore i) x
      rw [ae_restrict_iff' hSm]
      refine Eventually.of_forall fun x hxS => ?_
      by_cases hxK : x ∈ K
      · simp [hxK]
      · simp only [mem_compl_iff, hxK, not_false_eq_true, indicator_of_mem, coordScore]
        have hxi : x i ∈ J := hxS.1
        have habs : 1 - ℓ ≤ |x i| := hJabs (x i) hxi
        have hsq : 1 - 2 * ℓ ≤ (x i) ^ 2 := by
          by_cases h0 : 0 ≤ 1 - ℓ
          · have h1 : (1 - ℓ) ^ 2 ≤ |x i| ^ 2 := by nlinarith [habs, abs_nonneg (x i)]
            rw [sq_abs] at h1
            nlinarith [sq_nonneg ℓ]
          · nlinarith [sq_nonneg (x i)]
        nlinarith [hℓ_le])
    have hval : (∫ x in S, Kᶜ.indicator (fun _ : Space (m + 1) => 2 - 12 * L) x ∂(cubeProb (m + 1))) =
        (2 - 12 * L) * AS := by
      rw [integral_indicator hKcl.measurableSet.compl, Measure.restrict_restrict hKcl.measurableSet.compl,
        setIntegral_const, smul_eq_mul, mul_comm]
      congr 2; ext x; simp [and_comm]
    linarith
  -- Part 2: Fubini & transverse affine rescaling on S
  let φ := diagAffineEquiv c' lam' (fun k => (hlam' k).1)
  set w : ℝ := ∏ k : Fin m, lam' k with hw_def
  have hw_pos : 0 < w := Finset.prod_pos fun k _ => (hlam' k).1
  have hw_le1 : w ≤ 1 :=
    prod_le_one_of_nonneg Finset.univ lam' (fun k _ => (hlam' k).1.le) (fun k _ => (hlam' k).2.1)
  let g : Space m → ℝ := fun y => (∫ t in J, Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) / ℓ
  let f : Space m → ℝ := fun y => 1 - g y
  have hf_eq : ∀ y : Space m, f y = (∫ t in J, K.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) / ℓ := by
    intro y; dsimp only [f, g]
    have hfinJ : IsFiniteMeasure (volume.restrict J) :=
      ⟨by simpa using (measure_mono hJsub).trans_lt isCompact_Icc.measure_lt_top⟩
    have hint1 : IntegrableOn (fun t : ℝ => K.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) J volume := by
      refine Integrable.of_bound
        ((measurable_const.indicator hKcl.measurableSet).comp
          (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1 ?_
      filter_upwards with t; by_cases h : e.symm (t, φ y) ∈ K <;> simp [h]
    have hint2 : IntegrableOn (fun t : ℝ => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) J volume := by
      refine Integrable.of_bound
        ((measurable_const.indicator hKcl.measurableSet.compl).comp
          (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1 ?_
      filter_upwards with t; by_cases h : e.symm (t, φ y) ∈ K <;> simp [h]
    have hadd : (∫ t in J, K.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) +
        (∫ t in J, Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) = ℓ := by
      rw [← integral_add hint1 hint2]
      have h1 : (fun t : ℝ => K.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y)) +
          Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) = fun _ => 1 := by
        ext t; by_cases h : e.symm (t, φ y) ∈ K <;> simp [h]
      rw [h1, setIntegral_const, smul_eq_mul, mul_one, hvolJ]
    field_simp [hℓ_pos.ne']; linarith
  have hgm : Measurable g := by
    have heq : g = fun y => (∫ t : ℝ, (J ×ˢ Set.univ).indicator
        (fun q : ℝ × Space m => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))) (t, y)) / ℓ := by
      ext y; dsimp only [g]; congr 1
      rw [← integral_indicator hJm]
      congr 1; ext t; by_cases ht : t ∈ J <;> simp [ht]
    rw [heq]
    have hm : Measurable (fun q : ℝ × Space m => (J ×ˢ Set.univ).indicator
        (fun q => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))) q) :=
      ((measurable_const.indicator hKcl.measurableSet.compl).comp
        (e.symm.measurable.comp (measurable_fst.prodMk (φ.measurable.comp measurable_snd)))).indicator
        (hJm.prod MeasurableSet.univ)
    exact (hm.stronglyMeasurable.integral_prod_left'.measurable).div_const ℓ
  have hfm : Measurable f := measurable_const.sub hgm
  have hg_bd : ∀ y : Space m, 0 ≤ g y ∧ g y ≤ 1 := by
    intro y; dsimp only [g]
    have hfinJ : IsFiniteMeasure (volume.restrict J) :=
      ⟨by simpa using (measure_mono hJsub).trans_lt isCompact_Icc.measure_lt_top⟩
    have hint : IntegrableOn (fun t : ℝ => Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) J volume := by
      refine Integrable.of_bound
        ((measurable_const.indicator hKcl.measurableSet.compl).comp
          (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1 ?_
      filter_upwards with t; by_cases h : e.symm (t, φ y) ∈ K <;> simp [h]
    constructor
    · exact div_nonneg (setIntegral_nonneg hJm fun t _ => by by_cases h : e.symm (t, φ y) ∈ K <;> simp [h]) hℓ_pos.le
    · rw [div_le_one hℓ_pos]
      calc ∫ t in J, Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))
          ≤ ∫ _t in J, (1 : ℝ) := setIntegral_mono_on hint (integrable_const 1) hJm fun t _ => by
            by_cases h : e.symm (t, φ y) ∈ K <;> simp [h]
        _ = ℓ := by rw [setIntegral_const, smul_eq_mul, mul_one, hvolJ]
  have hf_bd : ∀ y : Space m, 0 ≤ f y ∧ f y ≤ 1 := fun y =>
    ⟨by linarith [(hg_bd y).2], by linarith [(hg_bd y).1]⟩
  -- Fubini helper for continuous Ψ : Space m → ℝ on S
  have hFub_strip : ∀ (Ψ : Space m → ℝ), Continuous Ψ →
      (∫ x in S, Kᶜ.indicator (fun x => Ψ (e x).2) x ∂(cubeProb (m + 1))) =
        (w * ℓ / 2) * ∫ y, Ψ (φ y) * g y ∂(cubeProb m) := by
    intro Ψ hΨ
    have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
    unfold cubeProb
    rw [Measure.restrict_smul, Measure.restrict_restrict hSm, inter_eq_left.mpr hSsub,
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      smul_eq_mul, smul_eq_mul, ← integral_indicator hSm]
    have hcomp1 : (∫ x, S.indicator (Kᶜ.indicator (fun x => Ψ (e x).2)) x) =
        ∫ q : ℝ × Space m, (J ×ˢ Btr).indicator
          (fun q => Kᶜ.indicator (fun _ => Ψ q.2) (e.symm q)) q ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hmp.integral_comp e.measurableEmbedding]
      congr 1; ext x
      have hxS : x ∈ S ↔ e x ∈ J ×ˢ Btr := Iff.rfl
      by_cases h1 : x ∈ S
      · rw [indicator_of_mem h1, indicator_of_mem (hxS.mp h1), e.symm_apply_apply]
        by_cases h2 : x ∈ K <;> simp [h2]
      · rw [indicator_of_notMem h1, indicator_of_notMem (mt hxS.mpr h1)]
    rw [hcomp1]
    obtain ⟨MΨ, hMΨ⟩ := (Witnesses.cube_symmBody m).compact.exists_bound_of_continuousOn hΨ.continuousOn
    have hMΨ0 : 0 ≤ MΨ := le_trans (norm_nonneg _) (hMΨ 0 (by rw [Witnesses.cube_eq_pi]; intro _ _; norm_num))
    have hint_JB : Integrable ((J ×ˢ Btr).indicator
        (fun q : ℝ × Space m => Kᶜ.indicator (fun _ => Ψ q.2) (e.symm q))) (volume.prod volume) := by
      rw [integrable_indicator_iff (hJm.prod hBtr_m)]
      have hfin : (volume.prod volume) (J ×ˢ Btr) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top ((measure_mono hJsub).trans_lt isCompact_Icc.measure_lt_top)
          ((measure_mono hBtr_sub).trans_lt (Witnesses.cube_symmBody m).compact.measure_lt_top)
      have : IsFiniteMeasure ((volume.prod volume).restrict (J ×ˢ Btr)) := ⟨by simpa using hfin⟩
      have hm_fun : Measurable (fun q : ℝ × Space m => Kᶜ.indicator (fun _ => Ψ q.2) (e.symm q)) := by
        have hrew : (fun q : ℝ × Space m => Kᶜ.indicator (fun _ => Ψ q.2) (e.symm q)) =
            fun q => Ψ q.2 * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm q) := by
          ext q; by_cases h : e.symm q ∈ K <;> simp [h]
        rw [hrew]
        exact (hΨ.measurable.comp measurable_snd).mul
          ((measurable_const.indicator hKcl.measurableSet.compl).comp e.symm.measurable)
      refine Integrable.of_bound hm_fun.aestronglyMeasurable MΨ ?_
      filter_upwards [ae_restrict_mem (hJm.prod hBtr_m)] with q hq
      by_cases h : e.symm q ∈ K
      · simp [h, hMΨ0]
      · simp only [mem_compl_iff, h, not_false_eq_true, indicator_of_mem]
        exact hMΨ q.2 (hBtr_sub hq.2)
    rw [integral_prod _ hint_JB]
    have hinner1 : ∀ t : ℝ, (∫ z : Space m, (J ×ˢ Btr).indicator
        (fun q => Kᶜ.indicator (fun _ => Ψ q.2) (e.symm q)) (t, z)) =
        w * ∫ y : Space m, (J ×ˢ cube m).indicator
          (fun q : ℝ × Space m => Ψ (φ q.2) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))) (t, y) := by
      intro t
      by_cases ht : t ∈ J
      · have hL : (fun z : Space m => (J ×ˢ Btr).indicator
            (fun q => Kᶜ.indicator (fun _ => Ψ q.2) (e.symm q)) (t, z)) =
            Btr.indicator (fun z => Kᶜ.indicator (fun _ => Ψ z) (e.symm (t, z))) := by
          ext z; by_cases hz : z ∈ Btr <;> simp [ht, hz]
        have hR : (fun y : Space m => (J ×ˢ cube m).indicator
            (fun q : ℝ × Space m => Ψ (φ q.2) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))) (t, y)) =
            (cube m).indicator (fun y => Ψ (φ y) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) := by
          ext y; by_cases hy : y ∈ cube m <;> simp [ht, hy]
        rw [hL, hR, integral_indicator hBtr_m, integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet,
          integral_box_diagAffine c' lam' (fun k => (hlam' k).1)]
        congr 1; refine setIntegral_congr_fun (Witnesses.cube_symmBody m).compact.isClosed.measurableSet fun y _ => ?_
        by_cases h : e.symm (t, φ y) ∈ K <;> simp [h, φ]
      · have hL : (fun z : Space m => (J ×ˢ Btr).indicator
            (fun q => Kᶜ.indicator (fun _ => Ψ q.2) (e.symm q)) (t, z)) = 0 := by ext z; simp [ht]
        have hR : (fun y : Space m => (J ×ˢ cube m).indicator
            (fun q : ℝ × Space m => Ψ (φ q.2) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))) (t, y)) = 0 := by
          ext y; simp [ht]
        simp [hL, hR]
    simp_rw [hinner1]
    rw [integral_const_mul]
    have hint_JQ : Integrable ((J ×ˢ cube m).indicator
        (fun q : ℝ × Space m => Ψ (φ q.2) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))))
        (volume.prod volume) := by
      rw [integrable_indicator_iff (hJm.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)]
      have hfin : (volume.prod volume) (J ×ˢ cube m) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top ((measure_mono hJsub).trans_lt isCompact_Icc.measure_lt_top)
          (Witnesses.cube_symmBody m).compact.measure_lt_top
      have : IsFiniteMeasure ((volume.prod volume).restrict (J ×ˢ cube m)) := ⟨by simpa using hfin⟩
      have hm_fun : Measurable (fun q : ℝ × Space m =>
          Ψ (φ q.2) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))) :=
        (hΨ.measurable.comp (φ.measurable.comp measurable_snd)).mul
          ((measurable_const.indicator hKcl.measurableSet.compl).comp
            (e.symm.measurable.comp (measurable_fst.prodMk (φ.measurable.comp measurable_snd))))
      refine Integrable.of_bound hm_fun.aestronglyMeasurable MΨ ?_
      filter_upwards [ae_restrict_mem (hJm.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)] with q hq
      have hφq : φ q.2 ∈ cube m := hBtr_sub ((diagAffineEquiv_mem_box_iff c' lam' (fun k => (hlam' k).1) q.2).mpr hq.2)
      by_cases h : e.symm (q.1, φ q.2) ∈ K
      · simp [h, hMΨ0]
      · simp only [mem_compl_iff, h, not_false_eq_true, indicator_of_mem, mul_one]
        exact hMΨ (φ q.2) hφq
    rw [← integral_prod _ hint_JQ, integral_prod_symm _ hint_JQ]
    have hinner2 : ∀ y : Space m, (∫ t : ℝ, (J ×ˢ cube m).indicator
        (fun q : ℝ × Space m => Ψ (φ q.2) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))) (t, y)) =
        (cube m).indicator (fun z => ℓ * (Ψ (φ z) * g z)) y := by
      intro y
      by_cases hy : y ∈ cube m
      · rw [indicator_of_mem hy]
        have hfun : (fun t : ℝ => (J ×ˢ cube m).indicator
            (fun q : ℝ × Space m => Ψ (φ q.2) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))) (t, y)) =
            J.indicator (fun t => Ψ (φ y) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ y))) := by
          ext t; by_cases ht : t ∈ J <;> simp [ht, hy]
        rw [hfun, integral_indicator hJm, integral_const_mul]
        dsimp only [g]; field_simp [hℓ_pos.ne']
      · rw [indicator_of_notMem hy]
        have h0 : (fun t : ℝ => (J ×ˢ cube m).indicator
            (fun q : ℝ × Space m => Ψ (φ q.2) * Kᶜ.indicator (fun _ => (1 : ℝ)) (e.symm (q.1, φ q.2))) (t, y)) = 0 := by
          ext t; simp [hy]
        simp [h0]
    simp_rw [hinner2]
    rw [integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet, integral_const_mul,
      pow_succ]
    have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2ne]
  -- Express AS = (w * ℓ / 2) * b where b = ∫ g ∂cubeProb m
  set b : ℝ := ∫ y, g y ∂(cubeProb m) with hb_def
  have hAS_eq : AS = (w * ℓ / 2) * b := by
    have h1 := hFub_strip (fun _ => (1 : ℝ)) continuous_const
    simp only [one_mul] at h1
    have hL : (∫ x in S, Kᶜ.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 1))) = AS := by
      rw [integral_indicator hKcl.measurableSet.compl, Measure.restrict_restrict hKcl.measurableSet.compl,
        setIntegral_const, smul_eq_mul, mul_one]
      congr 1; ext x; simp [and_comm]
    linarith
  have hb_pos : 0 < b := by
    by_contra hb_le; push Not at hb_le
    have : AS ≤ 0 := by rw [hAS_eq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hb_le
    linarith
  -- Upper bound b ≤ 4 * τ
  have hb_le : b ≤ 4 * τ := by
    have hAS_le : AS ≤ τ * ℓ := by
      have hsub1 : S \ K ⊆ {x ∈ cube (m + 1) | x i ∈ J} \ K := fun x hx => ⟨⟨hSsub hx.1, hx.1.1⟩, hx.2⟩
      have := cubeProb_isProbabilityMeasure (m + 1)
      calc AS = (cubeProb (m + 1)).real (S \ K) := rfl
        _ ≤ (cubeProb (m + 1)).real ({x ∈ cube (m + 1) | x i ∈ J} \ K) :=
            measureReal_mono hsub1 (measure_ne_top _ _)
        _ = (1 / 2 : ℝ) * ∫ t in J, condMissingProb K i t :=
            integral_condMissingProb_on hKcl.measurableSet hKsub i hJm hJsub
        _ ≤ (1 / 2 : ℝ) * (2 * τ * ℓ) := by linarith [hJmiss]
        _ = τ * ℓ := by ring
    have hwℓ : 0 < w * ℓ := mul_pos hw_pos hℓ_pos
    have : w * ℓ * b ≤ 2 * τ * ℓ := by linarith [hAS_eq, hAS_le]
    have : w * b ≤ 2 * τ := le_of_mul_le_mul_right (by linarith) hℓ_pos
    nlinarith [hw_ge, hb_pos]
  -- Log-concavity of f on cube m via 1D Brunn-Minkowski (volume_real_convex_1d)
  have hf_lc : ∀ y ∈ cube m, ∀ z ∈ cube m, ∀ θ : ℝ, 0 < θ → θ < 1 →
      f y ^ (1 - θ) * f z ^ θ ≤ f ((1 - θ) • y + θ • z) := by
    intro y _hy z _hz θ hθ0 hθ1
    have h1θ : 0 < 1 - θ := by linarith
    by_cases hfy0 : f y = 0
    · rw [hfy0, Real.zero_rpow h1θ.ne', zero_mul]; exact (hf_bd _).1
    by_cases hfz0 : f z = 0
    · rw [hfz0, Real.zero_rpow hθ0.ne', mul_zero]; exact (hf_bd _).1
    have hfy_pos : 0 < f y := lt_of_le_of_ne (hf_bd y).1 (Ne.symm hfy0)
    have hfz_pos : 0 < f z := lt_of_le_of_ne (hf_bd z).1 (Ne.symm hfz0)
    let F : Space m → Set ℝ := fun u => {t ∈ J | e.symm (t, φ u) ∈ K}
    have hF_vol : ∀ u : Space m, f u = volume.real (F u) / ℓ := by
      intro u; rw [hf_eq u]; congr 1
      have hFm : MeasurableSet (F u) :=
        hJm.inter ((e.symm.measurable.comp (measurable_id.prodMk measurable_const)) hKcl.measurableSet)
      have hfun : (fun t : ℝ => K.indicator (fun _ => (1 : ℝ)) (e.symm (t, φ u))) =
          {t : ℝ | e.symm (t, φ u) ∈ K}.indicator (fun _ => (1 : ℝ)) := by
        ext t; by_cases h : e.symm (t, φ u) ∈ K <;> simp [h]
      have hKm_slice : MeasurableSet {t : ℝ | e.symm (t, φ u) ∈ K} :=
        (e.symm.measurable.comp (measurable_id.prodMk measurable_const)) hKcl.measurableSet
      rw [hfun, integral_indicator hKm_slice, Measure.restrict_restrict hKm_slice, setIntegral_const,
        smul_eq_mul, mul_one]
      congr 1; ext t; simp [F, and_comm]
    have hF_conv : ∀ u : Space m, Convex ℝ (F u) := by
      intro u t₁ ht₁ t₂ ht₂ r s hr hs hrs
      refine ⟨hJc ht₁.1 ht₂.1 hr hs hrs, ?_⟩
      have hlin : e.symm (r • t₁ + s • t₂, φ u) = r • e.symm (t₁, φ u) + s • e.symm (t₂, φ u) := by
        ext k; by_cases hki : k = i
        · subst hki; simp [e]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          change (Fin.insertNth (α := fun _ => ℝ) i (r * t₁ + s * t₂) (φ u)) (i.succAbove j) =
            r * (Fin.insertNth (α := fun _ => ℝ) i t₁ (φ u)) (i.succAbove j) +
            s * (Fin.insertNth (α := fun _ => ℝ) i t₂ (φ u)) (i.succAbove j)
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          linear_combination (φ u j) * hrs.symm
      rw [hlin]; exact hKc ht₁.2 ht₂.2 hr hs hrs
    have hF_ba : ∀ u, BddAbove (F u) := fun u => ⟨1, fun _ ht => (hJsub ht.1).2⟩
    have hF_bb : ∀ u, BddBelow (F u) := fun u => ⟨-1, fun _ ht => (hJsub ht.1).1⟩
    have hFy_ne : (F y).Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      have : f y = 0 := by rw [hF_vol y, h]; simp
      linarith
    have hFz_ne : (F z).Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      have : f z = 0 := by rw [hF_vol z, h]; simp
      linarith
    set yz := (1 - θ) • y + θ • z
    have hcomb : ∀ t₁ ∈ F y, ∀ t₂ ∈ F z, (1 - θ) * t₁ + θ * t₂ ∈ F yz := by
      intro t₁ ht₁ t₂ ht₂
      refine ⟨hJc ht₁.1 ht₂.1 h1θ.le hθ0.le (by ring), ?_⟩
      have hlin : e.symm ((1 - θ) * t₁ + θ * t₂, φ yz) =
          (1 - θ) • e.symm (t₁, φ y) + θ • e.symm (t₂, φ z) := by
        ext k; by_cases hki : k = i
        · subst hki; simp [e]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          change (Fin.insertNth (α := fun _ => ℝ) i ((1 - θ) * t₁ + θ * t₂) (φ yz)) (i.succAbove j) =
            (1 - θ) * (Fin.insertNth (α := fun _ => ℝ) i t₁ (φ y)) (i.succAbove j) +
            θ * (Fin.insertNth (α := fun _ => ℝ) i t₂ (φ z)) (i.succAbove j)
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          simp only [φ, diagAffineEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, yz,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      rw [hlin]; exact hKc ht₁.2 ht₂.2 h1θ.le hθ0.le (by ring)
    have hFyz_ne : (F yz).Nonempty := by
      obtain ⟨t₁, ht₁⟩ := hFy_ne; obtain ⟨t₂, ht₂⟩ := hFz_ne
      exact ⟨(1 - θ) * t₁ + θ * t₂, hcomb t₁ ht₁ t₂ ht₂⟩
    have hinf_le : sInf (F yz) ≤ (1 - θ) * sInf (F y) + θ * sInf (F z) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt hFy_ne (by linarith : sInf (F y) < sInf (F y) + ε)
      obtain ⟨t₂, ht₂, ht₂_lt⟩ := exists_lt_of_csInf_lt hFz_ne (by linarith : sInf (F z) < sInf (F z) + ε)
      have hm := csInf_le (hF_bb yz) (hcomb t₁ ht₁ t₂ ht₂)
      nlinarith
    have hsup_ge : (1 - θ) * sSup (F y) + θ * sSup (F z) ≤ sSup (F yz) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨t₁, ht₁, ht₁_gt⟩ := exists_lt_of_lt_csSup hFy_ne (by linarith : sSup (F y) - ε < sSup (F y))
      obtain ⟨t₂, ht₂, ht₂_gt⟩ := exists_lt_of_lt_csSup hFz_ne (by linarith : sSup (F z) - ε < sSup (F z))
      have hm := le_csSup (hF_ba yz) (hcomb t₁ ht₁ t₂ ht₂)
      nlinarith
    have hvol_conc : (1 - θ) * f y + θ * f z ≤ f yz := by
      rw [hF_vol y, hF_vol z, hF_vol yz,
        volume_real_convex_1d (hF_conv y) hFy_ne (hF_ba y) (hF_bb y),
        volume_real_convex_1d (hF_conv z) hFz_ne (hF_ba z) (hF_bb z),
        volume_real_convex_1d (hF_conv yz) hFyz_ne (hF_ba yz) (hF_bb yz)]
      rw [show (1 - θ) * ((sSup (F y) - sInf (F y)) / ℓ) + θ * ((sSup (F z) - sInf (F z)) / ℓ) =
        ((1 - θ) * (sSup (F y) - sInf (F y)) + θ * (sSup (F z) - sInf (F z))) / ℓ by ring]
      exact div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
    calc f y ^ (1 - θ) * f z ^ θ
        ≤ (1 - θ) * f y + θ * f z :=
          Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le (hf_bd y).1 (hf_bd z).1 (by ring)
      _ ≤ f yz := hvol_conc
  -- Apply hLC to f and hBM to g on cube m
  have := cubeProb_isProbabilityMeasure m
  have hint_g : Integrable g (cubeProb m) :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd y).1]; exact (hg_bd y).2)
  have hint_f : Integrable f (cubeProb m) := (integrable_const 1).sub hint_g
  have hf_mass : (∫ y, f y ∂(cubeProb m)) = 1 - b := by
    dsimp only [f]; rw [integral_sub (integrable_const 1) hint_g, integral_const]; simp [hb_def]
  have hf_mass_ge : (1 / 2 : ℝ) ≤ ∫ y, f y ∂(cubeProb m) := by linarith [hf_mass, hb_le, hτ_small]
  have hLC_app := hLC f (fun y _ => (hf_bd y).1) hfm hf_lc hint_f (by linarith)
  have hBM_app := hBM g hgm (fun y _ => hg_bd y) hb_pos
  -- Relate ∫ totalScore * g = -(∫ totalScore * f) and ∫ y k * f = -(∫ y k * g)
  have htot_fg : (∫ y, totalScore y * g y ∂(cubeProb m)) = -(∫ y, totalScore y * f y ∂(cubeProb m)) := by
    have htc : Continuous (totalScore (n := m)) := by unfold totalScore coordScore; fun_prop
    have hint_t : Integrable (totalScore (n := m)) (cubeProb m) := by
      unfold cubeProb
      exact (htc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody m).compact).smul_measure (by simp)
    have hint_tg : Integrable (fun y => totalScore y * g y) (cubeProb m) := by
      refine Integrable.mono' hint_t.abs (htc.aestronglyMeasurable.mul hgm.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd y).1]
      nlinarith [abs_nonneg (totalScore y), (hg_bd y).2]
    have hfun : (fun y : Space m => totalScore y * f y) = fun y => totalScore y - totalScore y * g y := by
      ext y; dsimp only [f]; ring
    rw [hfun, integral_sub hint_t hint_tg, integral_totalScore_cubeProb m]; ring
  have hxi_fg : ∀ k : Fin m, (∫ y, y k * f y ∂(cubeProb m)) ^ 2 = (∫ y, y k * g y ∂(cubeProb m)) ^ 2 := by
    intro k
    have hint_k : Integrable (fun y : Space m => y k) (cubeProb m) := by
      unfold cubeProb
      exact ((continuous_apply k).continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody m).compact).smul_measure (by simp)
    have hint_kg : Integrable (fun y : Space m => y k * g y) (cubeProb m) := by
      refine Integrable.mono' hint_k.abs ((continuous_apply k).aestronglyMeasurable.mul hgm.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd y).1]
      nlinarith [abs_nonneg (y k), (hg_bd y).2]
    have hfun : (fun y : Space m => y k * f y) = fun y => y k - y k * g y := by
      ext y; dsimp only [f]; ring
    rw [hfun, integral_sub hint_k hint_kg, integral_coord_cubeProb m k]; ring
  have htr_g_lower : -8 * C₁ * C₂ ^ 2 * b * τ * Real.log (Real.exp 1 / τ) ≤
      ∫ y, totalScore y * g y ∂(cubeProb m) := by
    rw [htot_fg]
    simp_rw [hxi_fg] at hLC_app
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / b) := by
      rw [Real.log_div (Real.exp_pos 1).ne' hb_pos.ne', Real.log_exp]
      linarith [Real.log_nonpos hb_pos.le (by linarith : b ≤ 1)]
    have hBM_sq : ∑ k : Fin m, (∫ y, y k * g y ∂(cubeProb m)) ^ 2 ≤
        C₂ ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b) := by
      calc ∑ k : Fin m, (∫ y, y k * g y ∂(cubeProb m)) ^ 2
          ≤ (C₂ * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 := hBM_app
        _ = C₂ ^ 2 * b ^ 2 * (Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2 := by ring
        _ = C₂ ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b) := by rw [Real.sq_sqrt hlog_nn]
    have hblog : b * Real.log (Real.exp 1 / b) ≤ 4 * τ * Real.log (Real.exp 1 / τ) := by
      calc b * Real.log (Real.exp 1 / b)
          ≤ (4 * τ) * Real.log (Real.exp 1 / (4 * τ)) :=
            mul_log_div_mono hb_pos hb_le (by linarith)
        _ ≤ (4 * τ) * Real.log (Real.exp 1 / τ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact Real.log_le_log (div_pos (Real.exp_pos 1) (by linarith))
              (div_le_div_of_nonneg_left (Real.exp_pos 1).le hτ0 (by linarith))
    have hnum_le : C₁ * (∑ k : Fin m, (∫ y, y k * g y ∂(cubeProb m)) ^ 2) ≤
        4 * C₁ * C₂ ^ 2 * b * τ * Real.log (Real.exp 1 / τ) := by
      have h1 : C₁ * (∑ k : Fin m, (∫ y, y k * g y ∂(cubeProb m)) ^ 2) ≤
          C₁ * (C₂ ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b)) :=
        mul_le_mul_of_nonneg_left hBM_sq hC₁.le
      have h2 : C₁ * (C₂ ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b)) =
          C₁ * C₂ ^ 2 * b * (b * Real.log (Real.exp 1 / b)) := by ring
      have h3 : C₁ * C₂ ^ 2 * b * (b * Real.log (Real.exp 1 / b)) ≤
          C₁ * C₂ ^ 2 * b * (4 * τ * Real.log (Real.exp 1 / τ)) :=
        mul_le_mul_of_nonneg_left hblog (by positivity)
      linarith
    have hdiv_le : C₁ * (∑ k : Fin m, (∫ y, y k * g y ∂(cubeProb m)) ^ 2) / (∫ y, f y ∂(cubeProb m)) ≤
        8 * C₁ * C₂ ^ 2 * b * τ * Real.log (Real.exp 1 / τ) := by
      rw [div_le_iff₀ (by linarith : 0 < ∫ y, f y ∂(cubeProb m))]
      have hsum_nn : 0 ≤ C₁ * (∑ k : Fin m, (∫ y, y k * g y ∂(cubeProb m)) ^ 2) :=
        mul_nonneg hC₁.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hlogτ : 0 ≤ Real.log (Real.exp 1 / τ) := by
        rw [Real.log_div (Real.exp_pos 1).ne' hτ0.ne', Real.log_exp]
        linarith [Real.log_nonpos hτ0.le (by linarith : τ ≤ 1)]
      have hrhs_nn : 0 ≤ 4 * C₁ * C₂ ^ 2 * b * τ * Real.log (Real.exp 1 / τ) := by positivity
      nlinarith
    have hneg_eq : -C₁ * (∑ k : Fin m, (∫ y, y k * g y ∂(cubeProb m)) ^ 2) / (∫ y, f y ∂(cubeProb m)) =
        -(C₁ * (∑ k : Fin m, (∫ y, y k * g y ∂(cubeProb m)) ^ 2) / (∫ y, f y ∂(cubeProb m))) := by ring
    linarith
  -- Compare totalScore (φ y) * g y with totalScore y * g y
  have hterm2 : (-12 * L - 8 * C₁ * C₂ ^ 2 * τ * Real.log (Real.exp 1 / τ)) * AS ≤
      ∫ x in S, Kᶜ.indicator (fun x => totalScore (e x).2) x ∂(cubeProb (m + 1)) := by
    have htot_cont : Continuous (totalScore (n := m)) := by unfold totalScore coordScore; fun_prop
    rw [hFub_strip totalScore htot_cont]
    have hpt : ∀ y ∈ cube m, (totalScore y - 12 * L) * g y ≤ totalScore (φ y) * g y := by
      intro y hy
      have hd := totalScore_diagAffine_diff c' lam' hlam' hy
      have hd1 : totalScore y - 12 * L ≤ totalScore (φ y) := by
        have := (abs_le.mp hd).1; linarith [hLsum]
      exact mul_le_mul_of_nonneg_right hd1 (hg_bd y).1
    have hint_t : Integrable (totalScore (n := m)) (cubeProb m) := by
      unfold cubeProb
      exact (htot_cont.continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody m).compact).smul_measure (by simp)
    have hint_tg : Integrable (fun y => totalScore y * g y) (cubeProb m) := by
      refine Integrable.mono' hint_t.abs (htot_cont.aestronglyMeasurable.mul hgm.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd y).1]
      nlinarith [abs_nonneg (totalScore y), (hg_bd y).2]
    have hint_tφg : Integrable (fun y => totalScore (φ y) * g y) (cubeProb m) := by
      have hcφ : Continuous (fun y : Space m => totalScore (φ y)) := by
        have hcontφ : Continuous φ := by
          change Continuous (fun (y : Space m) (j : Fin m) => c' j + lam' j * y j); fun_prop
        exact htot_cont.comp hcontφ
      have hiφ : Integrable (fun y : Space m => totalScore (φ y)) (cubeProb m) := by
        unfold cubeProb
        exact (hcφ.continuousOn.integrableOn_compact
          (Witnesses.cube_symmBody m).compact).smul_measure (by simp)
      refine Integrable.mono' hiφ.abs (hcφ.aestronglyMeasurable.mul hgm.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd y).1]
      nlinarith [abs_nonneg (totalScore (φ y)), (hg_bd y).2]
    have hint_lhs : Integrable (fun y => (totalScore y - 12 * L) * g y) (cubeProb m) := by
      have hrew : (fun y => (totalScore y - 12 * L) * g y) = fun y => totalScore y * g y - 12 * L * g y := by
        ext y; ring
      rw [hrew]; exact hint_tg.sub (hint_g.const_mul _)
    have hineq := integral_mono_ae hint_lhs hint_tφg ((ae_cubeProb_mem m).mono hpt)
    have hval_lhs : (∫ y, (totalScore y - 12 * L) * g y ∂(cubeProb m)) =
        (∫ y, totalScore y * g y ∂(cubeProb m)) - 12 * L * b := by
      have hrew : (fun y => (totalScore y - 12 * L) * g y) = fun y => totalScore y * g y - 12 * L * g y := by
        ext y; ring
      rw [hrew, integral_sub hint_tg (hint_g.const_mul _), integral_const_mul, hb_def]
    rw [hval_lhs] at hineq
    have hineq2 : -8 * C₁ * C₂ ^ 2 * b * τ * Real.log (Real.exp 1 / τ) - 12 * L * b ≤
        ∫ y, totalScore (φ y) * g y ∂(cubeProb m) := by linarith [htr_g_lower, hineq]
    have hmul := mul_le_mul_of_nonneg_left hineq2 (by positivity : 0 ≤ w * ℓ / 2)
    calc (-12 * L - 8 * C₁ * C₂ ^ 2 * τ * Real.log (Real.exp 1 / τ)) * AS
        = (w * ℓ / 2) * (-8 * C₁ * C₂ ^ 2 * b * τ * Real.log (Real.exp 1 / τ) - 12 * L * b) := by
          rw [hAS_eq]; ring
      _ ≤ (w * ℓ / 2) * ∫ y, totalScore (φ y) * g y ∂(cubeProb m) := hmul
  linarith [hsplit_int, hterm1, hterm2]

/-! ### Module 7: Centroid difference bound -/

private lemma sqrt_sqNorm_add_le {n : ℕ} (a b : Space n) :
    Real.sqrt (sqNorm (fun j => a j + b j)) ≤ Real.sqrt (sqNorm a) + Real.sqrt (sqNorm b) := by
  have ha : 0 ≤ sqNorm a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ sqNorm b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs : (∑ j : Fin n, a j * b j) ^ 2 ≤ sqNorm a * sqNorm b :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hab_le : ∑ j : Fin n, a j * b j ≤ Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b) := by
    rw [← Real.sqrt_mul ha]
    calc ∑ j : Fin n, a j * b j ≤ |∑ j : Fin n, a j * b j| := le_abs_self _
      _ ≤ Real.sqrt (sqNorm a * sqNorm b) := by
          rw [Real.le_sqrt (abs_nonneg _) (mul_nonneg ha hb), sq_abs]; exact hcs
  have hexp : sqNorm (fun j => a j + b j) = sqNorm a + 2 * (∑ j : Fin n, a j * b j) + sqNorm b := by
    unfold sqNorm
    have h1 : (∑ j : Fin n, (a j + b j) ^ 2) =
        ∑ j : Fin n, ((a j) ^ 2 + 2 * (a j * b j) + (b j) ^ 2) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have hsq : (Real.sqrt (sqNorm a) + Real.sqrt (sqNorm b)) ^ 2 =
      sqNorm a + 2 * (Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b)) + sqNorm b := by
    have : (Real.sqrt (sqNorm a) + Real.sqrt (sqNorm b)) ^ 2 =
        Real.sqrt (sqNorm a) ^ 2 + 2 * (Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b)) +
          Real.sqrt (sqNorm b) ^ 2 := by ring
    rw [this, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

set_option maxHeartbeats 800000 in
private lemma centroid_diff_bound {n : ℕ}
    {K : Set (Space n)} (hKcl : IsClosed K) (_hKsub : K ⊆ cube n)
    (c lam : Fin n → ℝ)
    (hlam : ∀ j, 0 < lam j ∧ lam j ≤ 1 ∧ |c j| ≤ 1 - lam j) :
    let Tinv := diagAffineEquiv c lam (fun j => (hlam j).1)
    let K' : Set (Space n) := {y ∈ cube n | Tinv y ∈ K}
    let v : ℝ := ∏ j : Fin n, lam j
    let L : ℝ := ∑ j : Fin n, (1 - lam j)
    let u : Space n := fun j => ∫ x, K.indicator (fun z => z j) x ∂(cubeProb n)
    let u' : Space n := fun j => ∫ y, K'.indicator (fun z => z j) y ∂(cubeProb n)
    Real.sqrt (sqNorm (fun j => u j - v * u' j)) ≤ 4 * L := by
  intro Tinv K' v L u u'
  let B : Set (Space n) := Set.univ.pi (fun j => Icc (c j - lam j) (c j + lam j))
  have := cubeProb_isProbabilityMeasure n
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBsub : B ⊆ cube n := by
    intro x hx; rw [Witnesses.cube_eq_pi]; intro j _
    have hj := hx j (mem_univ j)
    have hcj := abs_le.mp (hlam j).2.2
    exact ⟨by linarith [hj.1, hcj.1], by linarith [hj.2, hcj.2]⟩
  have hK'm : MeasurableSet K' :=
    (Witnesses.cube_symmBody n).compact.isClosed.measurableSet.inter (Tinv.measurable hKcl.measurableSet)
  have hK'sub : K' ⊆ cube n := fun _ hy => hy.1
  have hv0 : 0 < v := Finset.prod_pos fun j _ => (hlam j).1
  have hv1 : v ≤ 1 :=
    prod_le_one_of_nonneg Finset.univ lam (fun j _ => (hlam j).1.le) (fun j _ => (hlam j).2.1)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => by linarith [(hlam j).2.1]
  let d1 : Space n := fun j => v * (c j * volFrac K' - (1 - lam j) * u' j)
  let d2 : Space n := fun j => ∫ x in Bᶜ, K.indicator (fun z => z j) x ∂(cubeProb n)
  have hsplit_u : ∀ j : Fin n, u j - v * u' j = d1 j + d2 j := by
    intro j
    have hint_j : Integrable (fun x : Space n => x j) (cubeProb n) := by
      unfold cubeProb
      exact ((continuous_apply j).continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
    have hadd : u j = (∫ x in B, K.indicator (fun z => z j) x ∂(cubeProb n)) + d2 j :=
      (integral_add_compl hBm (hint_j.indicator hKcl.measurableSet)).symm
    have hB_val : (∫ x in B, K.indicator (fun z => z j) x ∂(cubeProb n)) =
        v * (c j * volFrac K' + lam j * u' j) := by
      rw [integral_box_diagAffine_cubeProb c lam (fun j => (hlam j).1) hBsub]
      congr 1
      have hae : (fun y => K.indicator (fun z => z j) (Tinv y)) =ᵐ[cubeProb n]
          fun y => K'.indicator (fun z => c j + lam j * z j) y := by
        filter_upwards [ae_cubeProb_mem n] with y hy
        by_cases hTy : Tinv y ∈ K
        · have hyK' : y ∈ K' := ⟨hy, hTy⟩
          rw [indicator_of_mem hTy, indicator_of_mem hyK']; rfl
        · have hyK' : y ∉ K' := fun h => hTy h.2
          rw [indicator_of_notMem hTy, indicator_of_notMem hyK']
      rw [integral_congr_ae hae]
      have hfun : K'.indicator (fun z : Space n => c j + lam j * z j) =
          fun y => c j * K'.indicator (fun _ => (1 : ℝ)) y + lam j * K'.indicator (fun z => z j) y := by
        ext y; by_cases hy : y ∈ K' <;> simp [hy]
      rw [hfun, integral_add (((integrable_const 1).indicator hK'm).const_mul (c j))
          ((hint_j.indicator hK'm).const_mul (lam j)),
        integral_const_mul, integral_const_mul, integral_indicator hK'm, setIntegral_const,
        smul_eq_mul, mul_one, ← volFrac_eq_cubeProb hK'sub]
    dsimp only [d1]; linarith
  -- Bound √(sqNorm d1) ≤ 2 * L
  have hd1_le : Real.sqrt (sqNorm d1) ≤ 2 * L := by
    have hcomp : ∀ j : Fin n, |d1 j| ≤ 2 * (1 - lam j) := by
      intro j; dsimp only [d1]
      have hp'1 : |volFrac K'| ≤ 1 := by
        rw [volFrac_eq_cubeProb hK'sub, abs_of_nonneg measureReal_nonneg]
        unfold Measure.real
        calc ((cubeProb n) K').toReal ≤ (1 : ℝ≥0∞).toReal :=
              ENNReal.toReal_mono (by simp) prob_le_one
          _ = 1 := ENNReal.toReal_one
      have hu'1 : |u' j| ≤ 1 := by
        calc |u' j| ≤ ∫ y, |K'.indicator (fun z => z j) y| ∂(cubeProb n) := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun y : Space n => K'.indicator (fun z => z j) y)
          _ ≤ ∫ _y, (1 : ℝ) ∂(cubeProb n) := by
              have hint_j : Integrable (fun x : Space n => x j) (cubeProb n) := by
                unfold cubeProb
                exact ((continuous_apply j).continuousOn.integrableOn_compact
                  (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
              refine integral_mono_ae (hint_j.indicator hK'm).abs (integrable_const 1)
                ((ae_cubeProb_mem n).mono fun y hy => ?_)
              dsimp only
              by_cases hyK' : y ∈ K'
              · rw [indicator_of_mem hyK']; exact abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hy) j (mem_univ j))
              · simp [hyK']
          _ = 1 := by simp
      have h1m : |1 - lam j| = 1 - lam j := abs_of_nonneg (by linarith [(hlam j).2.1])
      calc |v * (c j * volFrac K' - (1 - lam j) * u' j)|
          = v * |c j * volFrac K' - (1 - lam j) * u' j| := by rw [abs_mul, abs_of_pos hv0]
        _ ≤ 1 * (|c j * volFrac K'| + |(1 - lam j) * u' j|) := by
            have htri := abs_sub (c j * volFrac K') ((1 - lam j) * u' j)
            nlinarith [abs_nonneg (c j * volFrac K' - (1 - lam j) * u' j)]
        _ = |c j| * |volFrac K'| + (1 - lam j) * |u' j| := by
            rw [one_mul, abs_mul, abs_mul, h1m]
        _ ≤ (1 - lam j) * 1 + (1 - lam j) * 1 := by
            nlinarith [(hlam j).2.2, abs_nonneg (c j), abs_nonneg (volFrac K'), abs_nonneg (u' j)]
        _ = 2 * (1 - lam j) := by ring
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    calc sqNorm d1 = ∑ j : Fin n, |d1 j| ^ 2 := by
          unfold sqNorm; refine Finset.sum_congr rfl fun j _ => (sq_abs _).symm
      _ ≤ (∑ j : Fin n, |d1 j|) ^ 2 := sum_sq_le_sq_sum Finset.univ (fun j => |d1 j|) fun _ _ => abs_nonneg _
      _ ≤ (∑ j : Fin n, 2 * (1 - lam j)) ^ 2 := by
          have h1 : ∑ j : Fin n, |d1 j| ≤ ∑ j : Fin n, 2 * (1 - lam j) :=
            Finset.sum_le_sum fun j _ => hcomp j
          have h0 : 0 ≤ ∑ j : Fin n, |d1 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
      _ = (2 * L) ^ 2 := by rw [← Finset.mul_sum]
  -- Bound √(sqNorm d2) ≤ 2 * L via duality + union bound + integral_fintype_prod_cubeProb
  have hd2_le : Real.sqrt (sqNorm d2) ≤ 2 * L := by
    set r := Real.sqrt (sqNorm d2) with hr_def
    have hsq2_nn : 0 ≤ sqNorm d2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr_sq : r ^ 2 = sqNorm d2 := Real.sq_sqrt hsq2_nn
    by_cases hr0 : r = 0
    · rw [hr0]; linarith
    have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let ξ : Fin n → ℝ := fun j => d2 j / r
    have hξ_norm : ∑ j : Fin n, (ξ j) ^ 2 = 1 := by
      simp only [ξ, div_pow, ← Finset.sum_div]
      change sqNorm d2 / r ^ 2 = 1
      rw [← hr_sq]; exact div_self (pow_ne_zero 2 hr_pos.ne')
    have hξ_bd : ∀ j : Fin n, |ξ j| ≤ 1 := by
      intro j
      have h1 : (ξ j) ^ 2 ≤ ∑ k : Fin n, (ξ k) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (ξ k)) (Finset.mem_univ j)
      rw [hξ_norm] at h1
      have : |ξ j| ^ 2 ≤ 1 := by rwa [sq_abs]
      nlinarith [abs_nonneg (ξ j)]
    have hr_eq : r = ∫ x in Bᶜ, K.indicator (fun z => ∑ j : Fin n, ξ j * z j) x ∂(cubeProb n) := by
      have h1 : (∫ x in Bᶜ, K.indicator (fun z => ∑ j : Fin n, ξ j * z j) x ∂(cubeProb n)) =
          ∑ j : Fin n, ξ j * d2 j := by
        have hfun : K.indicator (fun z : Space n => ∑ j : Fin n, ξ j * z j) =
            fun x => ∑ j : Fin n, ξ j * K.indicator (fun z => z j) x := by
          ext x; by_cases hx : x ∈ K <;> simp [hx]
        rw [hfun, integral_finset_sum_local Finset.univ (fun j x => ξ j * K.indicator (fun z => z j) x)]
        · refine Finset.sum_congr rfl fun j _ => integral_const_mul (ξ j) _
        · intro j _
          have hint_j : Integrable (fun x : Space n => x j) (cubeProb n) := by
            unfold cubeProb
            exact ((continuous_apply j).continuousOn.integrableOn_compact
              (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
          exact ((hint_j.indicator hKcl.measurableSet).const_mul (ξ j)).integrableOn
      rw [h1]
      simp only [ξ, div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
      change r = sqNorm d2 / r
      rw [← hr_sq]; field_simp [hr_pos.ne']
    let Fi : Fin n → Set (Space n) := fun i => {x : Space n | x i ∉ Icc (c i - lam i) (c i + lam i)}
    have hFim : ∀ i : Fin n, MeasurableSet (Fi i) := fun i =>
      (measurable_pi_apply i) measurableSet_Icc.compl
    have hint_lin : Integrable (fun x : Space n => |∑ j : Fin n, ξ j * x j|) (cubeProb n) := by
      have hc : Continuous (fun x : Space n => |∑ j : Fin n, ξ j * x j|) := by fun_prop
      unfold cubeProb
      exact (hc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
    have hr_union : r ≤ ∑ i : Fin n, ∫ x in Fi i, |∑ j : Fin n, ξ j * x j| ∂(cubeProb n) := by
      rw [hr_eq, ← integral_indicator hBm.compl]
      have h1 : (∫ x, Bᶜ.indicator (K.indicator (fun z => ∑ j : Fin n, ξ j * z j)) x ∂(cubeProb n)) ≤
          ∫ x, ∑ i : Fin n, (Fi i).indicator (fun z => |∑ j : Fin n, ξ j * z j|) x ∂(cubeProb n) := by
        have hintL : Integrable (Bᶜ.indicator (K.indicator (fun z : Space n => ∑ j : Fin n, ξ j * z j)))
            (cubeProb n) := by
          have hc : Continuous (fun z : Space n => ∑ j : Fin n, ξ j * z j) := by fun_prop
          have hi : Integrable (fun z : Space n => ∑ j : Fin n, ξ j * z j) (cubeProb n) := by
            unfold cubeProb
            exact (hc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
          exact (hi.indicator hKcl.measurableSet).indicator hBm.compl
        have hintR : Integrable (fun x => ∑ i : Fin n, (Fi i).indicator (fun z => |∑ j : Fin n, ξ j * z j|) x)
            (cubeProb n) :=
          integrable_finset_sum_local Finset.univ _ fun i _ => hint_lin.indicator (hFim i)
        refine integral_mono_ae hintL hintR (Eventually.of_forall fun x => ?_)
        by_cases hxB : x ∈ B
        · rw [indicator_of_notMem (not_not.mpr hxB)]
          exact Finset.sum_nonneg fun i _ => by
            by_cases hxi : x ∈ Fi i <;> simp [hxi, abs_nonneg]
        · rw [indicator_of_mem hxB]
          have hex : ∃ i : Fin n, x ∈ Fi i := by
            by_contra hall; push Not at hall
            exact hxB fun i _ => by by_contra hni; exact hall i hni
          obtain ⟨i0, hi0⟩ := hex
          have hle1 : K.indicator (fun z => ∑ j : Fin n, ξ j * z j) x ≤ |∑ j : Fin n, ξ j * x j| := by
            by_cases hxK : x ∈ K
            · rw [indicator_of_mem hxK]; exact le_abs_self _
            · rw [indicator_of_notMem hxK]; exact abs_nonneg _
          have hle2 : |∑ j : Fin n, ξ j * x j| =
              (Fi i0).indicator (fun z => |∑ j : Fin n, ξ j * z j|) x :=
            (indicator_of_mem hi0 (fun z => |∑ j : Fin n, ξ j * z j|)).symm
          have hle3 : (Fi i0).indicator (fun z => |∑ j : Fin n, ξ j * z j|) x ≤
              ∑ i : Fin n, (Fi i).indicator (fun z => |∑ j : Fin n, ξ j * z j|) x :=
            Finset.single_le_sum
              (f := fun i : Fin n => (Fi i).indicator (fun z => |∑ j : Fin n, ξ j * z j|) x)
              (fun i _ => by
                by_cases hxi : x ∈ Fi i
                · rw [indicator_of_mem hxi]; exact abs_nonneg _
                · rw [indicator_of_notMem hxi])
              (Finset.mem_univ i0)
          linarith
      calc (∫ x, Bᶜ.indicator (K.indicator (fun z => ∑ j : Fin n, ξ j * z j)) x ∂(cubeProb n))
          ≤ ∫ x, ∑ i : Fin n, (Fi i).indicator (fun z => |∑ j : Fin n, ξ j * z j|) x ∂(cubeProb n) := h1
        _ = ∑ i : Fin n, ∫ x, (Fi i).indicator (fun z => |∑ j : Fin n, ξ j * z j|) x ∂(cubeProb n) :=
            integral_finset_sum_local Finset.univ _ fun i _ => hint_lin.indicator (hFim i)
        _ = ∑ i : Fin n, ∫ x in Fi i, |∑ j : Fin n, ξ j * x j| ∂(cubeProb n) :=
            Finset.sum_congr rfl fun i _ => integral_indicator (hFim i)
    -- Bound each term ∫ x in Fi i, |∑ j, ξ j * x j| ≤ 2 * (1 - lam i)
    have hterm_Fi : ∀ i : Fin n,
        (∫ x in Fi i, |∑ j : Fin n, ξ j * x j| ∂(cubeProb n)) ≤ 2 * (1 - lam i) := by
      intro i
      let Jci : Set ℝ := (Icc (c i - lam i) (c i + lam i))ᶜ
      have hIsub : Icc (c i - lam i) (c i + lam i) ⊆ Icc (-1 : ℝ) 1 := fun t ht => by
        have hci := abs_le.mp (hlam i).2.2
        exact ⟨by linarith [ht.1, hci.1], by linarith [ht.2, hci.2]⟩
      have hJci_int : (∫ t in Icc (-1 : ℝ) 1, Jci.indicator (fun _ => (1 : ℝ)) t) = 2 * (1 - lam i) := by
        have h1 : (∫ t in Icc (-1 : ℝ) 1, (Icc (c i - lam i) (c i + lam i)).indicator (fun _ => (1 : ℝ)) t) +
            (∫ t in Icc (-1 : ℝ) 1, Jci.indicator (fun _ => (1 : ℝ)) t) = 2 := by
          have hfinI : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
            ⟨by simp⟩
          rw [← integral_add ((integrable_const 1).indicator measurableSet_Icc)
            ((integrable_const 1).indicator measurableSet_Icc.compl)]
          have hfun : (fun t : ℝ => (Icc (c i - lam i) (c i + lam i)).indicator (fun _ => (1 : ℝ)) t +
              Jci.indicator (fun _ => (1 : ℝ)) t) = fun _ => 1 := by
            ext t; by_cases ht : t ∈ Icc (c i - lam i) (c i + lam i) <;> simp [Jci, ht]
          rw [hfun, integral_Icc_one]
        have h2 : (∫ t in Icc (-1 : ℝ) 1, (Icc (c i - lam i) (c i + lam i)).indicator (fun _ => (1 : ℝ)) t) =
            2 * lam i := by
          rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
            inter_eq_left.mpr hIsub, setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Icc_of_le (by linarith [(hlam i).1])]
          ring
        linarith
      have hFi_one : (∫ x, (Fi i).indicator (fun _ => (1 : ℝ)) x ∂(cubeProb n)) = 1 - lam i := by
        have hfun : (Fi i).indicator (fun _ => (1 : ℝ)) =
            fun x => ∏ k : Fin n, (if k = i then Jci.indicator (fun _ => (1 : ℝ)) (x k) else 1) := by
          ext x
          rw [Finset.prod_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          by_cases hx : x i ∈ Icc (c i - lam i) (c i + lam i)
          · have h1 : x ∉ Fi i := fun h => h hx
            have h2 : x i ∉ Jci := fun h => h hx
            rw [indicator_of_notMem h1, indicator_of_notMem h2]
          · have h1 : x ∈ Fi i := hx
            have h2 : x i ∈ Jci := hx
            rw [indicator_of_mem h1, indicator_of_mem h2]
        rw [hfun, integral_fintype_prod_cubeProb n
          (fun k t => if k = i then Jci.indicator (fun _ => (1 : ℝ)) t else 1)]
        have hterm : ∀ k : Fin n, (∫ t in Icc (-1 : ℝ) 1,
            if k = i then Jci.indicator (fun _ => (1 : ℝ)) t else 1) / 2 =
            if k = i then 1 - lam i else 1 := by
          intro k; by_cases hk : k = i
          · simp only [hk, ↓reduceIte, hJci_int]; ring
          · simp [hk]
        simp_rw [hterm]
        simp [Finset.prod_ite_eq']
      have hFi_jk : ∀ j ∈ Finset.univ.erase i, ∀ k ∈ Finset.univ.erase i,
          (∫ x, (Fi i).indicator (fun z => z j * z k) x ∂(cubeProb n)) =
            if j = k then (1 - lam i) / 3 else 0 := by
        intro j hj k hk
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]
          have hfun : (Fi i).indicator (fun z : Space n => z j * z j) =
              fun x => ∏ r : Fin n, (if r = i then Jci.indicator (fun _ => (1 : ℝ)) (x r)
                else if r = j then (x r) ^ 2 else 1) := by
            ext x
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]
            have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            rw [← Finset.mul_prod_erase _ _ hj_er]
            simp only [hji, ↓reduceIte]
            have h1 : (∏ r ∈ (Finset.univ.erase i).erase j,
                (if r = i then Jci.indicator (fun _ => (1 : ℝ)) (x r)
                  else if r = j then (x r) ^ 2 else 1)) = 1 :=
              Finset.prod_eq_one fun r hr => by
                have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
                have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                simp [hri, hrj]
            rw [h1, mul_one]
            by_cases hx : x i ∈ Icc (c i - lam i) (c i + lam i)
            · have h1 : x ∉ Fi i := fun h => h hx
              have h2 : x i ∉ Jci := fun h => h hx
              rw [indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]
            · have h1 : x ∈ Fi i := hx
              have h2 : x i ∈ Jci := hx
              rw [indicator_of_mem h1, indicator_of_mem h2, one_mul, sq]
          rw [hfun, integral_fintype_prod_cubeProb n
            (fun r t => if r = i then Jci.indicator (fun _ => (1 : ℝ)) t
              else if r = j then t ^ 2 else 1)]
          have hterm : ∀ r : Fin n, (∫ t in Icc (-1 : ℝ) 1,
              if r = i then Jci.indicator (fun _ => (1 : ℝ)) t
              else if r = j then t ^ 2 else 1) / 2 =
              if r = i then 1 - lam i else if r = j then 1 / 3 else 1 := by
            intro r; by_cases hri : r = i
            · simp only [hri, ↓reduceIte, hJci_int]; ring
            · by_cases hrj : r = j
              · subst hrj; simp [hri, integral_Icc_sq]; norm_num
              · simp [hri, hrj]
          simp_rw [hterm]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase _ _ hj_er]
          simp only [hji, ↓reduceIte]
          have h1 : (∏ r ∈ (Finset.univ.erase i).erase j,
              (if r = i then 1 - lam i else if r = j then (1 / 3 : ℝ) else 1)) = 1 :=
            Finset.prod_eq_one fun r hr => by
              have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
              have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              simp [hri, hrj]
          rw [h1, mul_one]; ring
        · simp only [hjk, ↓reduceIte]
          have hfun : (Fi i).indicator (fun z : Space n => z j * z k) =
              fun x => ∏ r : Fin n, (if r = i then Jci.indicator (fun _ => (1 : ℝ)) (x r)
                else if r = j then x r else if r = k then x r else 1) := by
            ext x
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]
            have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            rw [← Finset.mul_prod_erase _ _ hj_er]
            simp only [hji, ↓reduceIte]
            have hk_er : k ∈ (Finset.univ.erase i).erase j :=
              Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
            rw [← Finset.mul_prod_erase _ _ hk_er]
            simp only [hki, Ne.symm hjk, ↓reduceIte]
            have h1 : (∏ r ∈ ((Finset.univ.erase i).erase j).erase k,
                (if r = i then Jci.indicator (fun _ => (1 : ℝ)) (x r)
                  else if r = j then x r else if r = k then x r else 1)) = 1 :=
              Finset.prod_eq_one fun r hr => by
                have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
                have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
                simp [hri, hrj, hrk]
            rw [h1, mul_one]
            by_cases hx : x i ∈ Icc (c i - lam i) (c i + lam i)
            · have h1 : x ∉ Fi i := fun h => h hx
              have h2 : x i ∉ Jci := fun h => h hx
              rw [indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]
            · have h1 : x ∈ Fi i := hx
              have h2 : x i ∈ Jci := hx
              rw [indicator_of_mem h1, indicator_of_mem h2, one_mul]
          rw [hfun, integral_fintype_prod_cubeProb n
            (fun r t => if r = i then Jci.indicator (fun _ => (1 : ℝ)) t
              else if r = j then t else if r = k then t else 1)]
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          simp [hji, integral_Icc_id]
      -- Pointwise bound |∑ ξ_j x_j| ≤ 3/2 + (1/2) * (∑_{j ≠ i} ξ_j x_j)^2 on cube n
      have hquad_int : Integrable (fun x : Space n =>
          (3 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ξ j * x j) ^ 2) (cubeProb n) := by
        have hc : Continuous (fun x : Space n =>
            (3 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ξ j * x j) ^ 2) := by fun_prop
        unfold cubeProb
        exact (hc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
      have hle_quad : (∫ x in Fi i, |∑ j : Fin n, ξ j * x j| ∂(cubeProb n)) ≤
          ∫ x in Fi i, ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ξ j * x j) ^ 2)
            ∂(cubeProb n) := by
        rw [← integral_indicator (hFim i), ← integral_indicator (hFim i)]
        refine integral_mono_ae (hint_lin.indicator (hFim i)) (hquad_int.indicator (hFim i))
          ((ae_cubeProb_mem n).mono fun x hx => ?_)
        by_cases hxi : x ∈ Fi i
        · rw [indicator_of_mem hxi, indicator_of_mem hxi]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          set S' := ∑ j ∈ Finset.univ.erase i, ξ j * x j
          have h1 : |ξ i * x i| ≤ 1 := by
            rw [abs_mul]
            have hx1 : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
            nlinarith [hξ_bd i, abs_nonneg (ξ i), abs_nonneg (x i)]
          have h2 : |ξ i * x i + S'| ≤ |ξ i * x i| + |S'| := abs_add_le _ _
          have h3 : |S'| ≤ (1 + S' ^ 2) / 2 := by
            have : S' ^ 2 = |S'| ^ 2 := (sq_abs _).symm
            nlinarith [sq_nonneg (|S'| - 1)]
          linarith
        · simp [hxi]
      -- Compute the quadratic integral over Fi i
      have hquad_val : (∫ x in Fi i, ((3 / 2 : ℝ) + (1 / 2 : ℝ) *
            (∑ j ∈ Finset.univ.erase i, ξ j * x j) ^ 2) ∂(cubeProb n)) =
          (1 - lam i) * (3 / 2 + (1 / 6 : ℝ) * ∑ j ∈ Finset.univ.erase i, (ξ j) ^ 2) := by
        rw [← integral_indicator (hFim i)]
        have hrew : (Fi i).indicator (fun x : Space n =>
            (3 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ξ j * x j) ^ 2) =
            fun x => (3 / 2 : ℝ) * (Fi i).indicator (fun _ => (1 : ℝ)) x +
              (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
                (ξ j * ξ k) * (Fi i).indicator (fun z => z j * z k) x := by
          ext x
          by_cases hxi : x ∈ Fi i
          · rw [indicator_of_mem hxi, indicator_of_mem hxi, mul_one, sq, Finset.sum_mul]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [indicator_of_mem hxi]; ring
          · simp [hxi]
        have hint_jk : ∀ j k : Fin n,
            Integrable (fun x : Space n => (ξ j * ξ k) * (Fi i).indicator (fun z => z j * z k) x)
              (cubeProb n) := fun j k => by
          have hc : Continuous (fun z : Space n => z j * z k) := by fun_prop
          have hi : Integrable (fun z : Space n => z j * z k) (cubeProb n) := by
            unfold cubeProb
            exact (hc.continuousOn.integrableOn_compact (Witnesses.cube_symmBody n).compact).smul_measure (by simp)
          exact (hi.indicator (hFim i)).const_mul _
        have hint_dbl : Integrable (fun x : Space n => ∑ j ∈ Finset.univ.erase i,
            ∑ k ∈ Finset.univ.erase i, (ξ j * ξ k) * (Fi i).indicator (fun z => z j * z k) x)
            (cubeProb n) :=
          integrable_finset_sum_local _ _ fun j _ =>
            integrable_finset_sum_local _ _ fun k _ => hint_jk j k
        rw [hrew, integral_add (((integrable_const 1).indicator (hFim i)).const_mul _) (hint_dbl.const_mul _),
          integral_const_mul, integral_const_mul, hFi_one,
          integral_finset_sum_local _ _ (fun j _ => integrable_finset_sum_local _ _ fun k _ => hint_jk j k)]
        have hsum_val : (∑ j ∈ Finset.univ.erase i, ∫ x, ∑ k ∈ Finset.univ.erase i,
            (ξ j * ξ k) * (Fi i).indicator (fun z => z j * z k) x ∂(cubeProb n)) =
            ((1 - lam i) / 3) * ∑ j ∈ Finset.univ.erase i, (ξ j) ^ 2 := by
          have hinner : ∀ j ∈ Finset.univ.erase i,
              (∫ x, ∑ k ∈ Finset.univ.erase i, (ξ j * ξ k) * (Fi i).indicator (fun z => z j * z k) x ∂(cubeProb n)) =
              ((1 - lam i) / 3) * (ξ j) ^ 2 := by
            intro j hj
            rw [integral_finset_sum_local _ _ (fun k _ => hint_jk j k)]
            have hterm : ∀ k ∈ Finset.univ.erase i,
                (∫ x, (ξ j * ξ k) * (Fi i).indicator (fun z => z j * z k) x ∂(cubeProb n)) =
                if k = j then ((1 - lam i) / 3) * (ξ j) ^ 2 else 0 := by
              intro k hk
              rw [integral_const_mul, hFi_jk j hj k hk]
              by_cases hkj : k = j
              · subst hkj; simp; ring
              · simp [hkj, Ne.symm hkj]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ j, ite_eq_left_iff.mpr (fun h => absurd hj h)]
          rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        rw [hsum_val]; ring
      have hξ_er : ∑ j ∈ Finset.univ.erase i, (ξ j) ^ 2 ≤ 1 := by
        rw [← hξ_norm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun _ _ _ => sq_nonneg _
      have h1li : 0 ≤ 1 - lam i := by linarith [(hlam i).2.1]
      nlinarith [hle_quad, hquad_val, hξ_er, h1li]
    calc r ≤ ∑ i : Fin n, ∫ x in Fi i, |∑ j : Fin n, ξ j * x j| ∂(cubeProb n) := hr_union
      _ ≤ ∑ i : Fin n, 2 * (1 - lam i) := Finset.sum_le_sum fun i _ => hterm_Fi i
      _ = 2 * L := by rw [← Finset.mul_sum]
  have heq_vec : (fun j : Fin n => u j - v * u' j) = fun j => d1 j + d2 j := funext hsplit_u
  rw [heq_vec]
  linarith [sqrt_sqNorm_add_le d1 d2, hd1_le, hd2_le]

/-! ### Module 8: Counting / Cauchy–Schwarz lemma and main theorem `lem_trim_summary` -/

private lemma counting_bound {m : ℕ} {K : Set (Space (m + 1))}
    (hKcl : IsClosed K) (hKsub : K ⊆ cube (m + 1)) {τ : ℝ} (hτ0 : 0 < τ)
    (α β : Fin (m + 1) → ℝ) (hαβ : ∀ i, -1 ≤ α i ∧ α i ≤ β i ∧ β i ≤ 1)
    (hr_lb : ∀ i : Fin (m + 1),
      (∀ t ∈ Ico (-1 : ℝ) (α i), τ ≤ condMissingProb K i t) ∧
      (∀ t ∈ Ioc (β i) 1, τ ≤ condMissingProb K i t))
    {M : Set (Space (m + 1))} (hMm : MeasurableSet M)
    (hM_cov : ∀ i : Fin (m + 1),
      {x ∈ cube (m + 1) | x i ∈ Ico (-1 : ℝ) (α i) ∪ Ioc (β i) 1} \ K ⊆ M) :
    let l0 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ((α i + 1) + (1 - β i))
    τ ^ 2 * l0 ^ 2 ≤ (cubeProb (m + 1)).real M * (l0 + l0 ^ 2) := by
  intro l0
  have := cubeProb_isProbabilityMeasure (m + 1)
  let Ji : Fin (m + 1) → Set ℝ := fun i => Ico (-1 : ℝ) (α i) ∪ Ioc (β i) 1
  have hJim : ∀ i, MeasurableSet (Ji i) := fun i => measurableSet_Ico.union measurableSet_Ioc
  have hJisub : ∀ i, Ji i ⊆ Icc (-1 : ℝ) 1 := fun i t ht => by
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith [(hαβ i).2.1, (hαβ i).2.2]⟩
    · exact ⟨by linarith [(hαβ i).1, (hαβ i).2.1], h2⟩
  have hJi_disj : ∀ i, Disjoint (Ico (-1 : ℝ) (α i)) (Ioc (β i) 1) := fun i =>
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1, (hαβ i).2.1]
  have hJi_vol : ∀ i, volume.real (Ji i) = (α i + 1) + (1 - β i) := fun i => by
    rw [measureReal_union (hJi_disj i) measurableSet_Ioc,
      Real.volume_real_Ico_of_le (hαβ i).1, Real.volume_real_Ioc_of_le (hαβ i).2.2]
    ring
  let pi : Fin (m + 1) → ℝ := fun i => ((α i + 1) + (1 - β i)) / 2
  have hpi_nn : ∀ i, 0 ≤ pi i := fun i => by dsimp only [pi]; linarith [(hαβ i).1, (hαβ i).2.2]
  have hl0_eq : l0 = ∑ i : Fin (m + 1), pi i := by
    dsimp only [l0, pi]; rw [← Finset.sum_div]; ring
  have hl0_nn : 0 ≤ l0 := by rw [hl0_eq]; exact Finset.sum_nonneg fun i _ => hpi_nn i
  let Ei : Fin (m + 1) → Set (Space (m + 1)) := fun i => {x | x i ∈ Ji i}
  have hEim : ∀ i, MeasurableSet (Ei i) := fun i => (measurable_pi_apply i) (hJim i)
  let Zi : Fin (m + 1) → Space (m + 1) → ℝ := fun i => (Ei i).indicator (fun _ => (1 : ℝ))
  let N : Space (m + 1) → ℝ := fun x => ∑ i : Fin (m + 1), Zi i x
  have hJi_int : ∀ i, (∫ t in Icc (-1 : ℝ) 1, (Ji i).indicator (fun _ => (1 : ℝ)) t) = 2 * pi i := fun i => by
    rw [integral_indicator (hJim i), Measure.restrict_restrict (hJim i),
      inter_eq_left.mpr (hJisub i), setIntegral_const, smul_eq_mul, mul_one, hJi_vol i]
    dsimp only [pi]; ring
  have hZi_int : ∀ i, (∫ x, Zi i x ∂(cubeProb (m + 1))) = pi i := by
    intro i
    have hfun : Zi i = fun x => ∏ k : Fin (m + 1),
        (if k = i then (Ji i).indicator (fun _ => (1 : ℝ)) (x k) else 1) := by
      ext x; rw [Finset.prod_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
      by_cases hx : x i ∈ Ji i <;> simp [Zi, Ei, hx]
    rw [hfun, integral_fintype_prod_cubeProb (m + 1)
      (fun k t => if k = i then (Ji i).indicator (fun _ => (1 : ℝ)) t else 1)]
    have hterm : ∀ k : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1,
        if k = i then (Ji i).indicator (fun _ => (1 : ℝ)) t else 1) / 2 =
        if k = i then pi i else 1 := by
      intro k; by_cases hk : k = i
      · simp only [hk, ↓reduceIte, hJi_int i]; ring
      · simp [hk]
    simp_rw [hterm]; simp [Finset.prod_ite_eq']
  have hZiZj_int : ∀ i j : Fin (m + 1),
      (∫ x, Zi i x * Zi j x ∂(cubeProb (m + 1))) = if i = j then pi i else pi i * pi j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hsq : (fun x => Zi i x * Zi i x) = Zi i := by
        ext x; by_cases hx : x ∈ Ei i <;> simp [Zi, hx]
      rw [hsq, hZi_int i]
    · simp only [hij, ↓reduceIte]
      have hfun : (fun x => Zi i x * Zi j x) = fun x => ∏ k : Fin (m + 1),
          (if k = i then (Ji i).indicator (fun _ => (1 : ℝ)) (x k)
            else if k = j then (Ji j).indicator (fun _ => (1 : ℝ)) (x k) else 1) := by
        ext x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hj_er]
        simp only [Ne.symm hij, ↓reduceIte]
        have h1 : (∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then (Ji i).indicator (fun _ => (1 : ℝ)) (x k)
              else if k = j then (Ji j).indicator (fun _ => (1 : ℝ)) (x k) else 1)) = 1 :=
          Finset.prod_eq_one fun k hk => by
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hki, hkj]
        rw [h1, mul_one]
        by_cases h1 : x i ∈ Ji i <;> by_cases h2 : x j ∈ Ji j <;> simp [Zi, Ei, h1, h2]
      rw [hfun, integral_fintype_prod_cubeProb (m + 1)
        (fun k t => if k = i then (Ji i).indicator (fun _ => (1 : ℝ)) t
          else if k = j then (Ji j).indicator (fun _ => (1 : ℝ)) t else 1)]
      have hterm : ∀ k : Fin (m + 1), (∫ t in Icc (-1 : ℝ) 1,
          if k = i then (Ji i).indicator (fun _ => (1 : ℝ)) t
          else if k = j then (Ji j).indicator (fun _ => (1 : ℝ)) t else 1) / 2 =
          if k = i then pi i else if k = j then pi j else 1 := by
        intro k; by_cases hki : k = i
        · simp only [hki, ↓reduceIte, hJi_int i]; ring
        · by_cases hkj : k = j
          · have hji : j ≠ i := Ne.symm hij
            simp only [hkj, hji, ↓reduceIte, hJi_int j]; ring
          · simp [hki, hkj]
      simp_rw [hterm]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hj_er]
      simp only [Ne.symm hij, ↓reduceIte]
      have h1 : (∏ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then pi i else if k = j then pi j else 1)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
      rw [h1, mul_one]
  have hint_Zi : ∀ i, Integrable (Zi i) (cubeProb (m + 1)) := fun i =>
    (integrable_const 1).indicator (hEim i)
  have hint_ZiZj : ∀ i j, Integrable (fun x => Zi i x * Zi j x) (cubeProb (m + 1)) := fun i j => by
    have hfun : (fun x => Zi i x * Zi j x) = (Ei i ∩ Ei j).indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases h1 : x ∈ Ei i <;> by_cases h2 : x ∈ Ei j <;> simp [Zi, h1, h2]
    rw [hfun]; exact (integrable_const 1).indicator ((hEim i).inter (hEim j))
  have hint_N2 : Integrable (fun x => (N x) ^ 2) (cubeProb (m + 1)) := by
    have hrew : (fun x => (N x) ^ 2) = fun x => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Zi i x * Zi j x := by
      ext x; dsimp only [N]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    rw [hrew]
    exact integrable_finset_sum_local Finset.univ _ fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ => hint_ZiZj i j
  have hN2_le : (∫ x, (N x) ^ 2 ∂(cubeProb (m + 1))) ≤ l0 + l0 ^ 2 := by
    have hrew : (fun x => (N x) ^ 2) = fun x => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Zi i x * Zi j x := by
      ext x; dsimp only [N]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    rw [hrew, integral_finset_sum_local Finset.univ _ (fun i _ =>
      integrable_finset_sum_local Finset.univ _ fun j _ => hint_ZiZj i j)]
    have hinner : ∀ i : Fin (m + 1),
        (∫ x, ∑ j : Fin (m + 1), Zi i x * Zi j x ∂(cubeProb (m + 1))) ≤ pi i + pi i * l0 := by
      intro i
      rw [integral_finset_sum_local Finset.univ _ fun j _ => hint_ZiZj i j]
      simp_rw [hZiZj_int i]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : (∑ j ∈ Finset.univ.erase i, if i = j then pi i else pi i * pi j) ≤ pi i * l0 := by
        have heq : (∑ j ∈ Finset.univ.erase i, if i = j then pi i else pi i * pi j) =
            ∑ j ∈ Finset.univ.erase i, pi i * pi j :=
          Finset.sum_congr rfl fun j hj => by
            have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp [hji]
        rw [heq, ← Finset.mul_sum, hl0_eq]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun j _ _ => hpi_nn j)
          (hpi_nn i)
      linarith
    calc ∑ i : Fin (m + 1), ∫ x, ∑ j : Fin (m + 1), Zi i x * Zi j x ∂(cubeProb (m + 1))
        ≤ ∑ i : Fin (m + 1), (pi i + pi i * l0) := Finset.sum_le_sum fun i _ => hinner i
      _ = l0 + l0 ^ 2 := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hl0_eq]; ring
  -- Lower bound ∫ N * 1_M ≥ τ * l0
  have hint_ZiM : ∀ i, Integrable (fun x => Zi i x * M.indicator (fun _ => (1 : ℝ)) x)
      (cubeProb (m + 1)) := fun i => by
    have hfun : (fun x => Zi i x * M.indicator (fun _ => (1 : ℝ)) x) =
        (Ei i ∩ M).indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases h1 : x ∈ Ei i <;> by_cases h2 : x ∈ M <;> simp [Zi, h1, h2]
    rw [hfun]; exact (integrable_const 1).indicator ((hEim i).inter hMm)
  have hint_NM : Integrable (fun x => N x * M.indicator (fun _ => (1 : ℝ)) x) (cubeProb (m + 1)) := by
    have hrew : (fun x => N x * M.indicator (fun _ => (1 : ℝ)) x) =
        fun x => ∑ i : Fin (m + 1), Zi i x * M.indicator (fun _ => (1 : ℝ)) x := by
      ext x; dsimp only [N]; rw [Finset.sum_mul]
    rw [hrew]; exact integrable_finset_sum_local Finset.univ _ fun i _ => hint_ZiM i
  have hNM_ge : τ * l0 ≤ ∫ x, N x * M.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 1)) := by
    have hrew : (fun x => N x * M.indicator (fun _ => (1 : ℝ)) x) =
        fun x => ∑ i : Fin (m + 1), Zi i x * M.indicator (fun _ => (1 : ℝ)) x := by
      ext x; dsimp only [N]; rw [Finset.sum_mul]
    rw [hrew, integral_finset_sum_local Finset.univ _ fun i _ => hint_ZiM i, hl0_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : τ * pi i ≤ (cubeProb (m + 1)).real ({x ∈ cube (m + 1) | x i ∈ Ji i} \ K) := by
      rw [integral_condMissingProb_on hKcl.measurableSet hKsub i (hJim i) (hJisub i)]
      have hfinJ : IsFiniteMeasure (volume.restrict (Ji i)) :=
        ⟨by simpa using (measure_mono (hJisub i)).trans_lt isCompact_Icc.measure_lt_top⟩
      have hint_r : IntegrableOn (condMissingProb K i) (Ji i) volume := by
        refine Integrable.of_bound
          (measurable_condMissingProb hKcl.measurableSet hKsub i).aestronglyMeasurable 1 ?_
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_of_nonneg (condMissingProb_bounds hKsub i t).1]
        exact (condMissingProb_bounds hKsub i t).2
      have hle : (∫ _t in Ji i, τ) ≤ ∫ t in Ji i, condMissingProb K i t :=
        setIntegral_mono_on (integrable_const τ) hint_r (hJim i) fun t ht => by
          rcases ht with ht1 | ht2
          · exact (hr_lb i).1 t ht1
          · exact (hr_lb i).2 t ht2
      rw [setIntegral_const, smul_eq_mul, hJi_vol i] at hle
      dsimp only [pi]; linarith
    have h2 : (cubeProb (m + 1)).real ({x ∈ cube (m + 1) | x i ∈ Ji i} \ K) ≤
        (cubeProb (m + 1)).real (Ei i ∩ M) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx; exact ⟨hx.1.2, hM_cov i hx⟩
    have h3 : (∫ x, Zi i x * M.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 1))) =
        (cubeProb (m + 1)).real (Ei i ∩ M) := by
      have hfun : (fun x => Zi i x * M.indicator (fun _ => (1 : ℝ)) x) =
          (Ei i ∩ M).indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases h1 : x ∈ Ei i <;> by_cases h2 : x ∈ M <;> simp [Zi, h1, h2]
      rw [hfun, integral_indicator ((hEim i).inter hMm), setIntegral_const, smul_eq_mul, mul_one]
    linarith
  -- Cauchy-Schwarz via 0 ≤ ∫ (t * N - 1_M)^2
  set E2 := ∫ x, (N x) ^ 2 ∂(cubeProb (m + 1))
  set EM := ∫ x, N x * M.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 1))
  set μM := (cubeProb (m + 1)).real M
  have hE2_nn : 0 ≤ E2 := integral_nonneg fun x => sq_nonneg (N x)
  have hCS : EM ^ 2 ≤ E2 * μM := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * E2 - 2 * t * EM + μM := by
      intro t
      have hnn : 0 ≤ ∫ x, (t * N x - M.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(cubeProb (m + 1)) :=
        integral_nonneg fun x => sq_nonneg _
      have hfun : (fun x => (t * N x - M.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          fun x => (t ^ 2 * (N x) ^ 2 - 2 * t * (N x * M.indicator (fun _ => (1 : ℝ)) x)) +
            M.indicator (fun _ => (1 : ℝ)) x := by
        ext x; by_cases hx : x ∈ M <;> simp [hx] <;> ring
      have hint_M : Integrable (M.indicator (fun _ => (1 : ℝ))) (cubeProb (m + 1)) :=
        (integrable_const 1).indicator hMm
      have hint_sub : Integrable (fun x => t ^ 2 * (N x) ^ 2 -
          2 * t * (N x * M.indicator (fun _ => (1 : ℝ)) x)) (cubeProb (m + 1)) :=
        (hint_N2.const_mul _).sub (hint_NM.const_mul _)
      rw [hfun, integral_add hint_sub hint_M, integral_sub (hint_N2.const_mul _) (hint_NM.const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator hMm, setIntegral_const,
        smul_eq_mul, mul_one] at hnn
      exact hnn
    by_cases hE2_0 : E2 = 0
    · have hEM0 : EM = 0 := by
        by_contra hne
        have h := hquad ((μM + 1) / (2 * EM))
        rw [hE2_0, mul_zero, zero_sub] at h
        have : 2 * ((μM + 1) / (2 * EM)) * EM = μM + 1 := by field_simp [hne]
        linarith
      rw [hEM0, hE2_0]; norm_num
    · have hE2_pos : 0 < E2 := lt_of_le_of_ne hE2_nn (Ne.symm hE2_0)
      have h := hquad (EM / E2)
      have hrew : (EM / E2) ^ 2 * E2 - 2 * (EM / E2) * EM + μM = (E2 * μM - EM ^ 2) / E2 := by
        field_simp [hE2_pos.ne']; ring
      rw [hrew, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hμM_nn : 0 ≤ μM := measureReal_nonneg
  have hτl0 : 0 ≤ τ * l0 := mul_nonneg hτ0.le hl0_nn
  have h1 : (τ * l0) ^ 2 ≤ EM ^ 2 := by nlinarith [hNM_ge, hτl0]
  have h2 : E2 * μM ≤ μM * (l0 + l0 ^ 2) := by nlinarith [hN2_le, hμM_nn]
  nlinarith

private lemma lem_trim_slice_bound {m : ℕ}
    {Kc : Set (Space (m + 1))} (hKcl : IsClosed Kc) (hKcsub : Kc ⊆ cube (m + 1))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ_small : 4 * τ ≤ 1 / 2)
    (α β ℓm ℓp c lam : Fin (m + 1) → ℝ)
    (hαβ : ∀ i, -1 ≤ α i ∧ α i ≤ β i ∧ β i ≤ 1)
    (hℓm_def : ∀ i, ℓm i = (α i + 1) / τ)
    (hℓp_def : ∀ i, ℓp i = (1 - β i) / τ)
    (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1 ∧ |c i| ≤ 1 - lam i)
    (hB_end : ∀ i, c i - lam i = -1 + ℓm i ∧ c i + lam i = 1 - ℓp i)
    (hIoo_r : ∀ i, ∀ t ∈ Ioo (α i) (β i), condMissingProb Kc i t ≤ τ)
    (hv_ge_half : (1 / 2 : ℝ) ≤ ∏ i : Fin (m + 1), lam i) :
    let Tinv := diagAffineEquiv c lam (fun i => (hlam i).1)
    let K' : Set (Space (m + 1)) := {y ∈ cube (m + 1) | Tinv y ∈ Kc}
    ∀ i : Fin (m + 1), ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      condMissingProb K' i t ≤ 2 * τ := by
  intro Tinv K' i
  have hK'sub : K' ⊆ cube (m + 1) := fun _ hy => hy.1
  have hK'cl : IsClosed K' :=
    (Witnesses.cube_symmBody (m + 1)).compact.isClosed.inter
      (hKcl.preimage (by
        change Continuous (fun (y : Space (m + 1)) (j : Fin (m + 1)) => c j + lam j * y j)
        fun_prop))
  have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)), t ∈ Ioo (-1 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hnull : volume ({(-1 : ℝ), 1} : Set ℝ) = 0 :=
      Set.Finite.measure_zero ((Set.finite_singleton (1 : ℝ)).insert (-1 : ℝ)) volume
    have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ (-1 : ℝ) ∧ t ≠ (1 : ℝ) := by
      rw [ae_iff]; refine measure_mono_null (fun t ht => ?_) hnull
      simp only [mem_ofPred_eq, not_and_or, not_not] at ht
      rcases ht with rfl | rfl <;> simp
    filter_upwards [hne] with t ⟨h1, h2⟩ ht
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
  filter_upwards [hae_Ioo] with t ht
  set s := c i + lam i * t with hs_def
  have hs_Ioo : s ∈ Ioo (α i) (β i) := by
    have h1 : -1 + ℓm i < s := by rw [← (hB_end i).1]; nlinarith [ht.1, (hlam i).1]
    have h2 : s < 1 - ℓp i := by rw [← (hB_end i).2]; nlinarith [ht.2, (hlam i).1]
    have h3 : α i ≤ -1 + ℓm i := by
      rw [hℓm_def i]
      have : α i + 1 ≤ (α i + 1) / τ := by
        rw [le_div_iff₀ hτ0]; nlinarith [hτ_small, (hαβ i).1]
      linarith
    have h4 : 1 - ℓp i ≤ β i := by
      rw [hℓp_def i]
      have : 1 - β i ≤ (1 - β i) / τ := by
        rw [le_div_iff₀ hτ0]; nlinarith [hτ_small, (hαβ i).2.2]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hrs : condMissingProb Kc i s ≤ τ := hIoo_r i s hs_Ioo
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  let ci : Fin m → ℝ := fun k => c (i.succAbove k)
  let lami : Fin m → ℝ := fun k => lam (i.succAbove k)
  have hlami : ∀ k, 0 < lami k := fun k => (hlam (i.succAbove k)).1
  let φi := diagAffineEquiv ci lami hlami
  let Bi : Set (Space m) := Set.univ.pi (fun k => Icc (ci k - lami k) (ci k + lami k))
  have hBi_sub : Bi ⊆ cube m := by
    intro z hz; rw [Witnesses.cube_eq_pi]; intro k _
    have hk := hz k (mem_univ k); have hck := abs_le.mp (hlam (i.succAbove k)).2.2
    exact ⟨by linarith [hk.1, hck.1], by linarith [hk.2, hck.2]⟩
  set vi : ℝ := ∏ k : Fin m, lami k
  have hvi_ge : (1 / 2 : ℝ) ≤ vi := by
    have hv_fac : (∏ j : Fin (m + 1), lam j) = lam i * vi := Fin.prod_univ_succAbove lam i
    nlinarith [hv_ge_half, (hlam i).1, (hlam i).2.1]
  have hrel : vi * condMissingProb K' i t ≤ condMissingProb Kc i s := by
    unfold condMissingProb
    rw [show m + 1 - 1 = m by omega, coordSlice_vol_eq, coordSlice_vol_eq]
    let Sk' : Set (Space m) := {y : Space m | e.symm (t, y) ∈ K'}
    let Sk : Set (Space m) := {z : Space m | e.symm (s, z) ∈ Kc}
    have hSk'_sub : Sk' ⊆ cube m := fun y hy => by
      have hQ := hK'sub hy; rw [Witnesses.cube_eq_pi] at hQ ⊢
      intro k _; simpa [e] using hQ (i.succAbove k) (mem_univ _)
    have hSk_sub : Sk ⊆ cube m := fun z hz => by
      have hQ := hKcsub hz; rw [Witnesses.cube_eq_pi] at hQ ⊢
      intro k _; simpa [e] using hQ (i.succAbove k) (mem_univ _)
    have hSk'_m : MeasurableSet Sk' :=
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hK'cl.measurableSet
    have hSk_m : MeasurableSet Sk :=
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hKcl.measurableSet
    have hpre_diff : φi ⁻¹' (Bi \ Sk) = cube m \ Sk' := by
      ext y
      simp only [mem_preimage, Set.mem_sdiff, Sk, Sk']
      have hmemB : φi y ∈ Bi ↔ y ∈ cube m := diagAffineEquiv_mem_box_iff ci lami hlami y
      have heq_T : e.symm (s, φi y) = Tinv (e.symm (t, y)) := by
        ext k; by_cases hki : k = i
        · subst hki; simp [e, Tinv, diagAffineEquiv, hs_def]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp [e, Tinv, φi, diagAffineEquiv, ci, lami]
      have hmemK' : y ∈ cube m → (e.symm (t, y) ∈ K' ↔ e.symm (s, φi y) ∈ Kc) := fun hy => by
        rw [heq_T]
        have hty : e.symm (t, y) ∈ cube (m + 1) := by
          rw [Witnesses.cube_eq_pi]; intro k _
          by_cases hki : k = i
          · subst hki; simp [e, ht.1.le, ht.2.le]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
            simpa [e] using (Witnesses.cube_eq_pi m ▸ hy) j (mem_univ j)
        simp [K', hty]
      constructor
      · rintro ⟨h1, h2⟩
        have hy := hmemB.mp h1
        exact ⟨hy, fun h => h2 ((hmemK' hy).mp h)⟩
      · rintro ⟨hy, h2⟩
        exact ⟨hmemB.mpr hy, fun h => h2 ((hmemK' hy).mpr h)⟩
    have hvol_diff : ∀ (S : Set (Space m)), MeasurableSet S → S ⊆ cube m →
        volume.real (cube m \ S) = (2 : ℝ) ^ m - volume.real S := by
      intro S hSm hSsub
      have hun : cube m = (cube m \ S) ∪ S := by
        ext z; by_cases hz : z ∈ S
        · simp [hz, hSsub hz]
        · simp [hz]
      have hdisj : Disjoint (cube m \ S) S := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2
      have hvolQ : volume.real (cube m) = (2 : ℝ) ^ m := Witnesses.vol_cube m
      have hu := measureReal_union (μ := (volume : Measure (Space m))) hdisj hSm
        ((measure_mono Set.sdiff_subset).trans_lt (Witnesses.cube_symmBody m).compact.measure_lt_top).ne
        ((measure_mono hSsub).trans_lt (Witnesses.cube_symmBody m).compact.measure_lt_top).ne
      rw [← hun, hvolQ] at hu; linarith
    have hvol_diff1 : volume.real (cube m \ Sk') = (2 : ℝ) ^ m - volume.real Sk' :=
      hvol_diff Sk' hSk'_m hSk'_sub
    have hvol_diff2 : volume.real (cube m \ Sk) = (2 : ℝ) ^ m - volume.real Sk :=
      hvol_diff Sk hSk_m hSk_sub
    have hvol_scale : volume.real (Bi \ Sk) = vi * volume.real (cube m \ Sk') := by
      have h := volume_real_preimage_diagAffine ci lami hlami (S := Bi \ Sk)
        ((MeasurableSet.univ_pi fun _ => measurableSet_Icc).diff hSk_m)
      rw [hpre_diff] at h; exact h
    have hmono : volume.real (Bi \ Sk) ≤ volume.real (cube m \ Sk) :=
      measureReal_mono (fun z hz => ⟨hBi_sub hz.1, hz.2⟩)
        ((measure_mono Set.sdiff_subset).trans_lt (Witnesses.cube_symmBody m).compact.measure_lt_top).ne
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hrew1 : 1 - volume.real Sk' / (2 : ℝ) ^ m = volume.real (cube m \ Sk') / (2 : ℝ) ^ m := by
      rw [hvol_diff1]; field_simp [h2pos.ne']
    have hrew2 : 1 - volume.real Sk / (2 : ℝ) ^ m = volume.real (cube m \ Sk) / (2 : ℝ) ^ m := by
      rw [hvol_diff2]; field_simp [h2pos.ne']
    rw [hrew1, hrew2, mul_div_assoc', ← hvol_scale]
    exact div_le_div_of_nonneg_right hmono h2pos.le
  nlinarith [hrel, hrs, hvi_ge, (condMissingProb_bounds hK'sub i t).1]

set_option maxHeartbeats 800000 in
private lemma lem_trim_trace_bound {m : ℕ} (hm1 : 1 ≤ m) {C₁ C₂ C : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC_tr : 72 + 64 * C₁ * C₂ ^ 2 ≤ C)
    (hLC : ∀ (f : Space m → ℝ),
      (∀ x ∈ cube m, 0 ≤ f x) → Measurable f →
      (∀ x ∈ cube m, ∀ y ∈ cube m, ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
      Integrable f (cubeProb m) → 0 < (∫ x, f x ∂(cubeProb m)) →
      -C₁ * (∑ k : Fin m, (∫ x, x k * f x ∂(cubeProb m)) ^ 2) / (∫ x, f x ∂(cubeProb m)) ≤
        -(∫ x, totalScore x * f x ∂(cubeProb m)))
    (hBM : ∀ (h : Space m → ℝ),
      Measurable h → (∀ x ∈ cube m, 0 ≤ h x ∧ h x ≤ 1) →
      let b : ℝ := ∫ x, h x ∂(cubeProb m)
      0 < b →
      ∑ k : Fin m, (∫ x, x k * h x ∂(cubeProb m)) ^ 2 ≤
        (C₂ * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2)
    {Kc : Set (Space (m + 1))} (hKcl : IsClosed Kc) (hKcc : Convex ℝ Kc) (hKcsub : Kc ⊆ cube (m + 1))
    {a τ L v A : ℝ} (ha0 : 0 < a) (hτ0 : 0 < τ) (hτ_small : 4 * τ ≤ 1 / 2)
    (hτ_eq : τ = a ^ ((1 : ℝ) / 6)) (hτ3_eq : τ ^ 3 = Real.sqrt a)
    (hsqrt_le_a18 : Real.sqrt a ≤ a ^ ((1 : ℝ) / 8))
    (hL_nn : 0 ≤ L) (hL_small : L ≤ 1 / 1000) (hL_le_2sqrt : L ≤ 2 * Real.sqrt a)
    (hL_le_2A : L ≤ 2 * A / τ ^ 3) (hA_nn : 0 ≤ A)
    (α β ℓm ℓp c lam : Fin (m + 1) → ℝ)
    (hαβ : ∀ i, -1 ≤ α i ∧ α i ≤ β i ∧ β i ≤ 1)
    (hℓm_def : ∀ i, ℓm i = (α i + 1) / τ)
    (hℓp_def : ∀ i, ℓp i = (1 - β i) / τ)
    (hℓm_nn : ∀ i, 0 ≤ ℓm i) (hℓp_nn : ∀ i, 0 ≤ ℓp i)
    (hℓ_sum_le : ∀ i, ℓm i + ℓp i ≤ 2 * L)
    (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1 ∧ |c i| ≤ 1 - lam i)
    (hL_lam : L = ∑ i : Fin (m + 1), (1 - lam i))
    (hB_end : ∀ i, c i - lam i = -1 + ℓm i ∧ c i + lam i = 1 - ℓp i)
    (hIoo_r : ∀ i, ∀ t ∈ Ioo (α i) (β i), condMissingProb Kc i t ≤ τ)
    (hv_def : v = ∏ i : Fin (m + 1), lam i) (hv_ge_half : (1 / 2 : ℝ) ≤ v)
    (hA_def : A = (cubeProb (m + 1)).real
      ((Set.univ.pi fun i => Icc (c i - lam i) (c i + lam i))ᶜ ∩ Kcᶜ))
    (ha_part : a = A + v * missingFrac {y ∈ cube (m + 1) | diagAffineEquiv c lam (fun i => (hlam i).1) y ∈ Kc}) :
    let Tinv := diagAffineEquiv c lam (fun i => (hlam i).1)
    let K' : Set (Space (m + 1)) := {y ∈ cube (m + 1) | Tinv y ∈ Kc}
    v * missingTrace K' + (2 - C * a ^ ((1 : ℝ) / 8)) * A ≤ missingTrace Kc := by
  intro Tinv K'
  have := cubeProb_isProbabilityMeasure (m + 1)
  have hv_pos : 0 < v := by linarith
  let B : Set (Space (m + 1)) := Set.univ.pi (fun i => Icc (c i - lam i) (c i + lam i))
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBsub : B ⊆ cube (m + 1) := by
    intro x hx; rw [Witnesses.cube_eq_pi]; intro i _
    have hi := hx i (mem_univ i); have hci := abs_le.mp (hlam i).2.2
    exact ⟨by linarith [hi.1, hci.1], by linarith [hi.2, hci.2]⟩
  have hK'sub : K' ⊆ cube (m + 1) := fun _ hy => hy.1
  have hK'cl : IsClosed K' :=
    (Witnesses.cube_symmBody (m + 1)).compact.isClosed.inter
      (hKcl.preimage (by
        change Continuous (fun (y : Space (m + 1)) (j : Fin (m + 1)) => c j + lam j * y j)
        fun_prop))
  let Ii : Fin (m + 1) → Set ℝ := fun i => Icc (c i - lam i) (c i + lam i)
  let Jm : Fin (m + 1) → Set ℝ := fun i => Ico (-1 : ℝ) (-1 + ℓm i)
  let Jp : Fin (m + 1) → Set ℝ := fun i => Ioc (1 - ℓp i) 1
  let stripM : Fin (m + 1) → Set (Space (m + 1)) := fun i =>
    {x ∈ cube (m + 1) | (∀ j : Fin (m + 1), j < i → x j ∈ Ii j) ∧ x i ∈ Jm i}
  let stripP : Fin (m + 1) → Set (Space (m + 1)) := fun i =>
    {x ∈ cube (m + 1) | (∀ j : Fin (m + 1), j < i → x j ∈ Ii j) ∧ x i ∈ Jp i}
  have hstripM_m : ∀ i, MeasurableSet (stripM i) := fun i => by
    have h1 : MeasurableSet {x : Space (m + 1) | ∀ j : Fin (m + 1), j < i → x j ∈ Ii j} := by
      have : {x : Space (m + 1) | ∀ j : Fin (m + 1), j < i → x j ∈ Ii j} =
          ⋂ j : Fin (m + 1), ⋂ (_ : j < i), {x : Space (m + 1) | x j ∈ Ii j} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurable_pi_apply j) measurableSet_Icc
    exact (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet.inter
      (h1.inter ((measurable_pi_apply i) measurableSet_Ico))
  have hstripP_m : ∀ i, MeasurableSet (stripP i) := fun i => by
    have h1 : MeasurableSet {x : Space (m + 1) | ∀ j : Fin (m + 1), j < i → x j ∈ Ii j} := by
      have : {x : Space (m + 1) | ∀ j : Fin (m + 1), j < i → x j ∈ Ii j} =
          ⋂ j : Fin (m + 1), ⋂ (_ : j < i), {x : Space (m + 1) | x j ∈ Ii j} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurable_pi_apply j) measurableSet_Icc
    exact (Witnesses.cube_symmBody (m + 1)).compact.isClosed.measurableSet.inter
      (h1.inter ((measurable_pi_apply i) measurableSet_Ioc))
  have hpart_pt : ∀ x ∈ cube (m + 1), ∀ (f : Space (m + 1) → ℝ),
      f x = B.indicator f x + ∑ i : Fin (m + 1), ((stripM i).indicator f x + (stripP i).indicator f x) := by
    intro x hx f
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      have h0 : ∀ i : Fin (m + 1), (stripM i).indicator f x + (stripP i).indicator f x = 0 := by
        intro i
        have hxi : x i ∈ Ii i := hxB i (mem_univ i)
        dsimp only [Ii] at hxi
        rw [(hB_end i).1, (hB_end i).2] at hxi
        have hnm : x ∉ stripM i := fun h => not_le_of_gt h.2.2.2 hxi.1
        have hnp : x ∉ stripP i := fun h => not_le_of_gt h.2.2.1 hxi.2
        simp [hnm, hnp]
      simp [h0]
    · rw [indicator_of_notMem hxB]
      have hex : ∃ j : Fin (m + 1), x j ∉ Ii j := by
        by_contra hall; push Not at hall
        exact hxB fun j _ => hall j
      let bad : Finset (Fin (m + 1)) := Finset.univ.filter fun j => x j ∉ Ii j
      have hbad_ne : bad.Nonempty := by
        obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let i0 := bad.min' hbad_ne
      have hi0_bad : x i0 ∉ Ii i0 := (Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)).2
      have hprev : ∀ j : Fin (m + 1), j < i0 → x j ∈ Ii j := by
        intro j hj; by_contra hnj
        have hjbad : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩
        exact not_le_of_gt hj (Finset.min'_le bad j hjbad)
      have hother : ∀ i : Fin (m + 1), i ≠ i0 →
          (stripM i).indicator f x + (stripP i).indicator f x = 0 := by
        intro i hi
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have hxi : x i ∈ Ii i := hprev i hlt
          dsimp only [Ii] at hxi
          rw [(hB_end i).1, (hB_end i).2] at hxi
          have hnm : x ∉ stripM i := fun h => not_le_of_gt h.2.2.2 hxi.1
          have hnp : x ∉ stripP i := fun h => not_le_of_gt h.2.2.1 hxi.2
          simp [hnm, hnp]
        · have hnm : x ∉ stripM i := fun h => hi0_bad (h.2.1 i0 hgt)
          have hnp : x ∉ stripP i := fun h => hi0_bad (h.2.1 i0 hgt)
          simp [hnm, hnp]
      rw [zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hsum0 : (∑ i ∈ Finset.univ.erase i0, ((stripM i).indicator f x + (stripP i).indicator f x)) = 0 :=
        Finset.sum_eq_zero fun i hi => hother i (Finset.mem_erase.mp hi).1
      rw [hsum0, add_zero]
      have hxi0_Q : x i0 ∈ Icc (-1 : ℝ) 1 := (Witnesses.cube_eq_pi (m + 1) ▸ hx) i0 (mem_univ i0)
      have hEnd := hB_end i0
      have hnotI : x i0 < -1 + ℓm i0 ∨ 1 - ℓp i0 < x i0 := by
        by_contra h; push Not at h
        exact hi0_bad (by dsimp only [Ii]; rw [hEnd.1, hEnd.2]; exact h)
      have hsep : -1 + ℓm i0 ≤ 1 - ℓp i0 := by linarith [hℓ_sum_le i0, hL_small]
      rcases hnotI with hlt | hgt
      · have hm_mem : x ∈ stripM i0 := ⟨hx, hprev, ⟨hxi0_Q.1, hlt⟩⟩
        have hp_nmem : x ∉ stripP i0 := fun h => by linarith [h.2.2.1]
        simp [hm_mem, hp_nmem]
      · have hp_mem : x ∈ stripP i0 := ⟨hx, hprev, ⟨hgt, hxi0_Q.2⟩⟩
        have hm_nmem : x ∉ stripM i0 := fun h => by linarith [h.2.2.2]
        simp [hp_mem, hm_nmem]
  let AM : Fin (m + 1) → ℝ := fun i => (cubeProb (m + 1)).real (stripM i \ Kc)
  let AP : Fin (m + 1) → ℝ := fun i => (cubeProb (m + 1)).real (stripP i \ Kc)
  have hA_sum : A = ∑ i : Fin (m + 1), (AM i + AP i) := by
    have hA_int : A = ∫ x, (Bᶜ ∩ Kcᶜ).indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 1)) := by
      rw [hA_def, integral_indicator (hBm.compl.inter hKcl.measurableSet.compl), setIntegral_const,
        smul_eq_mul, mul_one]
    have hae : (Bᶜ ∩ Kcᶜ).indicator (fun _ => (1 : ℝ)) =ᵐ[cubeProb (m + 1)]
        fun x => ∑ i : Fin (m + 1), ((stripM i \ Kc).indicator (fun _ => (1 : ℝ)) x +
          (stripP i \ Kc).indicator (fun _ => (1 : ℝ)) x) := by
      filter_upwards [ae_cubeProb_mem (m + 1)] with x hx
      have hp := hpart_pt x hx (Kcᶜ.indicator (fun _ => (1 : ℝ)))
      have h1 : Kcᶜ.indicator (fun _ => (1 : ℝ)) x - B.indicator (Kcᶜ.indicator (fun _ => (1 : ℝ))) x =
          (Bᶜ ∩ Kcᶜ).indicator (fun _ => (1 : ℝ)) x := by
        by_cases hxB : x ∈ B <;> by_cases hxK : x ∈ Kc <;> simp [hxB, hxK]
      have h2 : ∀ i, (stripM i).indicator (Kcᶜ.indicator (fun _ => (1 : ℝ))) x =
          (stripM i \ Kc).indicator (fun _ => (1 : ℝ)) x := fun i => by
        by_cases h1 : x ∈ stripM i <;> by_cases h2 : x ∈ Kc <;> simp [h1, h2]
      have h3 : ∀ i, (stripP i).indicator (Kcᶜ.indicator (fun _ => (1 : ℝ))) x =
          (stripP i \ Kc).indicator (fun _ => (1 : ℝ)) x := fun i => by
        by_cases h1 : x ∈ stripP i <;> by_cases h2 : x ∈ Kc <;> simp [h1, h2]
      simp_rw [h2, h3] at hp; linarith
    have hint_st : ∀ i : Fin (m + 1), Integrable
        (fun x => (stripM i \ Kc).indicator (fun _ => (1 : ℝ)) x +
          (stripP i \ Kc).indicator (fun _ => (1 : ℝ)) x) (cubeProb (m + 1)) := fun i =>
      ((integrable_const 1).indicator ((hstripM_m i).diff hKcl.measurableSet)).add
        ((integrable_const 1).indicator ((hstripP_m i).diff hKcl.measurableSet))
    rw [hA_int, integral_congr_ae hae,
      integral_finset_sum_local Finset.univ
        (fun i x => (stripM i \ Kc).indicator (fun _ => (1 : ℝ)) x +
          (stripP i \ Kc).indicator (fun _ => (1 : ℝ)) x) (fun i _ => hint_st i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add ((integrable_const 1).indicator ((hstripM_m i).diff hKcl.measurableSet))
        ((integrable_const 1).indicator ((hstripP_m i).diff hKcl.measurableSet)),
      integral_indicator ((hstripM_m i).diff hKcl.measurableSet),
      integral_indicator ((hstripP_m i).diff hKcl.measurableSet),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hint_tot : Integrable (Kcᶜ.indicator totalScore) (cubeProb (m + 1)) := by
    have hc : Continuous (totalScore (n := m + 1)) := by unfold totalScore coordScore; fun_prop
    have hi : Integrable (totalScore (n := m + 1)) (cubeProb (m + 1)) := by
      unfold cubeProb
      exact (hc.continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
    exact hi.indicator hKcl.measurableSet.compl
  have htr_part : missingTrace Kc =
      (∫ x in B, Kcᶜ.indicator totalScore x ∂(cubeProb (m + 1))) +
      ∑ i : Fin (m + 1), ((∫ x in stripM i, Kcᶜ.indicator totalScore x ∂(cubeProb (m + 1))) +
        (∫ x in stripP i, Kcᶜ.indicator totalScore x ∂(cubeProb (m + 1)))) := by
    rw [missingTrace_eq_integral_totalScore hKcl.measurableSet]
    have hae : Kcᶜ.indicator totalScore =ᵐ[cubeProb (m + 1)]
        fun x => B.indicator (Kcᶜ.indicator totalScore) x +
          ∑ i : Fin (m + 1), ((stripM i).indicator (Kcᶜ.indicator totalScore) x +
            (stripP i).indicator (Kcᶜ.indicator totalScore) x) :=
      (ae_cubeProb_mem (m + 1)).mono fun x hx => hpart_pt x hx (Kcᶜ.indicator totalScore)
    have hint_st : ∀ i : Fin (m + 1), Integrable
        (fun x => (stripM i).indicator (Kcᶜ.indicator totalScore) x +
          (stripP i).indicator (Kcᶜ.indicator totalScore) x) (cubeProb (m + 1)) := fun i =>
      (hint_tot.indicator (hstripM_m i)).add (hint_tot.indicator (hstripP_m i))
    rw [integral_congr_ae hae,
      integral_add (hint_tot.indicator hBm)
        (integrable_finset_sum_local Finset.univ
          (fun i x => (stripM i).indicator (Kcᶜ.indicator totalScore) x +
            (stripP i).indicator (Kcᶜ.indicator totalScore) x) (fun i _ => hint_st i)),
      integral_indicator hBm,
      integral_finset_sum_local Finset.univ
        (fun i x => (stripM i).indicator (Kcᶜ.indicator totalScore) x +
          (stripP i).indicator (Kcᶜ.indicator totalScore) x) (fun i _ => hint_st i)]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (hint_tot.indicator (hstripM_m i)) (hint_tot.indicator (hstripP_m i)),
      integral_indicator (hstripM_m i), integral_indicator (hstripP_m i)]
  -- Inner box trace lower bound
  have hB_trace : v * missingTrace K' - 12 * L * a ≤
      ∫ x in B, Kcᶜ.indicator totalScore x ∂(cubeProb (m + 1)) := by
    rw [integral_box_diagAffine_cubeProb c lam (fun i => (hlam i).1) hBsub, ← hv_def,
      missingTrace_eq_integral_totalScore hK'cl.measurableSet]
    have hae : (fun y => Kcᶜ.indicator totalScore (Tinv y)) =ᵐ[cubeProb (m + 1)]
        fun y => K'ᶜ.indicator (fun z => totalScore (Tinv z)) y := by
      filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
      by_cases hTy : Tinv y ∈ Kc
      · have hyK' : y ∈ K' := ⟨hy, hTy⟩; simp [hTy, hyK']
      · have hyK' : y ∉ K' := fun h => hTy h.2; simp [hTy, hyK']
    rw [integral_congr_ae hae]
    have hc_tot : Continuous (totalScore (n := m + 1)) := by unfold totalScore coordScore; fun_prop
    have hc_T : Continuous (fun y : Space (m + 1) => totalScore (Tinv y)) :=
      hc_tot.comp (by
        change Continuous (fun (y : Space (m + 1)) (j : Fin (m + 1)) => c j + lam j * y j)
        fun_prop)
    have hint1 : Integrable (K'ᶜ.indicator totalScore) (cubeProb (m + 1)) := by
      unfold cubeProb
      exact ((hc_tot.continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)).indicator
        hK'cl.measurableSet.compl
    have hint2 : Integrable (K'ᶜ.indicator (fun z => totalScore (Tinv z))) (cubeProb (m + 1)) := by
      unfold cubeProb
      exact ((hc_T.continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)).indicator
        hK'cl.measurableSet.compl
    have hint12 : Integrable (fun y : Space (m + 1) =>
        12 * L * K'ᶜ.indicator (fun _ => (1 : ℝ)) y) (cubeProb (m + 1)) :=
      ((integrable_const 1).indicator hK'cl.measurableSet.compl).const_mul (12 * L)
    have hpt : ∀ y ∈ cube (m + 1),
        K'ᶜ.indicator totalScore y - 12 * L * K'ᶜ.indicator (fun _ => (1 : ℝ)) y ≤
        K'ᶜ.indicator (fun z => totalScore (Tinv z)) y := by
      intro y hy
      by_cases hyK' : y ∈ K'
      · simp [hyK']
      · simp only [mem_compl_iff, hyK', not_false_eq_true, indicator_of_mem, mul_one]
        have hd := totalScore_diagAffine_diff c lam hlam hy
        rw [← hL_lam] at hd
        linarith [(abs_le.mp hd).1]
    have hineq := integral_mono_ae (hint1.sub hint12) hint2 ((ae_cubeProb_mem (m + 1)).mono hpt)
    change (∫ y, (K'ᶜ.indicator totalScore y - 12 * L * K'ᶜ.indicator (fun _ => (1 : ℝ)) y) ∂(cubeProb (m + 1))) ≤
      ∫ y, K'ᶜ.indicator (fun z => totalScore (Tinv z)) y ∂(cubeProb (m + 1)) at hineq
    have h1m : (∫ y, K'ᶜ.indicator (fun _ => (1 : ℝ)) y ∂(cubeProb (m + 1))) = missingFrac K' := by
      rw [integral_indicator hK'cl.measurableSet.compl, setIntegral_const, smul_eq_mul, mul_one,
        ← missingFrac_eq_cubeProb hK'cl.measurableSet hK'sub]
    rw [integral_sub hint1 hint12, integral_const_mul, h1m] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hv_pos.le
    have hva' : v * missingFrac K' ≤ a := by linarith [ha_part, hA_nn]
    nlinarith [hmul, hva', hL_nn]
  -- Strip trace lower bounds
  set η : ℝ := 24 * L + 8 * C₁ * C₂ ^ 2 * τ * Real.log (Real.exp 1 / τ) with hη_def
  have hstrip_lower : ∀ i : Fin (m + 1),
      (2 - η) * AM i ≤ (∫ x in stripM i, Kcᶜ.indicator totalScore x ∂(cubeProb (m + 1))) ∧
      (2 - η) * AP i ≤ (∫ x in stripP i, Kcᶜ.indicator totalScore x ∂(cubeProb (m + 1))) := by
    intro i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
    let c' : Fin m → ℝ := fun k => if i.succAbove k < i then c (i.succAbove k) else 0
    let lam' : Fin m → ℝ := fun k => if i.succAbove k < i then lam (i.succAbove k) else 1
    have hlam' : ∀ k, 0 < lam' k ∧ lam' k ≤ 1 ∧ |c' k| ≤ 1 - lam' k := fun k => by
      dsimp only [c', lam']; split_ifs
      · exact hlam (i.succAbove k)
      · norm_num
    have hLsum' : ∑ k : Fin m, (1 - lam' k) ≤ L := by
      rw [hL_lam]
      have h1 : (∑ k : Fin m, (1 - lam' k)) ≤ ∑ k : Fin m, (1 - lam (i.succAbove k)) :=
        Finset.sum_le_sum fun k _ => by
          dsimp only [lam']; split_ifs
          · exact le_rfl
          · linarith [(hlam (i.succAbove k)).2.1]
      have h2 : (∑ k : Fin m, (1 - lam (i.succAbove k))) ≤ ∑ j : Fin (m + 1), (1 - lam j) := by
        rw [Fin.sum_univ_succAbove _ i]; linarith [(hlam i).2.1]
      linarith
    have hw_ge' : (1 / 2 : ℝ) ≤ ∏ k : Fin m, lam' k := by
      have h1 : v ≤ ∏ k : Fin m, lam' k := by
        rw [hv_def, Fin.prod_univ_succAbove _ i]
        have h2 : lam i * (∏ k : Fin m, lam (i.succAbove k)) ≤ 1 * (∏ k : Fin m, lam' k) := by
          refine mul_le_mul (hlam i).2.1 ?_ (Finset.prod_nonneg fun k _ => (hlam (i.succAbove k)).1.le) zero_le_one
          exact prod_le_prod_of_nonneg Finset.univ (fun k => lam (i.succAbove k)) lam'
            (fun k _ => (hlam (i.succAbove k)).1.le) fun k _ => by
              dsimp only [lam']; split_ifs
              · exact le_rfl
              · exact (hlam (i.succAbove k)).2.1
        linarith
      linarith
    let Btr : Set (Space m) := Set.univ.pi (fun k => Icc (c' k - lam' k) (c' k + lam' k))
    have hBtr_eq : ∀ (J : Set ℝ), J ⊆ Icc (-1 : ℝ) 1 →
        e ⁻¹' (J ×ˢ Btr) = {x ∈ cube (m + 1) | (∀ j : Fin (m + 1), j < i → x j ∈ Ii j) ∧ x i ∈ J} := by
      intro J hJsub; ext x
      have he1 : (e x).1 = x i := rfl
      have he2 : ∀ k : Fin m, (e x).2 k = x (i.succAbove k) := fun k => rfl
      simp only [mem_preimage, mem_prod, Btr, mem_univ_pi, mem_ofPred_eq, Witnesses.cube_eq_pi,
        he1, he2]
      constructor
      · rintro ⟨hx1, hx2⟩
        refine ⟨fun j => ?_, fun j hj => ?_, hx1⟩
        · by_cases hji : j = i
          · subst hji; exact hJsub hx1
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
            have hk := hx2 k
            dsimp only [c', lam'] at hk
            split_ifs at hk
            · have hci := abs_le.mp (hlam (i.succAbove k)).2.2
              exact ⟨by linarith [hk.1, hci.1], by linarith [hk.2, hci.2]⟩
            · exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
        · have hji : j ≠ i := ne_of_lt hj
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          have hk := hx2 k
          dsimp only [c', lam'] at hk
          simp only [hj, ↓reduceIte] at hk
          exact hk
      · rintro ⟨hxQ, hprev, hxi⟩
        refine ⟨hxi, fun k => ?_⟩
        dsimp only [c', lam']; split_ifs with hlt
        · exact hprev (i.succAbove k) hlt
        · have hk := hxQ (i.succAbove k)
          exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    constructor
    · by_cases hℓ0 : ℓm i = 0
      · have hemp : stripM i = ∅ := by
          ext x; simp only [stripM, Jm, hℓ0, add_zero, Ico_self, mem_empty_iff_false,
            mem_ofPred_eq, and_false]
        have hAM0 : AM i = 0 := by dsimp only [AM]; rw [hemp, Set.empty_sdiff]; simp
        rw [hAM0, hemp, mul_zero, Measure.restrict_empty, integral_zero_measure]
      · have hJm_sub : Jm i ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
          ⟨ht.1, by linarith [ht.2, hℓ_sum_le i, hL_small, hℓp_nn i]⟩
        have hJm_miss : (∫ t in Jm i, condMissingProb Kc i t) ≤ 2 * τ * ((-1 + ℓm i) - (-1)) := by
          have hfin : IsFiniteMeasure (volume.restrict (Jm i)) :=
            ⟨by simpa using (measure_mono hJm_sub).trans_lt isCompact_Icc.measure_lt_top⟩
          have hint_r : IntegrableOn (condMissingProb Kc i) (Jm i) volume := by
            refine Integrable.of_bound
              (measurable_condMissingProb hKcl.measurableSet hKcsub i).aestronglyMeasurable 1 ?_
            filter_upwards with t
            rw [Real.norm_eq_abs, abs_of_nonneg (condMissingProb_bounds hKcsub i t).1]
            exact (condMissingProb_bounds hKcsub i t).2
          have hα_lt : α i < -1 + ℓm i := by
            have hα_pos : 0 < α i + 1 := by
              by_contra h; push Not at h
              have h0 : α i + 1 = 0 := by linarith [(hαβ i).1]
              have : ℓm i = 0 := by rw [hℓm_def i, h0, zero_div]
              exact hℓ0 this
            rw [hℓm_def i]
            have : α i + 1 < (α i + 1) / τ := by rw [lt_div_iff₀ hτ0]; nlinarith [hτ_small]
            linarith
          have hsplitJ : Jm i = Ico (-1 : ℝ) (α i) ∪ Ico (α i) (-1 + ℓm i) :=
            (Ico_union_Ico_eq_Ico (hαβ i).1 hα_lt.le).symm
          have hdisjJ : Disjoint (Ico (-1 : ℝ) (α i)) (Ico (α i) (-1 + ℓm i)) :=
            Set.disjoint_left.mpr fun t h1 h2 => not_le_of_gt h1.2 h2.1
          rw [hsplitJ, setIntegral_union hdisjJ measurableSet_Ico
            (hint_r.mono_set (by rw [hsplitJ]; exact subset_union_left))
            (hint_r.mono_set (by rw [hsplitJ]; exact subset_union_right))]
          have hpart1 : (∫ t in Ico (-1 : ℝ) (α i), condMissingProb Kc i t) ≤ α i + 1 := by
            have hle := setIntegral_mono_on (hint_r.mono_set (by rw [hsplitJ]; exact subset_union_left))
              (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) measurableSet_Ico fun t _ =>
                (condMissingProb_bounds hKcsub i t).2
            rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le (hαβ i).1] at hle
            linarith
          have hpart2 : (∫ t in Ico (α i) (-1 + ℓm i), condMissingProb Kc i t) ≤ τ * ℓm i := by
            rw [integral_Ico_eq_integral_Ioo]
            have hle := setIntegral_mono_on
              (hint_r.mono_set (Ioo_subset_Ico_self.trans (by rw [hsplitJ]; exact subset_union_right)))
              (integrableOn_const (C := τ) (hs := by simp)) measurableSet_Ioo fun t ht => by
                have htG : t ∈ Ioo (α i) (β i) := ⟨ht.1, by
                  have : -1 + ℓm i ≤ 1 - ℓp i := by linarith [hℓ_sum_le i, hL_small]
                  have : 1 - ℓp i ≤ β i := by
                    rw [hℓp_def i]
                    have : 1 - β i ≤ (1 - β i) / τ := by
                      rw [le_div_iff₀ hτ0]; nlinarith [hτ_small, (hαβ i).2.2]
                    linarith
                  linarith [ht.2]⟩
                exact hIoo_r i t htG
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hα_lt.le] at hle
            nlinarith [(hαβ i).1, hτ0]
          have hα_eq_τ : α i + 1 = τ * ℓm i := by rw [hℓm_def i]; field_simp [hτ0.ne']
          linarith
        have hst := strip_trace_lower hm1 hC₁ hC₂ hLC hBM
          hKcl hKcc hKcsub i (by linarith [lt_of_le_of_ne (hℓm_nn i) (Ne.symm hℓ0)] : (-1 : ℝ) < -1 + ℓm i)
          (Jm i) measurableSet_Ico (convex_Ico _ _) Ioo_subset_Ico_self Ico_subset_Icc_self hJm_sub
          (fun t ht => by
            have : |t| = -t := abs_of_nonpos (by linarith [ht.2, hℓ_sum_le i, hL_small, hℓp_nn i])
            rw [this]; linarith [ht.2])
          hJm_miss c' lam' hlam' hLsum' hw_ge' hτ0 hτ_small hL_nn
          (by linarith [hℓ_sum_le i, hℓp_nn i])
        have hSeq : e ⁻¹' (Jm i ×ˢ Btr) = stripM i := hBtr_eq (Jm i) hJm_sub
        dsimp only at hst
        rw [hSeq] at hst
        have hη_eq : 2 - 24 * L - 8 * C₁ * C₂ ^ 2 * τ * Real.log (Real.exp 1 / τ) = 2 - η := by
          rw [hη_def]; ring
        rw [hη_eq] at hst; exact hst
    · by_cases hℓ0 : ℓp i = 0
      · have hemp : stripP i = ∅ := by
          ext x; simp only [stripP, Jp, hℓ0, sub_zero, Ioc_self, mem_empty_iff_false,
            mem_ofPred_eq, and_false]
        have hAP0 : AP i = 0 := by dsimp only [AP]; rw [hemp, Set.empty_sdiff]; simp
        rw [hAP0, hemp, mul_zero, Measure.restrict_empty, integral_zero_measure]
      · have hJp_sub : Jp i ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
          ⟨by linarith [ht.1, hℓ_sum_le i, hL_small, hℓm_nn i], ht.2⟩
        have hJp_miss : (∫ t in Jp i, condMissingProb Kc i t) ≤ 2 * τ * (1 - (1 - ℓp i)) := by
          have hfin : IsFiniteMeasure (volume.restrict (Jp i)) :=
            ⟨by simpa using (measure_mono hJp_sub).trans_lt isCompact_Icc.measure_lt_top⟩
          have hint_r : IntegrableOn (condMissingProb Kc i) (Jp i) volume := by
            refine Integrable.of_bound
              (measurable_condMissingProb hKcl.measurableSet hKcsub i).aestronglyMeasurable 1 ?_
            filter_upwards with t
            rw [Real.norm_eq_abs, abs_of_nonneg (condMissingProb_bounds hKcsub i t).1]
            exact (condMissingProb_bounds hKcsub i t).2
          have hβ_gt : 1 - ℓp i < β i := by
            have hβ_pos : 0 < 1 - β i := by
              by_contra h; push Not at h
              have h0 : 1 - β i = 0 := by linarith [(hαβ i).2.2]
              have : ℓp i = 0 := by rw [hℓp_def i, h0, zero_div]
              exact hℓ0 this
            rw [hℓp_def i]
            have : 1 - β i < (1 - β i) / τ := by rw [lt_div_iff₀ hτ0]; nlinarith [hτ_small]
            linarith
          have hsplitJ : Jp i = Ioc (1 - ℓp i) (β i) ∪ Ioc (β i) 1 :=
            (Ioc_union_Ioc_eq_Ioc hβ_gt.le (hαβ i).2.2).symm
          have hdisjJ : Disjoint (Ioc (1 - ℓp i) (β i)) (Ioc (β i) 1) :=
            Set.disjoint_left.mpr fun t h1 h2 => not_le_of_gt h2.1 h1.2
          rw [hsplitJ, setIntegral_union hdisjJ measurableSet_Ioc
            (hint_r.mono_set (by rw [hsplitJ]; exact subset_union_left))
            (hint_r.mono_set (by rw [hsplitJ]; exact subset_union_right))]
          have hpart1 : (∫ t in Ioc (1 - ℓp i) (β i), condMissingProb Kc i t) ≤ τ * ℓp i := by
            rw [integral_Ioc_eq_integral_Ioo]
            have hle := setIntegral_mono_on
              (hint_r.mono_set (Ioo_subset_Ioc_self.trans (by rw [hsplitJ]; exact subset_union_left)))
              (integrableOn_const (C := τ) (hs := by simp)) measurableSet_Ioo fun t ht => by
                have htG : t ∈ Ioo (α i) (β i) := ⟨by
                  have : -1 + ℓm i ≤ 1 - ℓp i := by linarith [hℓ_sum_le i, hL_small]
                  have : α i ≤ -1 + ℓm i := by
                    rw [hℓm_def i]
                    have : α i + 1 ≤ (α i + 1) / τ := by
                      rw [le_div_iff₀ hτ0]; nlinarith [hτ_small, (hαβ i).1]
                    linarith
                  linarith [ht.1], ht.2⟩
                exact hIoo_r i t htG
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hβ_gt.le] at hle
            nlinarith [(hαβ i).2.2, hτ0]
          have hpart2 : (∫ t in Ioc (β i) 1, condMissingProb Kc i t) ≤ 1 - β i := by
            have hle := setIntegral_mono_on (hint_r.mono_set (by rw [hsplitJ]; exact subset_union_right))
              (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) measurableSet_Ioc fun t _ =>
                (condMissingProb_bounds hKcsub i t).2
            rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (hαβ i).2.2] at hle
            linarith
          have hβ_eq_τ : 1 - β i = τ * ℓp i := by rw [hℓp_def i]; field_simp [hτ0.ne']
          linarith
        have hst := strip_trace_lower hm1 hC₁ hC₂ hLC hBM
          hKcl hKcc hKcsub i (by linarith [lt_of_le_of_ne (hℓp_nn i) (Ne.symm hℓ0)] : 1 - ℓp i < 1)
          (Jp i) measurableSet_Ioc (convex_Ioc _ _) Ioo_subset_Ioc_self Ioc_subset_Icc_self hJp_sub
          (fun t ht => by
            have : |t| = t := abs_of_nonneg (by linarith [ht.1, hℓ_sum_le i, hL_small, hℓm_nn i])
            rw [this]; linarith [ht.1])
          hJp_miss c' lam' hlam' hLsum' hw_ge' hτ0 hτ_small hL_nn
          (by linarith [hℓ_sum_le i, hℓm_nn i])
        have hSeq : e ⁻¹' (Jp i ×ˢ Btr) = stripP i := hBtr_eq (Jp i) hJp_sub
        dsimp only at hst
        rw [hSeq] at hst
        have hη_eq : 2 - 24 * L - 8 * C₁ * C₂ ^ 2 * τ * Real.log (Real.exp 1 / τ) = 2 - η := by
          rw [hη_def]; ring
        rw [hη_eq] at hst; exact hst
  -- Combine inner box and strips
  have hsum_strips : (2 - η) * A ≤ ∑ i : Fin (m + 1),
      ((∫ x in stripM i, Kcᶜ.indicator totalScore x ∂(cubeProb (m + 1))) +
       (∫ x in stripP i, Kcᶜ.indicator totalScore x ∂(cubeProb (m + 1)))) := by
    rw [hA_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [(hstrip_lower i).1, (hstrip_lower i).2]
  have hLa_le : 12 * L * a ≤ 24 * a ^ ((1 : ℝ) / 8) * A := by
    have h1 : L * a ≤ 2 * Real.sqrt a * A := by
      calc L * a ≤ (2 * A / τ ^ 3) * a := mul_le_mul_of_nonneg_right hL_le_2A ha0.le
        _ = 2 * Real.sqrt a * A := by
            rw [hτ3_eq]
            have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
            field_simp [hsq_pos.ne']
            rw [Real.sq_sqrt ha0.le]
    nlinarith [h1, hsqrt_le_a18, hA_nn]
  have hη_le : η ≤ (48 + 64 * C₁ * C₂ ^ 2) * a ^ ((1 : ℝ) / 8) := by
    have h1 : 24 * L ≤ 48 * a ^ ((1 : ℝ) / 8) := by linarith [hL_le_2sqrt, hsqrt_le_a18]
    have h2 := tau_mul_log_le_a_pow ha0
    rw [← hτ_eq] at h2
    have h3 : 8 * C₁ * C₂ ^ 2 * (τ * Real.log (Real.exp 1 / τ)) ≤
        8 * C₁ * C₂ ^ 2 * (8 * a ^ ((1 : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [hη_def]; linarith
  have hηA : η * A + 12 * L * a ≤ C * a ^ ((1 : ℝ) / 8) * A := by
    have h1 : η * A ≤ (48 + 64 * C₁ * C₂ ^ 2) * a ^ ((1 : ℝ) / 8) * A :=
      mul_le_mul_of_nonneg_right hη_le hA_nn
    have h2 : (72 + 64 * C₁ * C₂ ^ 2) * a ^ ((1 : ℝ) / 8) * A ≤ C * a ^ ((1 : ℝ) / 8) * A :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_tr (Real.rpow_nonneg ha0.le _)) hA_nn
    linarith
  linarith [htr_part, hB_trace, hsum_strips, hηA]

set_option maxHeartbeats 800000 in
private lemma lem_trim_centroid_bound {m : ℕ} {C₂ C : ℝ}
    (hC₂ : 0 < C₂) (hC_cent : 48 * C₂ + 32 * C₂ ^ 2 ≤ C)
    (hBM : ∀ (h : Space (m + 1) → ℝ),
      Measurable h → (∀ x ∈ cube (m + 1), 0 ≤ h x ∧ h x ≤ 1) →
      let b : ℝ := ∫ x, h x ∂(cubeProb (m + 1))
      0 < b →
      ∑ j : Fin (m + 1), (∫ x, x j * h x ∂(cubeProb (m + 1))) ^ 2 ≤
        (C₂ * b * Real.sqrt (Real.log (Real.exp 1 / b))) ^ 2)
    {Kc : Set (Space (m + 1))} (hKcl : IsClosed Kc) (hKcsub : Kc ⊆ cube (m + 1))
    {a τ L v A : ℝ} (ha0 : 0 < a) (ha_le : a ≤ 1 / 4) (ha_eq : a = missingFrac Kc)
    (hτ3_eq : τ ^ 3 = Real.sqrt a)
    (hL_nn : 0 ≤ L) (hL_le_2A : L ≤ 2 * A / τ ^ 3) (hA_nn : 0 ≤ A)
    (c lam : Fin (m + 1) → ℝ)
    (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1 ∧ |c i| ≤ 1 - lam i)
    (hL_lam : L = ∑ i : Fin (m + 1), (1 - lam i))
    (hv_def : v = ∏ i : Fin (m + 1), lam i) (hv_le1 : v ≤ 1)
    (h1_sub_v : 1 - v ≤ L) (hv_ge_half : (1 / 2 : ℝ) ≤ v)
    (hA_def : A = (cubeProb (m + 1)).real
      ((Set.univ.pi fun i => Icc (c i - lam i) (c i + lam i))ᶜ ∩ Kcᶜ))
    (ha_part : a = A + v * missingFrac {y ∈ cube (m + 1) | diagAffineEquiv c lam (fun i => (hlam i).1) y ∈ Kc}) :
    let Tinv := diagAffineEquiv c lam (fun i => (hlam i).1)
    let K' : Set (Space (m + 1)) := {y ∈ cube (m + 1) | Tinv y ∈ Kc}
    |volFrac Kc * sqNorm (retainedCentroid Kc) -
      v * volFrac K' * sqNorm (retainedCentroid K')| ≤
      C * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := by
  intro Tinv K'
  have := cubeProb_isProbabilityMeasure (m + 1)
  have hv_pos : 0 < v := by linarith
  have ha_le1 : a ≤ 1 := by linarith
  let B : Set (Space (m + 1)) := Set.univ.pi (fun i => Icc (c i - lam i) (c i + lam i))
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBsub : B ⊆ cube (m + 1) := by
    intro x hx; rw [Witnesses.cube_eq_pi]; intro i _
    have hi := hx i (mem_univ i); have hci := abs_le.mp (hlam i).2.2
    exact ⟨by linarith [hi.1, hci.1], by linarith [hi.2, hci.2]⟩
  have hK'sub : K' ⊆ cube (m + 1) := fun _ hy => hy.1
  have hK'cl : IsClosed K' :=
    (Witnesses.cube_symmBody (m + 1)).compact.isClosed.inter
      (hKcl.preimage (by
        change Continuous (fun (y : Space (m + 1)) (j : Fin (m + 1)) => c j + lam j * y j)
        fun_prop))
  set p := volFrac Kc with hp_def
  set p' := volFrac K' with hp'_def
  set a' := missingFrac K' with ha'_def
  have hp_eq : p = 1 - a := by rw [hp_def, ha_eq, missingFrac]; ring
  have hp'_eq : p' = 1 - a' := by rw [hp'_def, ha'_def, missingFrac]; ring
  have ha'_nn : 0 ≤ a' := by
    rw [ha'_def, missingFrac_eq_cubeProb hK'cl.measurableSet hK'sub]; exact measureReal_nonneg
  have ha'_le : a' ≤ 2 * a := by nlinarith [ha_part, hA_nn, hv_ge_half]
  have hp_ge : 1 / 2 ≤ p := by linarith [hp_eq, ha_le]
  have hp'_ge : 1 / 2 ≤ p' := by linarith [hp'_eq, ha'_le, ha_le]
  have hp_pos : 0 < p := by linarith
  have hp'_pos : 0 < p' := by linarith
  let u : Space (m + 1) := fun j => ∫ x, Kc.indicator (fun z => z j) x ∂(cubeProb (m + 1))
  let u' : Space (m + 1) := fun j => ∫ y, K'.indicator (fun z => z j) y ∂(cubeProb (m + 1))
  have hpm2 : p * sqNorm (retainedCentroid Kc) = sqNorm u / p := by
    unfold retainedCentroid sqNorm
    rw [ite_eq_right_iff.mpr (fun h => absurd h hp_pos.ne')]
    simp_rw [div_pow, ← Finset.sum_div, ← hp_def]
    field_simp [hp_pos.ne']; rfl
  have hpm'2 : v * p' * sqNorm (retainedCentroid K') = v * sqNorm u' / p' := by
    unfold retainedCentroid sqNorm
    rw [ite_eq_right_iff.mpr (fun h => absurd h hp'_pos.ne')]
    simp_rw [div_pow, ← Finset.sum_div, ← hp'_def]
    field_simp [hp'_pos.ne']; rfl
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / a) := by
    rw [Real.log_div (Real.exp_pos 1).ne' ha0.ne', Real.log_exp]
    linarith [Real.log_nonpos ha0.le ha_le1]
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / a) := by linarith
  have hu_bd : Real.sqrt (sqNorm u) ≤ C₂ * a * Real.sqrt (Real.log (Real.exp 1 / a)) := by
    have hBM_app := hBM (Kcᶜ.indicator (fun _ => (1 : ℝ)))
      (measurable_const.indicator hKcl.measurableSet.compl)
      (fun x _ => by by_cases h : x ∈ Kc <;> simp [h])
      (by
        rw [integral_indicator hKcl.measurableSet.compl, setIntegral_const, smul_eq_mul, mul_one,
          ← missingFrac_eq_cubeProb hKcl.measurableSet hKcsub, ← ha_eq]; exact ha0)
    have hb_eq : (∫ x, Kcᶜ.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 1))) = a := by
      rw [integral_indicator hKcl.measurableSet.compl, setIntegral_const, smul_eq_mul, mul_one,
        ← missingFrac_eq_cubeProb hKcl.measurableSet hKcsub, ← ha_eq]
    rw [hb_eq] at hBM_app
    have hu_eq : ∀ j : Fin (m + 1), (u j) ^ 2 =
        (∫ x, x j * Kcᶜ.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 1))) ^ 2 := by
      intro j
      have hint_j : Integrable (fun x : Space (m + 1) => x j) (cubeProb (m + 1)) := by
        unfold cubeProb
        exact ((continuous_apply j).continuousOn.integrableOn_compact
          (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
      have hadd : (∫ x, Kc.indicator (fun z => z j) x ∂(cubeProb (m + 1))) +
          (∫ x, Kcᶜ.indicator (fun z => z j) x ∂(cubeProb (m + 1))) = 0 := by
        rw [← integral_add (hint_j.indicator hKcl.measurableSet) (hint_j.indicator hKcl.measurableSet.compl)]
        have hfun : (fun x : Space (m + 1) => Kc.indicator (fun z => z j) x +
            Kcᶜ.indicator (fun z => z j) x) = fun x => x j := by
          ext x; by_cases hx : x ∈ Kc <;> simp [hx]
        rw [hfun, integral_coord_cubeProb]
      have hrew : (fun x : Space (m + 1) => x j * Kcᶜ.indicator (fun _ => (1 : ℝ)) x) =
          Kcᶜ.indicator (fun z => z j) := by
        ext x; by_cases hx : x ∈ Kc <;> simp [hx]
      have hneg : u j = -(∫ x, Kcᶜ.indicator (fun z => z j) x ∂(cubeProb (m + 1))) := by
        dsimp only [u]; linarith
      rw [hrew]
      change (u j) ^ 2 = (∫ x, Kcᶜ.indicator (fun z => z j) x ∂(cubeProb (m + 1))) ^ 2
      rw [hneg, neg_sq]
    have hsq : sqNorm u ≤ (C₂ * a * Real.sqrt (Real.log (Real.exp 1 / a))) ^ 2 := by
      unfold sqNorm; simp_rw [hu_eq]; exact hBM_app
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hsq⟩
  have hu'_bd : Real.sqrt (sqNorm u') ≤ 2 * C₂ * a * Real.sqrt (Real.log (Real.exp 1 / a)) := by
    have hu'_eq : ∀ j : Fin (m + 1), u' j =
        -(∫ y, y j * K'ᶜ.indicator (fun _ => (1 : ℝ)) y ∂(cubeProb (m + 1))) := by
      intro j
      have hint_j : Integrable (fun y : Space (m + 1) => y j) (cubeProb (m + 1)) := by
        unfold cubeProb
        exact ((continuous_apply j).continuousOn.integrableOn_compact
          (Witnesses.cube_symmBody (m + 1)).compact).smul_measure (by simp)
      have hadd : (∫ y, K'.indicator (fun z => z j) y ∂(cubeProb (m + 1))) +
          (∫ y, K'ᶜ.indicator (fun z => z j) y ∂(cubeProb (m + 1))) = 0 := by
        rw [← integral_add (hint_j.indicator hK'cl.measurableSet) (hint_j.indicator hK'cl.measurableSet.compl)]
        have hfun : (fun y : Space (m + 1) => K'.indicator (fun z => z j) y +
            K'ᶜ.indicator (fun z => z j) y) = fun y => y j := by
          ext y; by_cases hy : y ∈ K' <;> simp [hy]
        rw [hfun, integral_coord_cubeProb]
      have hrew : (fun y : Space (m + 1) => y j * K'ᶜ.indicator (fun _ => (1 : ℝ)) y) =
          K'ᶜ.indicator (fun z => z j) := by
        ext y; by_cases hy : y ∈ K' <;> simp [hy]
      rw [hrew]; dsimp only [u']; linarith
    by_cases ha'0 : a' = 0
    · have hnull : cubeProb (m + 1) K'ᶜ = 0 := by
        have hto : ((cubeProb (m + 1)) K'ᶜ).toReal = 0 := by
          change (cubeProb (m + 1)).real K'ᶜ = 0
          rw [← missingFrac_eq_cubeProb hK'cl.measurableSet hK'sub]; exact ha'0
        rw [ENNReal.toReal_eq_zero_iff] at hto
        exact hto.resolve_right (measure_ne_top _ _)
      have hu'0 : sqNorm u' = 0 := by
        unfold sqNorm; refine Finset.sum_eq_zero fun j _ => ?_
        rw [hu'_eq j]
        have h0 : (∫ y, y j * K'ᶜ.indicator (fun _ => (1 : ℝ)) y ∂(cubeProb (m + 1))) = 0 := by
          refine integral_eq_zero_of_ae ?_
          have hnot : ∀ᵐ y ∂(cubeProb (m + 1)), y ∉ K'ᶜ := by
            rw [ae_iff]
            exact measure_mono_null (fun y hy => by simpa only [mem_ofPred_eq, not_not] using hy) hnull
          filter_upwards [hnot] with y hy; simp [hy]
        rw [h0]; norm_num
      rw [hu'0, Real.sqrt_zero]; positivity
    · have ha'_pos : 0 < a' := lt_of_le_of_ne ha'_nn (Ne.symm ha'0)
      have hBM_app := hBM (K'ᶜ.indicator (fun _ => (1 : ℝ)))
        (measurable_const.indicator hK'cl.measurableSet.compl)
        (fun y _ => by by_cases h : y ∈ K' <;> simp [h])
        (by
          rw [integral_indicator hK'cl.measurableSet.compl, setIntegral_const, smul_eq_mul, mul_one,
            ← missingFrac_eq_cubeProb hK'cl.measurableSet hK'sub]; exact ha'_pos)
      have hb'_eq : (∫ y, K'ᶜ.indicator (fun _ => (1 : ℝ)) y ∂(cubeProb (m + 1))) = a' := by
        rw [integral_indicator hK'cl.measurableSet.compl, setIntegral_const, smul_eq_mul, mul_one,
          ← missingFrac_eq_cubeProb hK'cl.measurableSet hK'sub]
      rw [hb'_eq] at hBM_app
      have hlog'_nn : 0 ≤ Real.log (Real.exp 1 / a') := by
        rw [Real.log_div (Real.exp_pos 1).ne' ha'_pos.ne', Real.log_exp]
        linarith [Real.log_nonpos ha'_pos.le (by linarith : a' ≤ 1)]
      have hmono_a' : a' * Real.log (Real.exp 1 / a') ≤ 2 * a * Real.log (Real.exp 1 / a) := by
        calc a' * Real.log (Real.exp 1 / a')
            ≤ (2 * a) * Real.log (Real.exp 1 / (2 * a)) :=
              mul_log_div_mono ha'_pos ha'_le (by linarith)
          _ ≤ (2 * a) * Real.log (Real.exp 1 / a) :=
              mul_le_mul_of_nonneg_left
                (Real.log_le_log (div_pos (Real.exp_pos 1) (by linarith))
                  (div_le_div_of_nonneg_left (Real.exp_pos 1).le ha0 (by linarith)))
                (by linarith)
      have hsq' : sqNorm u' ≤ (2 * C₂ * a * Real.sqrt (Real.log (Real.exp 1 / a))) ^ 2 := by
        calc sqNorm u'
            = ∑ j : Fin (m + 1), (∫ y, y j * K'ᶜ.indicator (fun _ => (1 : ℝ)) y ∂(cubeProb (m + 1))) ^ 2 := by
              unfold sqNorm; refine Finset.sum_congr rfl fun j _ => by rw [hu'_eq j, neg_sq]
          _ ≤ (C₂ * a' * Real.sqrt (Real.log (Real.exp 1 / a'))) ^ 2 := hBM_app
          _ = C₂ ^ 2 * a' * (a' * Real.log (Real.exp 1 / a')) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hlog'_nn]; ring
          _ ≤ C₂ ^ 2 * (2 * a) * (2 * a * Real.log (Real.exp 1 / a)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left ha'_le (sq_nonneg C₂)) hmono_a'
                (mul_nonneg ha'_pos.le hlog'_nn) (by positivity)
          _ = (2 * C₂ * a * Real.sqrt (Real.log (Real.exp 1 / a))) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_nn]; ring
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, hsq'⟩
  have halg : p * sqNorm (retainedCentroid Kc) - v * p' * sqNorm (retainedCentroid K') =
      (sqNorm u - v ^ 2 * sqNorm u') / p + (v * sqNorm u' / (p * p')) * (v * p' - p) := by
    rw [hpm2, hpm'2]; field_simp [hp_pos.ne', hp'_pos.ne']; ring
  rw [halg]
  have hvp_diff : |v * p' - p| ≤ L := by
    have h1 : v * p' - p = v * (1 - a') - (1 - a) := by rw [hp_eq, hp'_eq]
    have h2 : v * p' - p = A - (1 - v) := by linarith [h1, ha_part]
    have hA_le_1v : A ≤ 1 - v := by
      have hB_vol : (cubeProb (m + 1)).real B = v := by
        have h1 : (cubeProb (m + 1)).real B = ∫ _x in B, (1 : ℝ) ∂(cubeProb (m + 1)) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [h1, integral_box_diagAffine_cubeProb c lam (fun i => (hlam i).1) hBsub, ← hv_def]
        simp
      calc A = (cubeProb (m + 1)).real (Bᶜ ∩ Kcᶜ) := hA_def
        _ ≤ (cubeProb (m + 1)).real Bᶜ := measureReal_mono inter_subset_left (measure_ne_top _ _)
        _ = 1 - v := by
            unfold Measure.real
            rw [prob_compl_eq_one_sub hBm, ENNReal.toReal_sub_of_le prob_le_one (by simp),
              ENNReal.toReal_one]
            exact congrArg (1 - ·) hB_vol
    rw [h2, abs_le]; constructor <;> linarith [hA_nn, hA_le_1v, h1_sub_v]
  have hdiff_u := centroid_diff_bound hKcl hKcsub c lam hlam
  dsimp only at hdiff_u
  rw [← hL_lam, ← hv_def] at hdiff_u
  have hsq_diff : |sqNorm u - v ^ 2 * sqNorm u'| ≤
      4 * L * (3 * C₂ * a * Real.sqrt (Real.log (Real.exp 1 / a))) := by
    have hrew : sqNorm u - v ^ 2 * sqNorm u' =
        ∑ j : Fin (m + 1), (u j - v * u' j) * (u j + v * u' j) := by
      unfold sqNorm; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcs : |∑ j : Fin (m + 1), (u j - v * u' j) * (u j + v * u' j)| ≤
        Real.sqrt (sqNorm (fun j => u j - v * u' j)) * Real.sqrt (sqNorm (fun j => u j + v * u' j)) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => u j - v * u' j) (fun j => u j + v * u' j)
      have hnn1 : 0 ≤ sqNorm (fun j => u j - v * u' j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ sqNorm (fun j => u j + v * u' j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.sqrt_mul hnn1, Real.le_sqrt (abs_nonneg _) (mul_nonneg hnn1 hnn2), sq_abs]
      exact h1
    have hsum_bd : Real.sqrt (sqNorm (fun j => u j + v * u' j)) ≤
        3 * C₂ * a * Real.sqrt (Real.log (Real.exp 1 / a)) := by
      have htri := sqrt_sqNorm_add_le u (fun j => v * u' j)
      have hv_sq : Real.sqrt (sqNorm (fun j => v * u' j)) = v * Real.sqrt (sqNorm u') := by
        have : sqNorm (fun j => v * u' j) = v ^ 2 * sqNorm u' := by
          unfold sqNorm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv_pos.le]
      rw [hv_sq] at htri
      nlinarith [htri, hu_bd, hu'_bd, hv_le1, Real.sqrt_nonneg (sqNorm u')]
    rw [hrew]
    exact le_trans hcs (mul_le_mul hdiff_u hsum_bd (Real.sqrt_nonneg _) (by linarith))
  have hL_A_sqrt : L * a ≤ 2 * A * Real.sqrt a := by
    calc L * a ≤ (2 * A / τ ^ 3) * a := mul_le_mul_of_nonneg_right hL_le_2A ha0.le
      _ = 2 * A * Real.sqrt a := by
          rw [hτ3_eq]
          have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
          field_simp [hsq_pos.ne']
          rw [Real.sq_sqrt ha0.le]
  have hsqrt_prod : Real.sqrt a * Real.sqrt (Real.log (Real.exp 1 / a)) =
      Real.sqrt (a * Real.log (Real.exp 1 / a)) :=
    (Real.sqrt_mul ha0.le _).symm
  have hterm1 : |(sqNorm u - v ^ 2 * sqNorm u') / p| ≤
      48 * C₂ * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := by
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    have h1 : |sqNorm u - v ^ 2 * sqNorm u'| ≤
        24 * C₂ * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := by
      calc |sqNorm u - v ^ 2 * sqNorm u'|
          ≤ 4 * L * (3 * C₂ * a * Real.sqrt (Real.log (Real.exp 1 / a))) := hsq_diff
        _ = 12 * C₂ * (L * a) * Real.sqrt (Real.log (Real.exp 1 / a)) := by ring
        _ ≤ 12 * C₂ * (2 * A * Real.sqrt a) * Real.sqrt (Real.log (Real.exp 1 / a)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_A_sqrt (by positivity))
              (Real.sqrt_nonneg _)
        _ = 24 * C₂ * A * (Real.sqrt a * Real.sqrt (Real.log (Real.exp 1 / a))) := by ring
        _ = 24 * C₂ * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := by rw [hsqrt_prod]
    have hnn : 0 ≤ 24 * C₂ * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := by positivity
    nlinarith [h1, hp_ge, hnn]
  have hterm2 : |(v * sqNorm u' / (p * p')) * (v * p' - p)| ≤
      32 * C₂ ^ 2 * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := by
    have hsq_u'_nn : 0 ≤ sqNorm u' := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_u' : sqNorm u' ≤ 4 * C₂ ^ 2 * a ^ 2 * Real.log (Real.exp 1 / a) := by
      have h1 : Real.sqrt (sqNorm u') ^ 2 ≤ (2 * C₂ * a * Real.sqrt (Real.log (Real.exp 1 / a))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hu'_bd 2
      rw [Real.sq_sqrt hsq_u'_nn, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_nn] at h1
      linarith
    have hlog_small : a * Real.log (Real.exp 1 / a) ≤ 1 := by
      have := mul_log_div_mono ha0 ha_le1 le_rfl
      simpa [Real.log_exp] using this
    have halog_sqrt : a * Real.sqrt (Real.log (Real.exp 1 / a)) ≤ 1 := by
      have h1 : Real.sqrt (Real.log (Real.exp 1 / a)) ≤ Real.log (Real.exp 1 / a) := by
        rw [Real.sqrt_le_left hlog_nn]; nlinarith [hlog_ge1]
      nlinarith [ha0, hlog_small]
    rw [abs_mul, abs_div, abs_of_nonneg (mul_nonneg hv_pos.le hsq_u'_nn),
      abs_of_pos (mul_pos hp_pos hp'_pos)]
    have hfrac : v * sqNorm u' / (p * p') ≤ 4 * sqNorm u' := by
      rw [div_le_iff₀ (mul_pos hp_pos hp'_pos)]
      have hnn : 0 ≤ sqNorm u' := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hpp' : (1 / 4 : ℝ) ≤ p * p' := by nlinarith [hp_ge, hp'_ge]
      nlinarith [hv_le1, hpp', hnn]
    calc (v * sqNorm u' / (p * p')) * |v * p' - p|
        ≤ (4 * sqNorm u') * L := mul_le_mul hfrac hvp_diff (abs_nonneg _) (by positivity)
      _ ≤ 4 * (4 * C₂ ^ 2 * a ^ 2 * Real.log (Real.exp 1 / a)) * L :=
          mul_le_mul_of_nonneg_right (by linarith) hL_nn
      _ = 16 * C₂ ^ 2 * (L * a) * (a * Real.log (Real.exp 1 / a)) := by ring
      _ ≤ 16 * C₂ ^ 2 * (2 * A * Real.sqrt a) * (a * Real.log (Real.exp 1 / a)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_A_sqrt (by positivity))
            (mul_nonneg ha0.le hlog_nn)
      _ = 32 * C₂ ^ 2 * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) *
            (a * Real.sqrt (Real.log (Real.exp 1 / a))) := by
          rw [← hsqrt_prod]
          have : Real.log (Real.exp 1 / a) =
              Real.sqrt (Real.log (Real.exp 1 / a)) * Real.sqrt (Real.log (Real.exp 1 / a)) :=
            (Real.mul_self_sqrt hlog_nn).symm
          conv_lhs => rw [this]
          ring
      _ ≤ 32 * C₂ ^ 2 * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) * 1 :=
          mul_le_mul_of_nonneg_left halog_sqrt (by positivity)
      _ = 32 * C₂ ^ 2 * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := mul_one _
  calc |(sqNorm u - v ^ 2 * sqNorm u') / p + (v * sqNorm u' / (p * p')) * (v * p' - p)|
      ≤ |(sqNorm u - v ^ 2 * sqNorm u') / p| + |(v * sqNorm u' / (p * p')) * (v * p' - p)| :=
        abs_add_le _ _
    _ ≤ 48 * C₂ * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) +
          32 * C₂ ^ 2 * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := add_le_add hterm1 hterm2
    _ = (48 * C₂ + 32 * C₂ ^ 2) * (A * Real.sqrt (a * Real.log (Real.exp 1 / a))) := by ring
    _ ≤ C * (A * Real.sqrt (a * Real.log (Real.exp 1 / a))) :=
        mul_le_mul_of_nonneg_right hC_cent (mul_nonneg hA_nn (Real.sqrt_nonneg _))
    _ = C * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := by ring

set_option maxHeartbeats 600000 in
/-- **Lemma 2.2 (§2 `lem:trim`, core strip trimming summary).**
There exist absolute constants `a₀ > 0` and `C > 0` such that for every `n ≥ 1` and every
convex `K ⊆ Q_n` with `0 < a := missingFrac K ≤ a₀`, setting `τ = a^(1/6)`:
there exists an inner convex set `K' ⊆ Q_n`, volume fraction `v ∈ (0, 1]`, strip missing mass
`A ≥ 0`, and total widened strip half-length `L ≥ 0` such that:
1. `L ≤ C * A / τ^3`, `1 - v ≤ L`, `a = A + v * missingFrac K'`,
2. `∀ i, ∀ᵐ t ∂(volume.restrict (Icc (-1) 1)), condMissingProb K' i t ≤ 2 * τ`,
3. `missingTrace K ≥ v * missingTrace K' + (2 - C * a^(1/8)) * A`,
4. `|volFrac K * sqNorm (retainedCentroid K) - v * volFrac K' * sqNorm (retainedCentroid K')| ≤ C * A * Real.sqrt (a * Real.log (Real.exp 1 / a))`. -/
theorem lem_trim_summary :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), Convex ℝ K → K ⊆ cube n →
        let a := missingFrac K
        0 < a → a ≤ a₀ →
        let τ := a ^ ((1 : ℝ) / 6)
        ∃ (K' : Set (Space n)) (v A L : ℝ),
          Convex ℝ K' ∧ K' ⊆ cube n ∧
          0 < v ∧ v ≤ 1 ∧ 0 ≤ A ∧ 0 ≤ L ∧
          L ≤ C * A / τ ^ 3 ∧
          1 - v ≤ L ∧
          a = A + v * missingFrac K' ∧
          (∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
            condMissingProb K' i t ≤ 2 * τ) ∧
          v * missingTrace K' + (2 - C * a ^ ((1 : ℝ) / 8)) * A ≤ missingTrace K ∧
          |volFrac K * sqNorm (retainedCentroid K) -
            v * volFrac K' * sqNorm (retainedCentroid K')| ≤
            C * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) := by
  obtain ⟨C₁, hC₁, hLC_thm⟩ := ScalarMarginals.cube_logConcave_trace_lower
  obtain ⟨C₂, hC₂, hBM_thm⟩ := ScalarMarginals.cube_bounded_first_moment
  let a₀ : ℝ := (1 / 2 : ℝ) ^ 48
  let C : ℝ := max 100 (100 + 64 * C₁ * C₂ ^ 2 + 64 * C₂ ^ 2 + 64 * C₂)
  have ha₀_pos : 0 < a₀ := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC_ge10 : 10 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨a₀, C, ha₀_pos, hC_pos, fun n hn K hKc hKsub => ?_⟩
  intro a ha0 ha1 τ
  -- Replace K by its closure Kc (closed, convex, subset of cube n, identical invariants)
  obtain ⟨hKcl, hKcc, hKcsub, hvol_eq, hmiss_eq, htr_eq, hcent_eq⟩ := closure_invariants hKc hKsub
  set Kc := closure K
  rw [hvol_eq, htr_eq, hcent_eq]
  have ha_eq : a = missingFrac Kc := hmiss_eq
  -- Handle n = 1 separately
  by_cases hn1 : n = 1
  · subst hn1
    dsimp only [a, τ] at ha0 ha1 ⊢
    rw [hmiss_eq] at ha0 ha1 ⊢
    exact lem_trim_summary_one (le_refl a₀) hC_ge10 Kc hKcc hKcl hKcsub ha0 ha1
  -- Main case: n = m + 1 with 1 ≤ m
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm1 : 1 ≤ m := by omega
  have := cubeProb_isProbabilityMeasure (m + 1)
  -- Basic powers & bounds for a and τ
  have ha_le1 : a ≤ 1 := ha1.trans (by norm_num [a₀])
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ha0 _
  have hτ_le : τ ≤ (1 / 2 : ℝ) ^ 8 := by
    calc τ = a ^ ((1 : ℝ) / 6) := rfl
      _ ≤ ((1 / 2 : ℝ) ^ 48) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow ha0.le ha1 (by norm_num)
      _ = (1 / 2 : ℝ) ^ 8 := by
          rw [show ((1 / 2 : ℝ) ^ 48) = ((1 / 2 : ℝ) ^ (48 : ℝ)) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num
  have hτ_small : 4 * τ ≤ 1 / 2 := by linarith [show ((1 / 2 : ℝ) ^ 8) = 1 / 256 by norm_num]
  have hτ3_eq : τ ^ 3 = Real.sqrt a := by
    rw [← Real.rpow_natCast τ 3]
    change (a ^ ((1 : ℝ) / 6)) ^ ((3 : ℕ) : ℝ) = Real.sqrt a
    rw [← Real.rpow_mul ha0.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hsqrt_le : Real.sqrt a ≤ (1 / 2 : ℝ) ^ 24 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc a ≤ (1 / 2 : ℝ) ^ 48 := ha1
      _ = ((1 / 2 : ℝ) ^ 24) ^ 2 := by norm_num
  have ha_div_τ2 : a ≤ (1 / 2 : ℝ) * τ ^ 2 := by
    have hτ2_eq : τ ^ 2 = a ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast τ 2]
      change (a ^ ((1 : ℝ) / 6)) ^ ((2 : ℕ) : ℝ) = a ^ ((1 : ℝ) / 3)
      rw [← Real.rpow_mul ha0.le]; congr 1; norm_num
    have h1 : a ^ ((2 : ℝ) / 3) ≤ 1 / 2 := by
      calc a ^ ((2 : ℝ) / 3) ≤ ((1 / 2 : ℝ) ^ 48) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow ha0.le ha1 (by norm_num)
        _ = (1 / 2 : ℝ) ^ 32 := by
            rw [show ((1 / 2 : ℝ) ^ 48) = ((1 / 2 : ℝ) ^ (48 : ℝ)) by norm_num,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            norm_num
        _ ≤ 1 / 2 := by norm_num
    have hmul : a = a ^ ((2 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add ha0]; norm_num
    calc a = a ^ ((2 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) := hmul
      _ ≤ (1 / 2 : ℝ) * a ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos ha0 _).le
      _ = (1 / 2 : ℝ) * τ ^ 2 := by rw [hτ2_eq]
  have hsqrt_le_a18 : Real.sqrt a ≤ a ^ ((1 : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge ha0 ha_le1 (by norm_num)
  -- Step 1: Good intervals G i = {t ∈ [-1, 1] | condMissingProb Kc i t ≤ τ}
  let G : Fin (m + 1) → Set ℝ := fun i => {t ∈ Icc (-1 : ℝ) 1 | condMissingProb Kc i t ≤ τ}
  have hG_conv : ∀ i, Convex ℝ (G i) := by
    intro i t₁ ht₁ t₂ ht₂ r s hr hs hrs
    refine ⟨convex_Icc (-1 : ℝ) 1 ht₁.1 ht₂.1 hr hs hrs, ?_⟩
    by_cases hr0 : r = 0
    · have hs1 : s = 1 := by linarith
      subst hr0; subst hs1; simpa using ht₂.2
    by_cases hs0 : s = 0
    · have hr1 : r = 1 := by linarith
      subst hs0; subst hr1; simpa using ht₁.2
    have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hs_lt1 : s < 1 := by linarith
    have hr_eq : r = 1 - s := by linarith
    have hlc := retainedSlice_logConcave hKcl.measurableSet hKcc hKcsub i t₁ t₂ s hs_pos hs_lt1
    have h1τ : 0 < 1 - τ := by linarith
    have hlb : 1 - τ ≤ (1 - condMissingProb Kc i t₁) ^ (1 - s) * (1 - condMissingProb Kc i t₂) ^ s := by
      calc 1 - τ = (1 - τ) ^ (1 - s) * (1 - τ) ^ s := by
            rw [← Real.rpow_add h1τ, show (1 - s) + s = 1 by ring, Real.rpow_one]
        _ ≤ (1 - condMissingProb Kc i t₁) ^ (1 - s) * (1 - condMissingProb Kc i t₂) ^ s :=
            mul_le_mul (Real.rpow_le_rpow h1τ.le (by linarith [ht₁.2]) (by linarith))
              (Real.rpow_le_rpow h1τ.le (by linarith [ht₂.2]) hs_pos.le)
              (Real.rpow_nonneg h1τ.le _) (Real.rpow_nonneg (by linarith [ht₁.2]) _)
    have hcomb : r • t₁ + s • t₂ = (1 - s) * t₁ + s * t₂ := by
      simp only [smul_eq_mul, hr_eq]
    rw [hcomb]; linarith
  have hG_ne : ∀ i, (G i).Nonempty := by
    intro i; by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
    have hall : ∀ t ∈ Icc (-1 : ℝ) 1, τ ≤ condMissingProb Kc i t := by
      intro t ht; by_contra hlt; push Not at hlt
      have : t ∈ G i := ⟨ht, hlt.le⟩
      rw [hne] at this; exact this
    have hint_r : IntegrableOn (condMissingProb Kc i) (Icc (-1 : ℝ) 1) volume := by
      have : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
        ⟨by simp⟩
      refine Integrable.of_bound
        (measurable_condMissingProb hKcl.measurableSet hKcsub i).aestronglyMeasurable 1 ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (condMissingProb_bounds hKcsub i t).1]
      exact (condMissingProb_bounds hKcsub i t).2
    have h1 : (cubeProb (m + 1)).real ({x ∈ cube (m + 1) | x i ∈ Icc (-1 : ℝ) 1} \ Kc) = a := by
      have heq : {x ∈ cube (m + 1) | x i ∈ Icc (-1 : ℝ) 1} \ Kc = cube (m + 1) \ Kc := by
        ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, and_congr_left_iff, and_iff_left_iff_imp]
        intro _ hx; exact (Witnesses.cube_eq_pi (m + 1) ▸ hx) i (mem_univ i)
      rw [heq, ha_eq, missingFrac_eq_cubeProb hKcl.measurableSet hKcsub, cubeProb_real_inter_cube,
        cubeProb_real_inter_cube]
      congr 2; ext x; simp [and_comm]
    have h2 := integral_condMissingProb_on hKcl.measurableSet hKcsub i measurableSet_Icc Subset.rfl
    have h3 : (∫ _t in Icc (-1 : ℝ) 1, τ) ≤ ∫ t in Icc (-1 : ℝ) 1, condMissingProb Kc i t :=
      setIntegral_mono_on (integrableOn_const (hs := by simp)) hint_r measurableSet_Icc hall
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc] at h3
    norm_num at h3
    have hτ_gt_a : a < τ := by
      have : a ≤ (1 / 2 : ℝ) * τ ^ 2 := ha_div_τ2
      nlinarith [hτ0, hτ_small]
    linarith
  let α : Fin (m + 1) → ℝ := fun i => sInf (G i)
  let β : Fin (m + 1) → ℝ := fun i => sSup (G i)
  have hG_ba : ∀ i, BddAbove (G i) := fun i => ⟨1, fun _ ht => ht.1.2⟩
  have hG_bb : ∀ i, BddBelow (G i) := fun i => ⟨-1, fun _ ht => ht.1.1⟩
  have hαβ : ∀ i, -1 ≤ α i ∧ α i ≤ β i ∧ β i ≤ 1 := fun i => by
    obtain ⟨t, ht⟩ := hG_ne i
    exact ⟨le_csInf (hG_ne i) fun _ hs => hs.1.1,
      (csInf_le (hG_bb i) ht).trans (le_csSup (hG_ba i) ht),
      csSup_le (hG_ne i) fun _ hs => hs.1.2⟩
  have hIoo_G : ∀ i, Ioo (α i) (β i) ⊆ G i := by
    intro i t ht
    obtain ⟨u, huG, hut⟩ := exists_lt_of_csInf_lt (hG_ne i) ht.1
    obtain ⟨w, hwG, htw⟩ := exists_lt_of_lt_csSup (hG_ne i) ht.2
    have huw : 0 < w - u := by linarith
    set θ := (t - u) / (w - u)
    have hcomb : (1 - θ) • u + θ • w = t := by simp only [smul_eq_mul, θ]; field_simp [huw.ne']; ring
    rw [← hcomb]
    exact hG_conv i huG hwG (by have : θ ≤ 1 := (div_le_one huw).mpr (by linarith); linarith)
      (div_nonneg (by linarith) huw.le) (by ring)
  have hr_lb : ∀ i : Fin (m + 1),
      (∀ t ∈ Ico (-1 : ℝ) (α i), τ ≤ condMissingProb Kc i t) ∧
      (∀ t ∈ Ioc (β i) 1, τ ≤ condMissingProb Kc i t) := by
    intro i; constructor
    · intro t ht; by_contra hlt; push Not at hlt
      have htG : t ∈ G i := ⟨⟨ht.1, by linarith [ht.2, (hαβ i).2.1, (hαβ i).2.2]⟩, hlt.le⟩
      linarith [csInf_le (hG_bb i) htG, ht.2]
    · intro t ht; by_contra hlt; push Not at hlt
      have htG : t ∈ G i := ⟨⟨by linarith [ht.1, (hαβ i).1, (hαβ i).2.1], ht.2⟩, hlt.le⟩
      linarith [le_csSup (hG_ba i) htG, ht.1]
  -- Step 2: Unwidened total half-length l0 and first counting bound l0 ≤ 2 * a / τ^2
  set l0 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ((α i + 1) + (1 - β i)) with hl0_def
  have hl0_nn : 0 ≤ l0 := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => by linarith [(hαβ i).1, (hαβ i).2.2])
  have hcount_a := counting_bound hKcl hKcsub hτ0 α β hαβ hr_lb hKcl.measurableSet.compl
    (fun i x hx => hx.2)
  dsimp only at hcount_a
  rw [← hl0_def, ← missingFrac_eq_cubeProb hKcl.measurableSet hKcsub, ← ha_eq] at hcount_a
  have hl0_le_a : l0 ≤ 2 * a / τ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hτ0 2)]
    by_cases hl0_0 : l0 = 0
    · rw [hl0_0, zero_mul]; linarith
    have hl0_pos : 0 < l0 := lt_of_le_of_ne hl0_nn (Ne.symm hl0_0)
    have h1 : (τ ^ 2 - a) * l0 ^ 2 ≤ a * l0 := by linarith [hcount_a]
    have h2 : (τ ^ 2 / 2) * l0 ^ 2 ≤ a * l0 := by nlinarith [ha_div_τ2, sq_nonneg l0]
    have h3 : (τ ^ 2 / 2) * l0 ≤ a := le_of_mul_le_mul_right (by linarith) hl0_pos
    linarith
  -- Step 3: Widened strips ℓ_i^±, inner box B, affine map Tinv, K', v, A, L
  let ℓm : Fin (m + 1) → ℝ := fun i => (α i + 1) / τ
  let ℓp : Fin (m + 1) → ℝ := fun i => (1 - β i) / τ
  have hℓm_nn : ∀ i, 0 ≤ ℓm i := fun i => div_nonneg (by linarith [(hαβ i).1]) hτ0.le
  have hℓp_nn : ∀ i, 0 ≤ ℓp i := fun i => div_nonneg (by linarith [(hαβ i).2.2]) hτ0.le
  set L : ℝ := (1 / 2 : ℝ) * ∑ i : Fin (m + 1), (ℓm i + ℓp i) with hL_def
  have hL_eq : L = l0 / τ := by
    dsimp only [L, l0, ℓm, ℓp]
    have hsum : (∑ i : Fin (m + 1), ((α i + 1) / τ + (1 - β i) / τ)) =
        (∑ i : Fin (m + 1), ((α i + 1) + (1 - β i))) / τ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]; ring
  have hL_nn : 0 ≤ L := by rw [hL_eq]; exact div_nonneg hl0_nn hτ0.le
  have hL_le_2sqrt : L ≤ 2 * Real.sqrt a := by
    rw [hL_eq, div_le_iff₀ hτ0]
    calc l0 ≤ 2 * a / τ ^ 2 := hl0_le_a
      _ = 2 * Real.sqrt a * τ := by
          have hτ2_ne : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ0.ne'
          rw [div_eq_iff hτ2_ne]
          have : 2 * Real.sqrt a * τ * τ ^ 2 = 2 * Real.sqrt a * τ ^ 3 := by ring
          rw [this, hτ3_eq, mul_assoc, Real.mul_self_sqrt ha0.le]
  have hL_small : L ≤ 1 / 1000 := by
    calc L ≤ 2 * Real.sqrt a := hL_le_2sqrt
      _ ≤ 2 * (1 / 2 : ℝ) ^ 24 := by linarith [hsqrt_le]
      _ ≤ 1 / 1000 := by norm_num
  have hℓ_sum_le : ∀ i : Fin (m + 1), ℓm i + ℓp i ≤ 2 * L := fun i => by
    have h1 : ℓm i + ℓp i ≤ ∑ j : Fin (m + 1), (ℓm j + ℓp j) :=
      Finset.single_le_sum (fun j _ => add_nonneg (hℓm_nn j) (hℓp_nn j)) (Finset.mem_univ i)
    linarith [hL_def]
  let c : Fin (m + 1) → ℝ := fun i => (ℓm i - ℓp i) / 2
  let lam : Fin (m + 1) → ℝ := fun i => 1 - (ℓm i + ℓp i) / 2
  have hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1 ∧ |c i| ≤ 1 - lam i := fun i => by
    have h1 := hℓ_sum_le i
    have h2 := hℓm_nn i; have h3 := hℓp_nn i
    refine ⟨by dsimp only [lam]; linarith, by dsimp only [lam]; linarith, ?_⟩
    dsimp only [c, lam]; rw [abs_le]; constructor <;> linarith
  have hL_lam : L = ∑ i : Fin (m + 1), (1 - lam i) := by
    dsimp only [L, lam]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  let B : Set (Space (m + 1)) := Set.univ.pi (fun i => Icc (c i - lam i) (c i + lam i))
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hB_end : ∀ i, c i - lam i = -1 + ℓm i ∧ c i + lam i = 1 - ℓp i := fun i => by
    dsimp only [c, lam]; constructor <;> ring
  have hBsub : B ⊆ cube (m + 1) := by
    intro x hx; rw [Witnesses.cube_eq_pi]; intro i _
    have hi := hx i (mem_univ i)
    have hci := abs_le.mp (hlam i).2.2
    exact ⟨by linarith [hi.1, hci.1], by linarith [hi.2, hci.2]⟩
  let Tinv := diagAffineEquiv c lam (fun i => (hlam i).1)
  let K' : Set (Space (m + 1)) := {y ∈ cube (m + 1) | Tinv y ∈ Kc}
  have hK'sub : K' ⊆ cube (m + 1) := fun _ hy => hy.1
  have hK'cl : IsClosed K' :=
    (Witnesses.cube_symmBody (m + 1)).compact.isClosed.inter
      (hKcl.preimage (by
        change Continuous (fun (y : Space (m + 1)) (i : Fin (m + 1)) => c i + lam i * y i); fun_prop))
  have hK'c : Convex ℝ K' := by
    intro y hy z hz r s hr hs hrs
    refine ⟨(Witnesses.cube_symmBody (m + 1)).convex hy.1 hz.1 hr hs hrs, ?_⟩
    have haff : Tinv (r • y + s • z) = r • Tinv y + s • Tinv z := by
      ext i; simp only [Tinv, diagAffineEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (c i) * hrs.symm
    rw [haff]; exact hKcc hy.2 hz.2 hr hs hrs
  set v : ℝ := ∏ i : Fin (m + 1), lam i with hv_def
  have hv_pos : 0 < v := Finset.prod_pos fun i _ => (hlam i).1
  have hv_le1 : v ≤ 1 :=
    prod_le_one_of_nonneg Finset.univ lam (fun i _ => (hlam i).1.le) (fun i _ => (hlam i).2.1)
  have h1_sub_v : 1 - v ≤ L := by
    have h := one_sub_sum_le_prod Finset.univ (fun i => 1 - lam i)
      fun i _ => ⟨by linarith [(hlam i).2.1], by linarith [(hlam i).1]⟩
    have hprod_eq : (∏ i : Fin (m + 1), (1 - (1 - lam i))) = v := by
      rw [hv_def]; refine Finset.prod_congr rfl fun i _ => by ring
    rw [hprod_eq, ← hL_lam] at h; linarith
  have hv_ge_half : (1 / 2 : ℝ) ≤ v := by linarith
  set A : ℝ := (cubeProb (m + 1)).real (Bᶜ ∩ Kcᶜ) with hA_def
  have hA_nn : 0 ≤ A := measureReal_nonneg
  -- Second counting bound with M = Bᶜ ∩ Kcᶜ gives L ≤ 2 * A / τ^3
  have hcount_A := counting_bound hKcl hKcsub hτ0 α β hαβ hr_lb (hBm.compl.inter hKcl.measurableSet.compl)
    (fun i x hx => by
      refine ⟨?_, hx.2⟩
      intro hxB
      have hxi := hxB i (mem_univ i)
      dsimp only at hxi
      rw [(hB_end i).1, (hB_end i).2] at hxi
      have hτ1 : τ < 1 := by linarith
      rcases hx.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hα_gt : -1 < α i := lt_of_le_of_lt h1 h2
        have : α i + 1 < ℓm i := by
          dsimp only [ℓm]; rw [lt_div_iff₀ hτ0]; nlinarith
        linarith [hxi.1]
      · have hβ_lt : β i < 1 := lt_of_lt_of_le h1 h2
        have : 1 - β i < ℓp i := by
          dsimp only [ℓp]; rw [lt_div_iff₀ hτ0]; nlinarith
        linarith [hxi.2])
  have hl0_le1 : l0 ≤ 1 := by
    have : l0 = L * τ := by rw [hL_eq]; field_simp [hτ0.ne']
    nlinarith [hL_small, hτ_small, hL_nn, hτ0]
  dsimp only at hcount_A
  rw [← hl0_def, ← hA_def] at hcount_A
  have hL_le_2A : L ≤ 2 * A / τ ^ 3 := by
    have hl0_le_2A : l0 ≤ 2 * A / τ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hτ0 2)]
      by_cases hl0_0 : l0 = 0
      · rw [hl0_0, zero_mul]; linarith
      have hl0_pos : 0 < l0 := lt_of_le_of_ne hl0_nn (Ne.symm hl0_0)
      have h1 : τ ^ 2 * l0 ^ 2 ≤ A * (2 * l0) := by
        calc τ ^ 2 * l0 ^ 2 ≤ A * (l0 + l0 ^ 2) := hcount_A
          _ ≤ A * (2 * l0) := mul_le_mul_of_nonneg_left (by nlinarith) hA_nn
      exact le_of_mul_le_mul_right (by linarith) hl0_pos
    rw [hL_eq, div_le_iff₀ hτ0]
    calc l0 ≤ 2 * A / τ ^ 2 := hl0_le_2A
      _ = 2 * A / τ ^ 3 * τ := by field_simp [hτ0.ne']
  -- Partition identity a = A + v * missingFrac K'
  have ha_part : a = A + v * missingFrac K' := by
    rw [ha_eq, missingFrac_eq_cubeProb hKcl.measurableSet hKcsub,
      missingFrac_eq_cubeProb hK'cl.measurableSet hK'sub]
    have hsplit : (cubeProb (m + 1)).real Kcᶜ =
        (cubeProb (m + 1)).real (Bᶜ ∩ Kcᶜ) + (cubeProb (m + 1)).real (B ∩ Kcᶜ) := by
      have hunion : Kcᶜ = (Bᶜ ∩ Kcᶜ) ∪ (B ∩ Kcᶜ) := by ext x; by_cases hx : x ∈ B <;> simp [hx]
      have hdisj : Disjoint (Bᶜ ∩ Kcᶜ) (B ∩ Kcᶜ) :=
        Set.disjoint_left.mpr fun x h1 h2 => h1.1 h2.1
      conv_lhs => rw [hunion]
      rw [measureReal_union hdisj (hBm.inter hKcl.measurableSet.compl)]
    have hB_miss : (cubeProb (m + 1)).real (B ∩ Kcᶜ) = v * (cubeProb (m + 1)).real K'ᶜ := by
      have h1 : (cubeProb (m + 1)).real (B ∩ Kcᶜ) =
          ∫ x in B, Kcᶜ.indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 1)) := by
        rw [integral_indicator hKcl.measurableSet.compl, Measure.restrict_restrict hKcl.measurableSet.compl,
          setIntegral_const, smul_eq_mul, mul_one]
        congr 1; ext x; simp [and_comm]
      rw [h1, integral_box_diagAffine_cubeProb c lam (fun i => (hlam i).1) hBsub]
      congr 1
      have hae : (fun y => Kcᶜ.indicator (fun _ => (1 : ℝ)) (Tinv y)) =ᵐ[cubeProb (m + 1)]
          K'ᶜ.indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [ae_cubeProb_mem (m + 1)] with y hy
        by_cases hTy : Tinv y ∈ Kc
        · have hyK' : y ∈ K' := ⟨hy, hTy⟩
          simp [hTy, hyK']
        · have hyK' : y ∉ K' := fun h => hTy h.2
          simp [hTy, hyK']
      rw [integral_congr_ae hae, integral_indicator hK'cl.measurableSet.compl, setIntegral_const,
        smul_eq_mul, mul_one]
    rw [hsplit, hB_miss]
  -- Slice bound via `lem_trim_slice_bound`
  have hslice_bound : ∀ i : Fin (m + 1), ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      condMissingProb K' i t ≤ 2 * τ :=
    lem_trim_slice_bound hKcl hKcsub hτ0 hτ_small α β ℓm ℓp c lam hαβ
      (fun _ => rfl) (fun _ => rfl) hlam hB_end (fun i t ht => (hIoo_G i ht).2)
      (by rwa [← hv_def])
  -- Trace bound via `lem_trim_trace_bound`
  have hC_tr : 72 + 64 * C₁ * C₂ ^ 2 ≤ C := by
    have h1 : 100 + 64 * C₁ * C₂ ^ 2 + 64 * C₂ ^ 2 + 64 * C₂ ≤ C := le_max_right _ _
    nlinarith [sq_nonneg C₂, hC₂]
  have htrace_final : v * missingTrace K' + (2 - C * a ^ ((1 : ℝ) / 8)) * A ≤ missingTrace Kc :=
    lem_trim_trace_bound hm1 hC₁ hC₂ hC_tr (hLC_thm m hm1) (hBM_thm m hm1)
      hKcl hKcc hKcsub ha0 hτ0 hτ_small rfl hτ3_eq hsqrt_le_a18
      hL_nn hL_small hL_le_2sqrt hL_le_2A hA_nn
      α β ℓm ℓp c lam hαβ (fun _ => rfl) (fun _ => rfl) hℓm_nn hℓp_nn hℓ_sum_le
      hlam hL_lam hB_end (fun i t ht => (hIoo_G i ht).2) hv_def hv_ge_half hA_def ha_part
  -- Centroid difference bound via `lem_trim_centroid_bound`
  have hC_cent : 48 * C₂ + 32 * C₂ ^ 2 ≤ C := by
    have h1 : 100 + 64 * C₁ * C₂ ^ 2 + 64 * C₂ ^ 2 + 64 * C₂ ≤ C := le_max_right _ _
    nlinarith [hC₁, hC₂, sq_nonneg C₂]
  have hcent_final :
      |volFrac Kc * sqNorm (retainedCentroid Kc) -
        v * volFrac K' * sqNorm (retainedCentroid K')| ≤
        C * A * Real.sqrt (a * Real.log (Real.exp 1 / a)) :=
    lem_trim_centroid_bound hC₂ hC_cent (hBM_thm (m + 1) (by omega))
      hKcl hKcsub ha0 (ha1.trans (by norm_num [a₀])) ha_eq hτ3_eq
      hL_nn hL_le_2A hA_nn c lam hlam hL_lam hv_def hv_le1 h1_sub_v hv_ge_half hA_def ha_part
  -- Return witness (K', v, A, L)
  refine ⟨K', v, A, L, hK'c, hK'sub, hv_pos, hv_le1, hA_nn, hL_nn, ?_, h1_sub_v, ha_part,
    hslice_bound, htrace_final, hcent_final⟩
  calc L ≤ 2 * A / τ ^ 3 := hL_le_2A
    _ ≤ C * A / τ ^ 3 := div_le_div_of_nonneg_right (by nlinarith [hC_ge10, hA_nn]) (pow_nonneg hτ0.le 3)

end CubeTV.Proofs.FaceStrips
