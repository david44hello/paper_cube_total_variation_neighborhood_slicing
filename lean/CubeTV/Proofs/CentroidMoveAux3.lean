-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.FaceStrips
public import CubeTV.Inputs.Published
public import CubeTV.Proofs.CentroidMoveAux
public import CubeTV.Proofs.CentroidMoveAux2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeTV.Proofs.FaceStrips
open scoped ENNReal Topology
namespace CubeTV.Proofs.CentroidMove

/-! ### Module 6b: Quantile Segments, 2D Mollification, and Interior Curvature Bound -/

lemma integral_ibp_tail {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc a b)) :
    (∫ t in a..b, ∫ u in t..b, h u) = (∫ u in a..b, (u - a) * h u) ∧
    (∫ t in a..b, ∫ u in a..t, h u) = ∫ u in a..b, (b - u) * h u := by
  let he : ℝ → ℝ := fun u => h (max a (min b u))
  have hhe : Continuous he := hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun u => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have heq_ab : ∀ u ∈ Icc a b, he u = h u := fun u hu => by simp [he, min_eq_right hu.2, max_eq_right hu.1]
  have h1 : (∫ t in a..b, ∫ u in t..b, he u) = ∫ u in a..b, (u - a) * he u := by
    let G : ℝ → ℝ := fun t => ∫ u in t..b, he u
    have hGd : ∀ t, HasDerivAt G (-he t) t := fun t => by
      have hr : G = fun r => -(∫ u in b..r, he u) := by ext r; rw [intervalIntegral.integral_symm, neg_neg]
      rw [hr]; exact (intervalIntegral.integral_hasDerivAt_right (hhe.intervalIntegrable b t)
        hhe.stronglyMeasurable.stronglyMeasurableAtFilter hhe.continuousAt).neg
    have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hGd t).continuousAt
    have hF : ∀ t, HasDerivAt (fun r => (r - a) * G r) (G t - (t - a) * he t) t := fun t => by
      have h0 : HasDerivAt (fun r : ℝ => r - a) 1 t := by
        have := (hasDerivAt_id t).sub (hasDerivAt_const t a); rwa [sub_zero] at this
      convert h0.mul (hGd t) using 1; ring
    have hmul_c : Continuous (fun t => (t - a) * he t) := (continuous_id.sub continuous_const).mul hhe
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => (r - a) * G r)
      (f' := fun t => G t - (t - a) * he t) (fun t _ => hF t)
      ((hGc.sub hmul_c).intervalIntegrable a b)
    have hz : (b - a) * G b - (a - a) * G a = 0 := by simp [G]
    rw [hz, intervalIntegral.integral_sub (hGc.intervalIntegrable a b) (hmul_c.intervalIntegrable a b)] at hftc
    linarith
  have h2 : (∫ t in a..b, ∫ u in a..t, he u) = ∫ u in a..b, (b - u) * he u := by
    let G : ℝ → ℝ := fun t => ∫ u in a..t, he u
    have hGd : ∀ t, HasDerivAt G (he t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hhe.intervalIntegrable a t)
        hhe.stronglyMeasurable.stronglyMeasurableAtFilter hhe.continuousAt
    have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hGd t).continuousAt
    have hF : ∀ t, HasDerivAt (fun r => (b - r) * G r) ((b - t) * he t - G t) t := fun t => by
      have h0 : HasDerivAt (fun r : ℝ => b - r) (-1) t := by
        have := (hasDerivAt_const t b).sub (hasDerivAt_id t); rwa [zero_sub] at this
      convert h0.mul (hGd t) using 1; ring
    have hmul_c : Continuous (fun t => (b - t) * he t) := (continuous_const.sub continuous_id).mul hhe
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => (b - r) * G r)
      (f' := fun t => (b - t) * he t - G t) (fun t _ => hF t)
      ((hmul_c.sub hGc).intervalIntegrable a b)
    have hz : (b - b) * G b - (b - a) * G a = 0 := by simp [G]
    rw [hz, intervalIntegral.integral_sub (hmul_c.intervalIntegrable a b) (hGc.intervalIntegrable a b)] at hftc
    linarith
  constructor
  · have hl : (∫ t in a..b, ∫ u in t..b, h u) = ∫ t in a..b, ∫ u in t..b, he u :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hab] at ht
        exact intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le ht.2] at hu; exact (heq_ab u ⟨ht.1.trans hu.1, hu.2⟩).symm
    have hr : (∫ u in a..b, (u - a) * he u) = ∫ u in a..b, (u - a) * h u :=
      intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le hab] at hu; rw [heq_ab u hu]
    rw [hl, h1, hr]
  · have hl : (∫ t in a..b, ∫ u in a..t, h u) = ∫ t in a..b, ∫ u in a..t, he u :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hab] at ht
        exact intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le ht.1] at hu; exact (heq_ab u ⟨hu.1, hu.2.trans ht.2⟩).symm
    have hr : (∫ u in a..b, (b - u) * he u) = ∫ u in a..b, (b - u) * h u :=
      intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le hab] at hu; rw [heq_ab u hu]
    rw [hl, h2, hr]

lemma slice_centroid_eq_pairRetained {d : ℕ} {K : Set (Space (d + 2))}
    (hKcl : IsClosed K) (hsub : K ⊆ cube (d + 2)) (i : Fin (d + 2)) (j : Fin (d + 1))
    {x : ℝ} (hpos : 0 < volFrac (sliceInCube K i x)) :
    (∫ y in (-1 : ℝ)..1, y * (pairRetained K i j x y / (2 * volFrac (sliceInCube K i x)))) =
      retainedCentroid (sliceInCube K i x) j := by
  have hSm : MeasurableSet (sliceInCube K i x) := (sliceInCube_isClosed hKcl i x).measurableSet
  have hSsub : sliceInCube K i x ⊆ cube (d + 1) := sliceInCube_subset_cube hsub i x
  have h1 := congrFun (sliceTestVec_id_eq_retainedCentroid hSm hSsub) j
  rw [← h1, sliceTestVec_eq_cubeProb hSm hSsub id j]
  simp only [id_eq]
  have hI : Integrable ((sliceInCube K i x).indicator (fun z : Space (d + 1) => z j)) (cubeProb (d + 1)) := by
    have := cubeProb_isProbabilityMeasure (d + 1)
    exact Integrable.of_bound ((continuous_apply j).measurable.indicator hSm).aestronglyMeasurable 1
      (ae_cubeProb_mem (d + 1) |>.mono fun z hz => by
        by_cases h : z ∈ sliceInCube K i x
        · rw [indicator_of_mem h, Real.norm_eq_abs]; exact abs_le.mpr ((Witnesses.cube_eq_pi (d + 1) ▸ hz) j (mem_univ j))
        · simp [h])
  rw [cubeProb_fubini_slice j _ hI]
  have hinner : ∀ y : ℝ,
      (∫ z, (sliceInCube K i x).indicator (fun w : Space (d + 1) => w j) (Fin.insertNth (α := fun _ => ℝ) j y z)
        ∂(cubeProb d)) = y * pairRetained K i j x y := by
    intro y
    have hfun : (fun z : Space d => (sliceInCube K i x).indicator (fun w : Space (d + 1) => w j)
        (Fin.insertNth (α := fun _ => ℝ) j y z)) =
        fun z => y * (slice2 K i j x y).indicator (fun _ => (1 : ℝ)) z := by
      ext z; by_cases h : z ∈ slice2 K i j x y
      · have h' : Fin.insertNth (α := fun _ => ℝ) j y z ∈ sliceInCube K i x := h
        rw [indicator_of_mem h, indicator_of_mem h', Fin.insertNth_apply_same, mul_one]
      · have h' : Fin.insertNth (α := fun _ => ℝ) j y z ∉ sliceInCube K i x := h
        rw [indicator_of_notMem h, indicator_of_notMem h', mul_zero]
    rw [hfun, integral_const_mul]
    have hsm2 : MeasurableSet (slice2 K i j x y) := (sliceInCube_isClosed (sliceInCube_isClosed hKcl i x) j y).measurableSet
    rw [integral_indicator hsm2, setIntegral_const, smul_eq_mul, mul_one]
    congr 1; unfold Measure.real cubeProb pairRetained volFrac vol; dsimp only [slice2]
    rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody d).compact.isClosed.measurableSet,
      inter_eq_left.mpr (sliceInCube_subset_cube hSsub j y), smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]; rfl
  simp_rw [hinner, integral_unifInterval_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_; field_simp [hpos.ne']

set_option maxHeartbeats 800000 in
lemma quantile_pair_segment_estimates (hG : Inputs.Goel278G) {d : ℕ}
    {K : Set (Space (d + 2))} (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hsub : K ⊆ cube (d + 2))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t))
    (i : Fin (d + 2)) (j : Fin (d + 1)) :
    let k := i.succAbove j
    let f : ℝ → ℝ → ℝ := pairRetained K i j
    let V : ℝ × ℝ → ℝ := fun p => -Real.log (f p.1 p.2)
    let Δ_i := ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K i t))) ∂Inputs.unifInterval
    ∃ Qp Qp' Qm Qm' : ℝ → ℝ,
      (∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8),
        Qp s ∈ Icc (-(13 / 16 : ℝ)) (13 / 16) ∧ Qm s ∈ Icc (-(13 / 16 : ℝ)) (13 / 16) ∧
        (3 / 2 : ℝ) ≤ Qp' s ∧ Qp' s ≤ 3 ∧ (3 / 2 : ℝ) ≤ Qm' s ∧ Qm' s ≤ 3 ∧
        HasDerivAt Qp (Qp' s) s ∧ HasDerivAt Qm (Qm' s) s ∧
        |Qp s - Qm s| ≤ 6 * |covY K i k| + 300 * Real.sqrt Δ_i) ∧
      ContinuousOn Qp' (Icc (1 / 8 : ℝ) (7 / 8)) ∧ ContinuousOn Qm' (Icc (1 / 8 : ℝ) (7 / 8)) ∧
      (∀ x ∈ Icc (-(2 / 3 : ℝ)) (2 / 3),
        ((2 / 3 - x) / (4 / 3)) * Qm (1 / 8) + ((x + 2 / 3) / (4 / 3)) * Qp (1 / 8) ≤ -(9 / 16) ∧
        (9 / 16 : ℝ) ≤ ((2 / 3 - x) / (4 / 3)) * Qm (7 / 8) + ((x + 2 / 3) / (4 / 3)) * Qp (7 / 8)) ∧
      (∫ s in (1 / 8 : ℝ)..(7 / 8),
        ((V (2 / 3, Qp s) + V (-(2 / 3), Qm s)) / 2 - V (0, (Qp s + Qm s) / 2))) ≤ 30 * Δ_i := by
  dsimp only
  have := unifInterval_isProbabilityMeasure
  have hKm : MeasurableSet K := hKcl.measurableSet
  let k := i.succAbove j
  let f : ℝ → ℝ → ℝ := pairRetained K i j
  let V : ℝ × ℝ → ℝ := fun p => -Real.log (f p.1 p.2)
  let Vi : ℝ → ℝ := fun t => -Real.log (volFrac (sliceInCube K i t))
  set Δ_i := ∫ t, (3 * t ^ 2 - 1) * Vi t ∂Inputs.unifInterval
  have hVi_cv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) Vi := negLogSlice_convexOn hKm hKcv hsub i (by linarith) (hge i)
  have hVi_bd : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ Vi t ∧ Vi t ≤ 2 * τ := fun t ht => by
    have hp : 0 < volFrac (sliceInCube K i t) := lt_of_lt_of_le (by linarith) (hge i t ht)
    have h1 : volFrac (sliceInCube K i t) ≤ 1 := volFrac_le_one (sliceInCube_subset_cube hsub i t)
    exact ⟨neg_nonneg.mpr (Real.log_nonpos hp.le h1),
      (neg_log_one_sub_le (by linarith) (by linarith)).trans' (neg_le_neg (Real.log_le_log (by linarith) (hge i t ht)))⟩
  have hhinge := convexOn_hinge_bounds (M := 2 * τ) (by linarith) hVi_cv hVi_bd
  have hΔ_nn : 0 ≤ Δ_i := hhinge.2.2.1
  have hΔ_le : Δ_i ≤ 4 * τ := by linarith [hhinge.2.2.2.1]
  have hγ23 : (Vi (2 / 3) + Vi (-(2 / 3))) / 2 - Vi 0 ≤ 15 * Δ_i := by
    have h1 := hhinge.2.2.2.2.2 (2 / 3) (by norm_num)
    have h2 := hhinge.2.2.2.2.2 (-(2 / 3)) (by norm_num)
    have h72 : (8 : ℝ) / (1 - (2 / 3 : ℝ) ^ 2) = 72 / 5 := by norm_num
    have h72' : (8 : ℝ) / (1 - (-(2 / 3 : ℝ)) ^ 2) = 72 / 5 := by norm_num
    dsimp only at h1 h2; rw [h72] at h1; rw [h72'] at h2; linarith
  have hγ23_nn : 0 ≤ (Vi (2 / 3) + Vi (-(2 / 3))) / 2 - Vi 0 := by
    have hmid := hVi_cv.2 (by norm_num : (2 / 3 : ℝ) ∈ Ioo (-1) 1) (by norm_num : -(2 / 3 : ℝ) ∈ Ioo (-1) 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show (1 / 2 : ℝ) * (2 / 3) + (1 / 2) * (-(2 / 3)) = 0 by ring] at hmid; linarith
  -- Construct `Qp` and `Qm` via `logConcave_quantile_exists`!
  have hquant : ∀ x ∈ Ioo (-1 : ℝ) 1,
      ∃ Q Q' : ℝ → ℝ,
        (∀ s ∈ Ioo (0 : ℝ) 1, Q s ∈ Ioo (-1 : ℝ) 1 ∧ 0 < f x (Q s) ∧
          Q' s = 2 * volFrac (sliceInCube K i x) / f x (Q s) ∧ 0 < Q' s ∧ HasDerivAt Q (Q' s) s ∧
          min s (1 - s) * Q' s ≤ 2 ∧ |Q s - (2 * s - 1)| ≤ 8 * τ) ∧
        StrictMonoOn Q (Ioo (0 : ℝ) 1) ∧ ContinuousOn Q' (Ioo (0 : ℝ) 1) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 4 → |(∫ s in ε..(1 - ε), Q s) - retainedCentroid (sliceInCube K i x) j| ≤ 2 * ε) := by
    intro x hx
    have hfm : Measurable (f x) := by
      have hcomp : f x = (fun p : ℝ × ℝ => pairRetained K i j p.1 p.2) ∘ (fun t : ℝ => (x, t)) := rfl
      rw [hcomp]; exact (measurable_pairRetained hKm hsub i j).comp (measurable_const.prodMk measurable_id)
    have hfint : (∫ y in Icc (-1 : ℝ) 1, f x y) = 2 * volFrac (sliceInCube K i x) := by
      have h1 := integral_pairRetained_snd hKm hsub i j x; rw [integral_unifInterval_eq] at h1; linarith
    obtain ⟨Q, Q', hspec, hsmono, hcont', _, happrox⟩ := logConcave_quantile_exists hτ0 hτ1 hfm
      (fun y => pairRetained_bounds hsub i j x y) hfint (hge i x hx) (volFrac_le_one (sliceInCube_subset_cube hsub i x))
      (fun y hy => pairRetained_interior_ge hKm hKcv hsub hτ0 hτ1 hge i j hx hy)
      (fun y₁ y₂ θ hθ0 hθ1 => by
        have hlc := pairRetained_logConcave hKm hKcv hsub i j (x₁ := x) (x₂ := x) (y₁ := y₁) (y₂ := y₂) hθ0 hθ1
        rwa [show (1 - θ) * x + θ * x = x by ring] at hlc)
    refine ⟨Q, Q', hspec, hsmono, hcont', fun ε hε hε4 => ?_⟩
    have hce := slice_centroid_eq_pairRetained hKcl hsub i j (lt_of_lt_of_le (by linarith) (hge i x hx))
    rw [← hce]; exact happrox ε hε hε4
  obtain ⟨Qp, Qp', hQp, hQp_sm, hQp'_c, hQp_m⟩ := hquant (2 / 3) (by norm_num)
  obtain ⟨Qm, Qm', hQm, hQm_sm, hQm'_c, hQm_m⟩ := hquant (-(2 / 3)) (by norm_num)
  -- Key quantile energy bound on `[ε, 1 - ε]` for all `0 < ε < 1 / 8`:
  let dFun : ℝ → ℝ := fun s => (V (2 / 3, Qp s) + V (-(2 / 3), Qm s)) / 2 - V (0, (Qp s + Qm s) / 2)
  let zFun : ℝ → ℝ := fun s => (Qp' s - Qm' s) / (Qp' s + Qm' s)
  have hd_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ dFun s := fun s hs => by
    have hp := (hQp s hs).2.1; have hm := (hQm s hs).2.1
    have hlc := pairRetained_logConcave hKm hKcv hsub i j (x₁ := 2 / 3) (x₂ := -(2 / 3))
      (y₁ := Qp s) (y₂ := Qm s) (θ := 1 / 2) (by norm_num) (by norm_num)
    rw [show (1 - (1 / 2 : ℝ)) * (2 / 3) + (1 / 2) * (-(2 / 3)) = 0 by ring,
      show (1 - (1 / 2 : ℝ)) * Qp s + (1 / 2) * Qm s = (Qp s + Qm s) / 2 by ring] at hlc
    have h1 := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hm _)) hlc
    rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hm _).ne',
      Real.log_rpow hp, Real.log_rpow hm] at h1
    dsimp only [dFun, V]; linarith
  have henergy : ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ContinuousOn dFun (Icc ε (1 - ε)) ∧ ContinuousOn zFun (Icc ε (1 - ε)) ∧
      (∫ s in ε..(1 - ε), (dFun s + (zFun s) ^ 2 / 2)) ≤ 30 * Δ_i + 2 * ε := by
    intro ε hε hε8
    let Qmid : ℝ → ℝ := fun s => (Qp s + Qm s) / 2
    let Qmid' : ℝ → ℝ := fun s => (Qp' s + Qm' s) / 2
    have hQmid_sm : StrictMonoOn Qmid (Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ hlt => by
      dsimp only [Qmid]; linarith [hQp_sm hs₁ hs₂ hlt, hQm_sm hs₁ hs₂ hlt]
    have hf0_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < f 0 (Qmid s) := fun s hs => by
      have hp := (hQp s hs).2.1; have hm := (hQm s hs).2.1
      have hlc := pairRetained_logConcave hKm hKcv hsub i j (x₁ := 2 / 3) (x₂ := -(2 / 3))
        (y₁ := Qp s) (y₂ := Qm s) (θ := 1 / 2) (by norm_num) (by norm_num)
      rw [show (1 - (1 / 2 : ℝ)) * (2 / 3) + (1 / 2) * (-(2 / 3)) = 0 by ring,
        show (1 - (1 / 2 : ℝ)) * Qp s + (1 / 2) * Qm s = Qmid s by dsimp only [Qmid]; ring] at hlc
      exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hm _)) hlc
    -- `f 0` is positive & continuous on `Ioo (Qmid (ε/2)) (Qmid (1 - ε/2)) ⊇ Icc (Qmid ε) (Qmid (1 - ε))`!
    set ya := Qmid (ε / 2); set yb := Qmid (1 - ε / 2)
    have hf0_pos_oo : ∀ y ∈ Ioo ya yb, 0 < f 0 y := fun y hy => by
      set θ := (y - ya) / (yb - ya)
      have hθ0 : 0 < θ := div_pos (by linarith [hy.1]) (by linarith [hy.1, hy.2])
      have hθ1 : θ < 1 := (div_lt_one (by linarith [hy.1, hy.2])).mpr (by linarith [hy.2])
      have hlc := pairRetained_logConcave hKm hKcv hsub i j (x₁ := 0) (x₂ := 0) (y₁ := ya) (y₂ := yb) (θ := θ) hθ0 hθ1
      rw [show (1 - θ) * 0 + θ * 0 = 0 by ring,
        show (1 - θ) * ya + θ * yb = y by dsimp only [θ]; field_simp [(by linarith [hy.1, hy.2] : yb - ya ≠ 0)]; ring] at hlc
      exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (hf0_pos (ε / 2) ⟨by linarith, by linarith⟩) _)
        (Real.rpow_pos_of_pos (hf0_pos (1 - ε / 2) ⟨by linarith, by linarith⟩) _)) hlc
    have hV0_cv : ConvexOn ℝ (Ioo ya yb) (fun y => -Real.log (f 0 y)) := by
      refine ⟨convex_Ioo ya yb, fun y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12 => ?_⟩
      rcases eq_or_lt_of_le hc₁ with rfl | hc₁0; · simp [show c₂ = 1 by linarith]
      rcases eq_or_lt_of_le hc₂ with rfl | hc₂0; · simp [show c₁ = 1 by linarith]
      have hc1_eq : c₁ = 1 - c₂ := by linarith
      subst hc1_eq; simp only [smul_eq_mul]
      have hlc := pairRetained_logConcave hKm hKcv hsub i j (x₁ := 0) (x₂ := 0) (y₁ := y₁) (y₂ := y₂) hc₂0 (by linarith)
      rw [show (1 - c₂) * 0 + c₂ * 0 = 0 by ring] at hlc
      have h1 := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hf0_pos_oo y₁ hy₁) _)
        (Real.rpow_pos_of_pos (hf0_pos_oo y₂ hy₂) _)) hlc
      rw [Real.log_mul (Real.rpow_pos_of_pos (hf0_pos_oo y₁ hy₁) _).ne' (Real.rpow_pos_of_pos (hf0_pos_oo y₂ hy₂) _).ne',
        Real.log_rpow (hf0_pos_oo y₁ hy₁), Real.log_rpow (hf0_pos_oo y₂ hy₂)] at h1; linarith
    have hf0_cont : ContinuousOn (f 0) (Icc (Qmid ε) (Qmid (1 - ε))) := by
      have hsubI : Icc (Qmid ε) (Qmid (1 - ε)) ⊆ Ioo ya yb := fun y hy =>
        ⟨lt_of_lt_of_le (hQmid_sm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)) hy.1,
         lt_of_le_of_lt hy.2 (hQmid_sm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))⟩
      exact ((Real.continuous_exp.comp_continuousOn (convexOn_continuousOn_Ioo hV0_cv).neg).congr
        fun y hy => by simp [Real.exp_log (hf0_pos_oo y hy)]).mono hsubI
    have hcov := intervalIntegral_comp_mul_deriv_local (a := ε) (b := 1 - ε) (by linarith)
      (Q := Qmid) (Q' := Qmid') (g := f 0)
      (fun s hs => by
        have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ((hQp s hsI).2.2.2.2.1.add (hQm s hsI).2.2.2.2.1).div_const 2)
      ((hQp'_c.mono (Icc_subset_Ioo hε (by linarith))).add (hQm'_c.mono (Icc_subset_Ioo hε (by linarith))) |>.div_const 2)
      (hQmid_sm.monotoneOn.mono (Icc_subset_Ioo hε (by linarith))) hf0_cont
    have hcov_le : (∫ s in ε..(1 - ε), f 0 (Qmid s) * Qmid' s) ≤ 2 * volFrac (sliceInCube K i 0) := by
      rw [hcov, intervalIntegral.integral_of_le (hQmid_sm.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)),
        ← integral_Icc_eq_integral_Ioc]
      have hfm0 : Measurable (f 0) := by
        have hcomp : f 0 = (fun p : ℝ × ℝ => pairRetained K i j p.1 p.2) ∘ (fun t : ℝ => (0, t)) := rfl
        rw [hcomp]; exact (measurable_pairRetained hKm hsub i j).comp (measurable_const.prodMk measurable_id)
      have hI0 : IntegrableOn (f 0) (Icc (-1 : ℝ) 1) volume :=
        Integrable.of_bound hfm0.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pairRetained_bounds hsub i j 0 y).1]; exact (pairRetained_bounds hsub i j 0 y).2)
      have hsubQ : Icc (Qmid ε) (Qmid (1 - ε)) ⊆ Icc (-1 : ℝ) 1 := fun y hy => by
        dsimp only [Qmid] at hy
        exact ⟨by linarith [hy.1, (hQp ε ⟨hε, by linarith⟩).1.1, (hQm ε ⟨hε, by linarith⟩).1.1],
               by linarith [hy.2, (hQp (1 - ε) ⟨by linarith, by linarith⟩).1.2, (hQm (1 - ε) ⟨by linarith, by linarith⟩).1.2]⟩
      have hmono := setIntegral_mono_set hI0 (Eventually.of_forall fun y => (pairRetained_bounds hsub i j 0 y).1)
        (ae_of_all _ hsubQ)
      have htot := integral_pairRetained_snd hKm hsub i j 0; rw [integral_unifInterval_eq] at htot; linarith
    -- Pointwise lower bound: `2 * q_i(0) * exp(-γ_23) * (1 + dFun s + zFun s ^ 2 / 2) ≤ f 0 (Qmid s) * Qmid' s`!
    set γ23 := (Vi (2 / 3) + Vi (-(2 / 3))) / 2 - Vi 0
    have hpt : ∀ s ∈ Icc ε (1 - ε),
        (2 * volFrac (sliceInCube K i 0) * Real.exp (-γ23)) * (1 + dFun s + (zFun s) ^ 2 / 2) ≤
          f 0 (Qmid s) * Qmid' s := by
      intro s hs
      have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      set A := Qp' s; set B := Qm' s
      have hA : 0 < A := (hQp s hsI).2.2.2.1; have hB : 0 < B := (hQm s hsI).2.2.2.1
      have hqp_pos : 0 < volFrac (sliceInCube K i (2 / 3)) := lt_of_lt_of_le (by linarith) (hge i (2 / 3) (by norm_num))
      have hqm_pos : 0 < volFrac (sliceInCube K i (-(2 / 3))) := lt_of_lt_of_le (by linarith) (hge i (-(2 / 3)) (by norm_num))
      have hq0_pos : 0 < volFrac (sliceInCube K i 0) := lt_of_lt_of_le (by linarith) (hge i 0 (by norm_num))
      have hAB : Real.sqrt (A * B) = 2 * Real.sqrt (volFrac (sliceInCube K i (2 / 3)) * volFrac (sliceInCube K i (-(2 / 3)))) *
          Real.exp ((V (2 / 3, Qp s) + V (-(2 / 3), Qm s)) / 2) := by
        have hfp := (hQp s hsI).2.1; have hfm := (hQm s hsI).2.1
        have hsq : (2 * Real.sqrt (volFrac (sliceInCube K i (2 / 3)) * volFrac (sliceInCube K i (-(2 / 3)))) *
            Real.exp ((V (2 / 3, Qp s) + V (-(2 / 3), Qm s)) / 2)) ^ 2 = A * B := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hqp_pos hqm_pos).le, ← Real.exp_natCast_mul]
          have h1 : ((2 : ℕ) : ℝ) * ((V (2 / 3, Qp s) + V (-(2 / 3), Qm s)) / 2) =
              -Real.log (f (2 / 3) (Qp s)) + -Real.log (f (-(2 / 3)) (Qm s)) := by dsimp only [V]; push_cast; ring
          rw [h1, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hfp, Real.exp_log hfm]
          dsimp only [A, B]; rw [(hQp s hsI).2.2.1, (hQm s hsI).2.2.1]; field_simp [hfp.ne', hfm.ne']
        rw [← hsq, Real.sqrt_sq (by positivity)]
      have hq_exp : Real.sqrt (volFrac (sliceInCube K i (2 / 3)) * volFrac (sliceInCube K i (-(2 / 3)))) =
          volFrac (sliceInCube K i 0) * Real.exp (-γ23) := by
        have hsq : (volFrac (sliceInCube K i 0) * Real.exp (-γ23)) ^ 2 =
            volFrac (sliceInCube K i (2 / 3)) * volFrac (sliceInCube K i (-(2 / 3))) := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          have h1 : ((2 : ℕ) : ℝ) * (-γ23) = Real.log (volFrac (sliceInCube K i (2 / 3))) +
              Real.log (volFrac (sliceInCube K i (-(2 / 3)))) - 2 * Real.log (volFrac (sliceInCube K i 0)) := by
            dsimp only [γ23, Vi]; push_cast; ring
          rw [h1, Real.exp_sub, Real.exp_add, Real.exp_log hqp_pos, Real.exp_log hqm_pos,
            show (2 : ℝ) * Real.log (volFrac (sliceInCube K i 0)) = ((2 : ℕ) : ℝ) * Real.log (volFrac (sliceInCube K i 0)) by norm_num,
            Real.exp_natCast_mul, Real.exp_log hq0_pos]
          field_simp [hq0_pos.ne']
        rw [← hsq, Real.sqrt_sq (by positivity)]
      have hexact : f 0 (Qmid s) * Qmid' s =
          (2 * volFrac (sliceInCube K i 0) * Real.exp (-γ23)) *
          (Real.exp (dFun s) * ((A + B) / (2 * Real.sqrt (A * B)))) := by
        have hsq_pos : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA hB)
        have h0_eq : f 0 (Qmid s) = Real.exp (-V (0, Qmid s)) := by
          dsimp only [V]; rw [neg_neg, Real.exp_log (hf0_pos s hsI)]
        have hAB2 : Real.sqrt (A * B) = (2 * volFrac (sliceInCube K i 0) * Real.exp (-γ23)) *
            Real.exp ((V (2 / 3, Qp s) + V (-(2 / 3), Qm s)) / 2) := by rw [hAB, hq_exp]; ring
        have hadd : Real.exp ((V (2 / 3, Qp s) + V (-(2 / 3), Qm s)) / 2) *
            Real.exp (-V (0, Qmid s)) = Real.exp (dFun s) := by
          rw [← Real.exp_add]; congr 1
        have hmul : (2 * volFrac (sliceInCube K i 0) * Real.exp (-γ23)) * Real.exp (dFun s) =
            Real.sqrt (A * B) * f 0 (Qmid s) := by
          rw [h0_eq, hAB2, ← hadd]; ring
        change f 0 (Qmid s) * ((A + B) / 2) = _
        rw [← mul_assoc, hmul]; field_simp [hsq_pos.ne']
      rw [hexact]
      have hz_ineq : 1 + (zFun s) ^ 2 / 2 ≤ (A + B) / (2 * Real.sqrt (A * B)) := by
        set z := zFun s
        have h1mz : 1 - z ^ 2 = 4 * A * B / (A + B) ^ 2 := by
          have hAB_ne : A + B ≠ 0 := (add_pos hA hB).ne'
          have hz_def : z = (A - B) / (A + B) := rfl
          rw [hz_def]; field_simp [hAB_ne]; ring
        have hsq_le : (1 + z ^ 2 / 2) ^ 2 * (4 * A * B / (A + B) ^ 2) ≤ 1 := by
          rw [← h1mz]; nlinarith [sq_nonneg (z ^ 2), sq_nonneg (z ^ 3)]
        have hsq2 : (1 + z ^ 2 / 2) ^ 2 ≤ ((A + B) / (2 * Real.sqrt (A * B))) ^ 2 := by
          have hRHS : ((A + B) / (2 * Real.sqrt (A * B))) ^ 2 = (A + B) ^ 2 / (4 * A * B) := by
            rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hA hB).le]; ring
          rw [hRHS]
          have h4AB : 0 < 4 * A * B := by positivity
          have hAB2 : 0 < (A + B) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hsq_le (div_nonneg hAB2.le h4AB.le)
          have hlhs : (1 + z ^ 2 / 2) ^ 2 * (4 * A * B / (A + B) ^ 2) * ((A + B) ^ 2 / (4 * A * B)) = (1 + z ^ 2 / 2) ^ 2 := by
            field_simp [h4AB.ne', hAB2.ne']
          rwa [hlhs, one_mul] at hmul
        exact le_of_sq_le_sq hsq2 (by positivity)
      have hd_exp : 1 + dFun s ≤ Real.exp (dFun s) := by linarith [Real.add_one_le_exp (dFun s)]
      have hprod : 1 + dFun s + (zFun s) ^ 2 / 2 ≤ Real.exp (dFun s) * ((A + B) / (2 * Real.sqrt (A * B))) := by
        have h1 : (1 + dFun s) * (1 + (zFun s) ^ 2 / 2) ≤ Real.exp (dFun s) * ((A + B) / (2 * Real.sqrt (A * B))) :=
          mul_le_mul hd_exp hz_ineq (by positivity) (Real.exp_pos _).le
        nlinarith [hd_nn s hsI, sq_nonneg (zFun s)]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have hQmid_c : ContinuousOn Qmid (Icc ε (1 - ε)) := fun s hs =>
      ((hQp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.2.1.continuousAt.add
        (hQm s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.2.1.continuousAt |>.div_const 2).continuousWithinAt
    have hQmid_maps : MapsTo Qmid (Icc ε (1 - ε)) (Icc (Qmid ε) (Qmid (1 - ε))) := fun s hs =>
      ⟨hQmid_sm.monotoneOn ⟨hε, by linarith⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs.1,
       hQmid_sm.monotoneOn ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith, by linarith⟩ hs.2⟩
    have hcont_rhs : ContinuousOn (fun s => f 0 (Qmid s) * Qmid' s) (Icc ε (1 - ε)) :=
      (hf0_cont.comp hQmid_c hQmid_maps).mul
        ((hQp'_c.mono (Icc_subset_Ioo hε (by linarith))).add (hQm'_c.mono (Icc_subset_Ioo hε (by linarith))) |>.div_const 2)
    have hcont_lhs : ContinuousOn dFun (Icc ε (1 - ε)) ∧ ContinuousOn zFun (Icc ε (1 - ε)) := by
      have hVp_c : ContinuousOn (fun s => V (2 / 3, Qp s)) (Icc ε (1 - ε)) := by
        have hq_ne : 2 * volFrac (sliceInCube K i (2 / 3)) ≠ 0 := ne_of_gt (by linarith [hge i (2 / 3) (by norm_num)])
        have h1 : ∀ s ∈ Icc ε (1 - ε), f (2 / 3) (Qp s) = 2 * volFrac (sliceInCube K i (2 / 3)) / Qp' s := fun s hs => by
          have h := (hQp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.1
          have hpos := (hQp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.1
          have hp' := (hQp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.1
          rw [h, div_div_cancel₀ hq_ne]
        refine ((continuousOn_const.div (hQp'_c.mono (Icc_subset_Ioo hε (by linarith)))
          (fun s hs => (hQp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.1.ne')).log
          (fun s hs => div_ne_zero hq_ne
            (hQp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.1.ne')).neg.congr fun s hs => ?_
        change -Real.log (f (2 / 3) (Qp s)) = -Real.log (2 * volFrac (sliceInCube K i (2 / 3)) / Qp' s); rw [h1 s hs]
      have hVm_c : ContinuousOn (fun s => V (-(2 / 3), Qm s)) (Icc ε (1 - ε)) := by
        have hq_ne : 2 * volFrac (sliceInCube K i (-(2 / 3))) ≠ 0 := ne_of_gt (by linarith [hge i (-(2 / 3)) (by norm_num)])
        have h1 : ∀ s ∈ Icc ε (1 - ε), f (-(2 / 3)) (Qm s) = 2 * volFrac (sliceInCube K i (-(2 / 3))) / Qm' s := fun s hs => by
          have h := (hQm s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.1
          have hpos := (hQm s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.1
          have hp' := (hQm s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.1
          rw [h, div_div_cancel₀ hq_ne]
        refine ((continuousOn_const.div (hQm'_c.mono (Icc_subset_Ioo hε (by linarith)))
          (fun s hs => (hQm s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.1.ne')).log
          (fun s hs => div_ne_zero hq_ne
            (hQm s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.1.ne')).neg.congr fun s hs => ?_
        change -Real.log (f (-(2 / 3)) (Qm s)) = -Real.log (2 * volFrac (sliceInCube K i (-(2 / 3))) / Qm' s); rw [h1 s hs]
      have hd_c : ContinuousOn dFun (Icc ε (1 - ε)) :=
        ((hVp_c.add hVm_c).div_const 2).sub
          (((hf0_cont.comp hQmid_c hQmid_maps).log
            (fun s hs => (hf0_pos s ⟨by linarith [hs.1], by linarith [hs.2]⟩).ne')).neg)
      have hz_c : ContinuousOn zFun (Icc ε (1 - ε)) :=
        ((hQp'_c.mono (Icc_subset_Ioo hε (by linarith))).sub (hQm'_c.mono (Icc_subset_Ioo hε (by linarith)))).div
          ((hQp'_c.mono (Icc_subset_Ioo hε (by linarith))).add (hQm'_c.mono (Icc_subset_Ioo hε (by linarith))))
          (fun s hs => (add_pos (hQp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.1
            (hQm s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.1).ne')
      exact ⟨hd_c, hz_c⟩
    have hcont_tot : ContinuousOn (fun s => 1 + dFun s + (zFun s) ^ 2 / 2) (Icc ε (1 - ε)) :=
      (continuousOn_const.add hcont_lhs.1).add ((hcont_lhs.2.pow 2).div_const 2)
    have hi_lhs : IntervalIntegrable (fun s => (2 * volFrac (sliceInCube K i 0) * Real.exp (-γ23)) *
        (1 + dFun s + (zFun s) ^ 2 / 2)) volume ε (1 - ε) :=
      (hcont_tot.const_mul _).intervalIntegrable_of_Icc (by linarith)
    have hi_rhs : IntervalIntegrable (fun s => f 0 (Qmid s) * Qmid' s) volume ε (1 - ε) :=
      hcont_rhs.intervalIntegrable_of_Icc (by linarith)
    have hmono := intervalIntegral.integral_mono_on (by linarith : ε ≤ 1 - ε) hi_lhs hi_rhs hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hq0_pos : 0 < volFrac (sliceInCube K i 0) := lt_of_lt_of_le (by linarith) (hge i 0 (by norm_num))
    have hI_le : (∫ s in ε..(1 - ε), (1 + dFun s + (zFun s) ^ 2 / 2)) ≤ Real.exp γ23 := by
      have h1 : (2 * volFrac (sliceInCube K i 0) * Real.exp (-γ23)) *
          (∫ s in ε..(1 - ε), (1 + dFun s + (zFun s) ^ 2 / 2)) ≤ 2 * volFrac (sliceInCube K i 0) := hmono.trans hcov_le
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (Real.exp_pos γ23).le (by linarith : (0 : ℝ) ≤ 2 * volFrac (sliceInCube K i 0)))
      have hl : (Real.exp γ23 / (2 * volFrac (sliceInCube K i 0))) *
          ((2 * volFrac (sliceInCube K i 0) * Real.exp (-γ23)) * (∫ s in ε..(1 - ε), (1 + dFun s + (zFun s) ^ 2 / 2))) =
          ∫ s in ε..(1 - ε), (1 + dFun s + (zFun s) ^ 2 / 2) := by
        have he : Real.exp γ23 * Real.exp (-γ23) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hq2 : (2 * volFrac (sliceInCube K i 0)) ≠ 0 := by positivity
        calc (Real.exp γ23 / (2 * volFrac (sliceInCube K i 0))) *
              ((2 * volFrac (sliceInCube K i 0) * Real.exp (-γ23)) * (∫ s in ε..(1 - ε), (1 + dFun s + (zFun s) ^ 2 / 2)))
            = (Real.exp γ23 * Real.exp (-γ23)) * ((2 * volFrac (sliceInCube K i 0)) / (2 * volFrac (sliceInCube K i 0))) *
              (∫ s in ε..(1 - ε), (1 + dFun s + (zFun s) ^ 2 / 2)) := by ring
          _ = ∫ s in ε..(1 - ε), (1 + dFun s + (zFun s) ^ 2 / 2) := by rw [he, div_self hq2, one_mul, one_mul]
      have hr : (Real.exp γ23 / (2 * volFrac (sliceInCube K i 0))) * (2 * volFrac (sliceInCube K i 0)) = Real.exp γ23 := by
        field_simp [hq0_pos.ne']
      rwa [hl, hr] at h2
    have hsplit : (∫ s in ε..(1 - ε), (1 + dFun s + (zFun s) ^ 2 / 2)) =
        (1 - 2 * ε) + ∫ s in ε..(1 - ε), (dFun s + (zFun s) ^ 2 / 2) := by
      have hrew : (fun s => 1 + dFun s + (zFun s) ^ 2 / 2) = fun s => (1 : ℝ) + (dFun s + (zFun s) ^ 2 / 2) := by ext s; ring
      have hi2 : IntervalIntegrable (fun s => dFun s + (zFun s) ^ 2 / 2) volume ε (1 - ε) :=
        IntegrableOn.intervalIntegrable (by
          rw [uIcc_of_le (by linarith)]; exact (hcont_lhs.1.add ((hcont_lhs.2.pow 2).div_const 2)).integrableOn_compact isCompact_Icc)
      rw [hrew, intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    have hexp_le : Real.exp γ23 - 1 ≤ 30 * Δ_i := by
      have hγ_half : |(-γ23)| ≤ 1 / 2 := by rw [abs_neg, abs_of_nonneg hγ23_nn]; linarith
      have h1 := (abs_le.mp (exp_neg_sub_one_sub_le_sq hγ_half)).2
      rw [neg_neg, neg_sq] at h1; nlinarith
    exact ⟨hcont_lhs.1, hcont_lhs.2, by linarith⟩
  -- Conclude `∫_{1/8}^{7/8} dFun ≤ 30 * Δ_i`!
  have hd_int_le : (∫ s in (1 / 8 : ℝ)..(7 / 8), dFun s) ≤ 30 * Δ_i := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε := min (1 / 16 : ℝ) (δ / 2)
    have hε : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε8 : ε < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨hd_c, hz_c, hen⟩ := henergy ε hε hε8
    have hI_tot : IntegrableOn (fun s => dFun s + (zFun s) ^ 2 / 2) (Icc ε (1 - ε)) volume :=
      (hd_c.add ((hz_c.pow 2).div_const 2)).integrableOn_compact isCompact_Icc
    have hle1 : (∫ s in (1 / 8 : ℝ)..(7 / 8), dFun s) ≤ ∫ s in (1 / 8 : ℝ)..(7 / 8), (dFun s + (zFun s) ^ 2 / 2) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by norm_num)]; exact (hd_c.mono (Icc_subset_Icc (by linarith) (by linarith))).integrableOn_compact isCompact_Icc))
        (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by norm_num)]; exact hI_tot.mono_set (Icc_subset_Icc (by linarith) (by linarith))))
        (fun s _ => by linarith [sq_nonneg (zFun s)])
    have hle2 : (∫ s in (1 / 8 : ℝ)..(7 / 8), (dFun s + (zFun s) ^ 2 / 2)) ≤ ∫ s in ε..(1 - ε), (dFun s + (zFun s) ^ 2 / 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_mono_set hI_tot
        (ae_restrict_mem measurableSet_Icc |>.mono fun s hs => add_nonneg (hd_nn s ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by positivity))
        (Eventually.of_forall fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h2ε : 2 * ε ≤ δ := by have := min_le_right (1 / 16 : ℝ) (δ / 2); linarith
    linarith
  -- Conclude `|Qp s₀ - Qm s₀| ≤ 6 * |covY K i k| + 300 * √Δ_i` for `s₀ ∈ [1/8, 7/8]`!
  have hQdiff_bd : ∀ s₀ ∈ Icc (1 / 8 : ℝ) (7 / 8), |Qp s₀ - Qm s₀| ≤ 6 * |covY K i k| + 300 * Real.sqrt Δ_i := by
    intro s₀ hs₀
    have hmean_diff := slice_mean_diff_bound hG hKcl hKcv hsub hτ0 hτ1 hge i j
    dsimp only at hmean_diff
    -- Show for every `0 < ε < 1/8`: `|Qp s₀ - Qm s₀| ≤ |m_p - m_m| + 8 ε + 28 * √(60 Δ_i + 4 ε)`!
    have hfor_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
        |Qp s₀ - Qm s₀| ≤ |retainedCentroid (sliceInCube K i (2 / 3)) j - retainedCentroid (sliceInCube K i (-(2 / 3))) j| +
          8 * ε + 28 * Real.sqrt (60 * Δ_i + 4 * ε) := by
      intro ε hε hε8
      obtain ⟨hd_c, hz_c, hen⟩ := henergy ε hε hε8
      let D : ℝ → ℝ := fun s => Qp s - Qm s
      let D' : ℝ → ℝ := fun s => Qp' s - Qm' s
      have hD_deriv : ∀ s ∈ Icc ε (1 - ε), HasDerivAt D (D' s) s := fun s hs =>
        (hQp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.2.1.sub
          (hQm s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.2.1
      have hD'_c : ContinuousOn D' (Icc ε (1 - ε)) :=
        (hQp'_c.mono (Icc_subset_Ioo hε (by linarith))).sub (hQm'_c.mono (Icc_subset_Ioo hε (by linarith)))
      have hD_c : ContinuousOn D (Icc ε (1 - ε)) := fun s hs => (hD_deriv s hs).continuousAt.continuousWithinAt
      have hD_int : IntervalIntegrable D volume ε (1 - ε) :=
        IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact hD_c.integrableOn_compact isCompact_Icc)
      have hftc_diff : ∀ t ∈ Icc ε (1 - ε), |D s₀ - D t| ≤ abs (∫ u in t..s₀, |D' u|) := by
        intro t ht
        have hD'_i : IntervalIntegrable D' volume t s₀ := by
          rcases le_total t s₀ with h | h
          · exact (hD'_c.mono (Icc_subset_Icc ht.1 (by linarith [hs₀.2]))).intervalIntegrable_of_Icc h
          · exact ((hD'_c.mono (Icc_subset_Icc (by linarith [hs₀.1]) ht.2)).intervalIntegrable_of_Icc h).symm
        have h1 : D s₀ - D t = ∫ u in t..s₀, D' u :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := D) (f' := D')
            (fun u hu => hD_deriv u (by
              rcases le_total t s₀ with h | h
              · rw [uIcc_of_le h] at hu; exact ⟨ht.1.trans hu.1, hu.2.trans (by linarith [hs₀.2])⟩
              · rw [uIcc_of_ge h] at hu; exact ⟨(show ε ≤ s₀ by linarith [hs₀.1]).trans hu.1, hu.2.trans ht.2⟩))
            hD'_i).symm
        rw [h1]
        rcases le_total t s₀ with h | h
        · rw [abs_of_nonneg (intervalIntegral.integral_nonneg h fun _ _ => abs_nonneg _)]
          exact intervalIntegral.abs_integral_le_integral_abs h
        · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_symm s₀ t, abs_neg,
            abs_of_nonneg (intervalIntegral.integral_nonneg h fun _ _ => abs_nonneg _)]
          exact intervalIntegral.abs_integral_le_integral_abs h
      -- Compute `(1 - 2 ε) * D s₀ - ∫ t in ε..(1 - ε), D t = ∫ t in ε..(1 - ε), (D s₀ - D t)`!
      have havg_eq : (1 - 2 * ε) * D s₀ - (∫ t in ε..(1 - ε), D t) = ∫ t in ε..(1 - ε), (D s₀ - D t) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hD_int, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hL_le : (∫ t in ε..s₀, |D s₀ - D t|) ≤ ∫ u in ε..s₀, (u - ε) * |D' u| := by
        have hibp := (integral_ibp_tail (a := ε) (b := s₀) (by linarith [hs₀.1])
          (hD'_c.abs.mono (Icc_subset_Icc le_rfl (by linarith [hs₀.2])))).1
        rw [← hibp]
        have hGc : ContinuousOn (fun t => ∫ u in t..s₀, |D' u|) (Icc ε s₀) := by
          let he : ℝ → ℝ := fun u => |D' (max ε (min s₀ u))|
          have hhe : Continuous he := (hD'_c.abs.mono (Icc_subset_Icc le_rfl (by linarith [hs₀.2]))).comp_continuous
            (continuous_const.max (continuous_const.min continuous_id)) fun u => ⟨le_max_left _ _, max_le (by linarith [hs₀.1]) (min_le_left _ _)⟩
          have hc1 : Continuous (fun t => -(∫ u in s₀..t, he u)) :=
            (continuous_iff_continuousAt.mpr fun t => (intervalIntegral.integral_hasDerivAt_right
              (hhe.intervalIntegrable s₀ t) hhe.stronglyMeasurable.stronglyMeasurableAtFilter hhe.continuousAt).continuousAt).neg
          exact hc1.continuousOn.congr fun t ht => by
            dsimp only; rw [← intervalIntegral.integral_symm]
            exact intervalIntegral.integral_congr fun u hu => by
              rw [uIcc_of_le ht.2] at hu; simp [he, min_eq_right hu.2, max_eq_right (ht.1.trans hu.1)]
        refine intervalIntegral.integral_mono_on (by linarith [hs₀.1])
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith [hs₀.1])]; exact ((continuousOn_const.sub hD_c).abs.mono (Icc_subset_Icc le_rfl (by linarith [hs₀.2]))).integrableOn_compact isCompact_Icc))
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith [hs₀.1])]; exact hGc.integrableOn_compact isCompact_Icc))
          fun t ht => by
            have h1 := hftc_diff t ⟨ht.1, ht.2.trans (by linarith [hs₀.2])⟩
            rwa [abs_of_nonneg (intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _)] at h1
      have hR_le : (∫ t in s₀..(1 - ε), |D s₀ - D t|) ≤ ∫ u in s₀..(1 - ε), (1 - ε - u) * |D' u| := by
        have hibp := (integral_ibp_tail (a := s₀) (b := 1 - ε) (by linarith [hs₀.2])
          (hD'_c.abs.mono (Icc_subset_Icc (by linarith [hs₀.1]) le_rfl))).2
        rw [← hibp]
        have hGc : ContinuousOn (fun t => ∫ u in s₀..t, |D' u|) (Icc s₀ (1 - ε)) := by
          let he : ℝ → ℝ := fun u => |D' (max s₀ (min (1 - ε) u))|
          have hhe : Continuous he := (hD'_c.abs.mono (Icc_subset_Icc (by linarith [hs₀.1]) le_rfl)).comp_continuous
            (continuous_const.max (continuous_const.min continuous_id)) fun u => ⟨le_max_left _ _, max_le (by linarith [hs₀.2]) (min_le_left _ _)⟩
          have hc1 : Continuous (fun t => ∫ u in s₀..t, he u) :=
            continuous_iff_continuousAt.mpr fun t => (intervalIntegral.integral_hasDerivAt_right
              (hhe.intervalIntegrable s₀ t) hhe.stronglyMeasurable.stronglyMeasurableAtFilter hhe.continuousAt).continuousAt
          exact hc1.continuousOn.congr fun t ht =>
            intervalIntegral.integral_congr fun u hu => by
              rw [uIcc_of_le ht.1] at hu; simp [he, min_eq_right (hu.2.trans ht.2), max_eq_right hu.1]
        refine intervalIntegral.integral_mono_on (by linarith [hs₀.2])
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith [hs₀.2])]; exact ((continuousOn_const.sub hD_c).abs.mono (Icc_subset_Icc (by linarith [hs₀.1]) le_rfl)).integrableOn_compact isCompact_Icc))
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith [hs₀.2])]; exact hGc.integrableOn_compact isCompact_Icc))
          fun t ht => by
            have h1 := hftc_diff t ⟨(show ε ≤ s₀ by linarith [hs₀.1]).trans ht.1, ht.2⟩
            rw [intervalIntegral.integral_symm s₀ t, abs_neg,
              abs_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _)] at h1
            exact h1
      have htot_diff : |∫ t in ε..(1 - ε), (D s₀ - D t)| ≤ 28 * Real.sqrt (60 * Δ_i + 4 * ε) := by
        have hI_abs : IntervalIntegrable (fun t => |D s₀ - D t|) volume ε (1 - ε) :=
          IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact (continuousOn_const.sub hD_c).abs.integrableOn_compact isCompact_Icc)
        have hsplit_abs : (∫ t in ε..(1 - ε), |D s₀ - D t|) =
            (∫ t in ε..s₀, |D s₀ - D t|) + (∫ t in s₀..(1 - ε), |D s₀ - D t|) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hI_abs.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
              (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩)))
            (hI_abs.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩)
              (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩)))).symm
        have htail_bd : ∀ u ∈ Icc ε (1 - ε), min u (1 - u) * |D' u| ≤ 4 * |zFun u| := fun u hu => by
          have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hp := (hQp u huI).2.2.2.2.2.1; have hm := (hQm u huI).2.2.2.2.2.1
          have hsum_pos : 0 < Qp' u + Qm' u := add_pos (hQp u huI).2.2.2.1 (hQm u huI).2.2.2.1
          have heq : |D' u| = (Qp' u + Qm' u) * |zFun u| := by
            dsimp only [D', zFun]; rw [abs_div, abs_of_pos hsum_pos]; field_simp [hsum_pos.ne']
          rw [heq, ← mul_assoc]
          have h4 : min u (1 - u) * (Qp' u + Qm' u) ≤ 4 := by linarith
          exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
        have hL2 : (∫ u in ε..s₀, (u - ε) * |D' u|) ≤ ∫ u in ε..s₀, 28 * |zFun u| :=
          intervalIntegral.integral_mono_on (by linarith [hs₀.1])
            (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith [hs₀.1])]; exact ((continuousOn_id.sub continuousOn_const).mul (hD'_c.abs.mono (Icc_subset_Icc le_rfl (by linarith [hs₀.2])))).integrableOn_compact isCompact_Icc))
            (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith [hs₀.1])]; exact (continuousOn_const.mul (hz_c.abs.mono (Icc_subset_Icc le_rfl (by linarith [hs₀.2])))).integrableOn_compact isCompact_Icc))
            fun u hu => by
              have hu1 : u - ε ≤ 7 * min u (1 - u) := by
                rcases le_total u (1 - u) with h | h
                · rw [min_eq_left h]; linarith [hu.1, hu.2, hs₀.1, hs₀.2]
                · rw [min_eq_right h]; linarith [hu.1, hu.2, hs₀.1, hs₀.2]
              calc (u - ε) * |D' u| ≤ (7 * min u (1 - u)) * |D' u| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
                _ = 7 * (min u (1 - u) * |D' u|) := by ring
                _ ≤ 7 * (4 * |zFun u|) := mul_le_mul_of_nonneg_left (htail_bd u ⟨hu.1, hu.2.trans (by linarith [hs₀.2])⟩) (by norm_num)
                _ = 28 * |zFun u| := by ring
        have hR2 : (∫ u in s₀..(1 - ε), (1 - ε - u) * |D' u|) ≤ ∫ u in s₀..(1 - ε), 28 * |zFun u| :=
          intervalIntegral.integral_mono_on (by linarith [hs₀.2])
            (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith [hs₀.2])]; exact (((continuousOn_const.sub continuousOn_const).sub continuousOn_id).mul (hD'_c.abs.mono (Icc_subset_Icc (by linarith [hs₀.1]) le_rfl))).integrableOn_compact isCompact_Icc))
            (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith [hs₀.2])]; exact (continuousOn_const.mul (hz_c.abs.mono (Icc_subset_Icc (by linarith [hs₀.1]) le_rfl))).integrableOn_compact isCompact_Icc))
            fun u hu => by
              have hu1 : 1 - ε - u ≤ 7 * min u (1 - u) := by
                rcases le_total u (1 - u) with h | h
                · rw [min_eq_left h]; linarith [hu.1, hu.2, hs₀.1, hs₀.2]
                · rw [min_eq_right h]; linarith [hu.1, hu.2, hs₀.1, hs₀.2]
              calc (1 - ε - u) * |D' u| ≤ (7 * min u (1 - u)) * |D' u| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
                _ = 7 * (min u (1 - u) * |D' u|) := by ring
                _ ≤ 7 * (4 * |zFun u|) := mul_le_mul_of_nonneg_left (htail_bd u ⟨(show ε ≤ s₀ by linarith [hs₀.1]).trans hu.1, hu.2⟩) (by norm_num)
                _ = 28 * |zFun u| := by ring
        have hz_int : IntervalIntegrable (fun u => |zFun u|) volume ε (1 - ε) :=
          IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact hz_c.abs.integrableOn_compact isCompact_Icc)
        have hz2_int : IntervalIntegrable (fun u => (zFun u) ^ 2) volume ε (1 - ε) :=
          IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact (hz_c.pow 2).integrableOn_compact isCompact_Icc)
        have hsum_z : (∫ u in ε..s₀, 28 * |zFun u|) + (∫ u in s₀..(1 - ε), 28 * |zFun u|) =
            28 * ∫ u in ε..(1 - ε), |zFun u| := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            ((hz_int.const_mul 28).mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
              (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩)))
            ((hz_int.const_mul 28).mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩)
              (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))),
            intervalIntegral.integral_const_mul]
        have hz2_le : (∫ u in ε..(1 - ε), (zFun u) ^ 2) ≤ 60 * Δ_i + 4 * ε := by
          have h1 : (∫ u in ε..(1 - ε), (zFun u) ^ 2 / 2) ≤ ∫ u in ε..(1 - ε), (dFun u + (zFun u) ^ 2 / 2) :=
            intervalIntegral.integral_mono_on (by linarith) (hz2_int.div_const 2)
              (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact (hd_c.add ((hz_c.pow 2).div_const 2)).integrableOn_compact isCompact_Icc))
              fun u hu => by linarith [hd_nn u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
          rw [intervalIntegral.integral_div] at h1; linarith
        have hcs : (∫ u in ε..(1 - ε), |zFun u|) ≤ Real.sqrt (60 * Δ_i + 4 * ε) := by
          set R := Real.sqrt (60 * Δ_i + 4 * ε)
          have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
          have h2 : 2 * R * (∫ u in ε..(1 - ε), |zFun u|) ≤ R ^ 2 * (1 - 2 * ε) + (60 * Δ_i + 4 * ε) := by
            have hpt_cs : ∀ u ∈ Icc ε (1 - ε), 2 * R * |zFun u| ≤ R ^ 2 + (zFun u) ^ 2 := fun u _ => by
              rw [← sq_abs (zFun u)]; linarith [sq_nonneg (R - |zFun u|)]
            have hm := intervalIntegral.integral_mono_on (by linarith) (hz_int.const_mul (2 * R))
              (intervalIntegrable_const.add hz2_int) hpt_cs
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hz2_int,
              intervalIntegral.integral_const, smul_eq_mul] at hm
            linarith
          have hR2 : R ^ 2 = 60 * Δ_i + 4 * ε := Real.sq_sqrt (by linarith)
          have hle2 : 2 * R * (∫ u in ε..(1 - ε), |zFun u|) ≤ 2 * R ^ 2 := by nlinarith [sq_nonneg R]
          exact le_of_mul_le_mul_left (by linarith : (2 * R) * (∫ u in ε..(1 - ε), |zFun u|) ≤ (2 * R) * R) (by linarith)
        calc |∫ t in ε..(1 - ε), (D s₀ - D t)| ≤ ∫ t in ε..(1 - ε), |D s₀ - D t| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith)
          _ ≤ 28 * ∫ u in ε..(1 - ε), |zFun u| := by linarith [hsplit_abs, hL_le, hR_le, hL2, hR2, hsum_z]
          _ ≤ 28 * Real.sqrt (60 * Δ_i + 4 * ε) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      have hDp := hQp_m ε hε (by linarith)
      have hDm := hQm_m ε hε (by linarith)
      have hD_int_eq : (∫ t in ε..(1 - ε), D t) = (∫ t in ε..(1 - ε), Qp t) - (∫ t in ε..(1 - ε), Qm t) := by
        have hQp_c : ContinuousOn Qp (Icc ε (1 - ε)) := fun s hs => (hQp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.2.1.continuousAt.continuousWithinAt
        have hQm_c : ContinuousOn Qm (Icc ε (1 - ε)) := fun s hs => (hQm s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.2.1.continuousAt.continuousWithinAt
        exact intervalIntegral.integral_sub
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact hQp_c.integrableOn_compact isCompact_Icc))
          (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact hQm_c.integrableOn_compact isCompact_Icc))
      have hD_bd : |D s₀| ≤ 2 := by
        have hp := (hQp s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩).1
        have hm := (hQm s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩).1
        dsimp only [D]; rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
      have h1 := abs_le.mp htot_diff
      have h2 := abs_le.mp hDp; have h3 := abs_le.mp hDm; have h4 := abs_le.mp hD_bd
      rw [← havg_eq, hD_int_eq] at h1
      have h5 : |D s₀| ≤ |retainedCentroid (sliceInCube K i (2 / 3)) j - retainedCentroid (sliceInCube K i (-(2 / 3))) j| +
          8 * ε + 28 * Real.sqrt (60 * Δ_i + 4 * ε) := by
        rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, le_abs_self (retainedCentroid (sliceInCube K i (2 / 3)) j - retainedCentroid (sliceInCube K i (-(2 / 3))) j),
          neg_le_abs (retainedCentroid (sliceInCube K i (2 / 3)) j - retainedCentroid (sliceInCube K i (-(2 / 3))) j)]
      exact h5
    -- Send `ε → 0⁺` via `le_of_tendsto` on `ε_n = 1 / (16 * (n + 1))`!
    let epsSeq : ℕ → ℝ := fun n => 1 / (16 * ((n : ℝ) + 1))
    have heps_t : Tendsto epsSeq atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [epsSeq, one_div, mul_inv, mul_comm] using h1.const_mul (16 : ℝ)⁻¹
    have htend : Tendsto (fun n => |retainedCentroid (sliceInCube K i (2 / 3)) j - retainedCentroid (sliceInCube K i (-(2 / 3))) j| +
        8 * epsSeq n + 28 * Real.sqrt (60 * Δ_i + 4 * epsSeq n)) atTop
        (𝓝 (|retainedCentroid (sliceInCube K i (2 / 3)) j - retainedCentroid (sliceInCube K i (-(2 / 3))) j| +
          8 * 0 + 28 * Real.sqrt (60 * Δ_i + 4 * 0))) :=
      ((tendsto_const_nhds.add (heps_t.const_mul 8)).add
        (Tendsto.const_mul 28 ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (heps_t.const_mul 4)))))
    have hlim : |Qp s₀ - Qm s₀| ≤ |retainedCentroid (sliceInCube K i (2 / 3)) j - retainedCentroid (sliceInCube K i (-(2 / 3))) j| +
        28 * Real.sqrt (60 * Δ_i) := by
      have h0 := ge_of_tendsto' htend fun n => hfor_eps (epsSeq n) (by dsimp only [epsSeq]; positivity)
        (by dsimp only [epsSeq]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n])
      simpa using h0
    have hsq60 : Real.sqrt (60 * Δ_i) ≤ 8 * Real.sqrt Δ_i := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 60)]
      have : Real.sqrt 60 ≤ 8 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg Δ_i]
    have hΔ_sq : Δ_i ≤ (1 / 50 : ℝ) * Real.sqrt Δ_i := by
      have h1 : Δ_i ≤ 1 / 2500 := by linarith
      have h2 : Δ_i ^ 2 ≤ ((1 / 50 : ℝ) * Real.sqrt Δ_i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hΔ_nn]; nlinarith
      exact le_of_sq_le_sq h2 (by positivity)
    linarith [hmean_diff]
  -- Assemble all conclusions!
  refine ⟨Qp, Qp', Qm, Qm', fun s hs => ?_, hQp'_c.mono (Icc_subset_Ioo (by norm_num) (by norm_num)),
    hQm'_c.mono (Icc_subset_Ioo (by norm_num) (by norm_num)), fun x hx => ?_, hd_int_le⟩
  · have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hp_tv := abs_le.mp (hQp s hsI).2.2.2.2.2.2
    have hm_tv := abs_le.mp (hQm s hsI).2.2.2.2.2.2
    have hQp_in : Qp s ∈ Icc (-(13 / 16 : ℝ)) (13 / 16) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hQm_in : Qm s ∈ Icc (-(13 / 16 : ℝ)) (13 / 16) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hfp_ge := pairRetained_interior_ge hKm hKcv hsub hτ0 hτ1 hge i j (y := Qp s) (by norm_num : (2 / 3 : ℝ) ∈ Ioo (-1) 1)
      ⟨by linarith [hQp_in.1], by linarith [hQp_in.2]⟩
    have hfm_ge := pairRetained_interior_ge hKm hKcv hsub hτ0 hτ1 hge i j (y := Qm s) (by norm_num : -(2 / 3 : ℝ) ∈ Ioo (-1) 1)
      ⟨by linarith [hQm_in.1], by linarith [hQm_in.2]⟩
    have hfp_le := (pairRetained_bounds hsub i j (2 / 3) (Qp s)).2
    have hfm_le := (pairRetained_bounds hsub i j (-(2 / 3)) (Qm s)).2
    have hqp_ge := hge i (2 / 3) (by norm_num); have hqp_le := volFrac_le_one (sliceInCube_subset_cube hsub i (2 / 3))
    have hqm_ge := hge i (-(2 / 3)) (by norm_num); have hqm_le := volFrac_le_one (sliceInCube_subset_cube hsub i (-(2 / 3)))
    refine ⟨hQp_in, hQm_in, ?_, ?_, ?_, ?_, (hQp s hsI).2.2.2.2.1, (hQm s hsI).2.2.2.2.1, hQdiff_bd s hs⟩
    · rw [(hQp s hsI).2.2.1, le_div_iff₀ (by linarith)]; linarith
    · rw [(hQp s hsI).2.2.1, div_le_iff₀ (by linarith)]; linarith
    · rw [(hQm s hsI).2.2.1, le_div_iff₀ (by linarith)]; linarith
    · rw [(hQm s hsI).2.2.1, div_le_iff₀ (by linarith)]; linarith
  · have hp1 := abs_le.mp (hQp (1 / 8) (by norm_num)).2.2.2.2.2.2
    have hm1 := abs_le.mp (hQm (1 / 8) (by norm_num)).2.2.2.2.2.2
    have hp7 := abs_le.mp (hQp (7 / 8) (by norm_num)).2.2.2.2.2.2
    have hm7 := abs_le.mp (hQm (7 / 8) (by norm_num)).2.2.2.2.2.2
    have hw1 : 0 ≤ (2 / 3 - x) / (4 / 3) := div_nonneg (by linarith [hx.2]) (by norm_num)
    have hw2 : 0 ≤ (x + 2 / 3) / (4 / 3) := div_nonneg (by linarith [hx.1]) (by norm_num)
    have hw12 : (2 / 3 - x) / (4 / 3) + (x + 2 / 3) / (4 / 3) = 1 := by ring
    constructor
    · nlinarith
    · nlinarith


/-! ### Module 6c: 2D Mollification, Mixed Curvature Bound, and Covariance Recovery -/

set_option maxHeartbeats 600000 in
lemma meanH_abs_le_centroid_curv {d : ℕ} {K : Set (Space (d + 2))}
    (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hsub : K ⊆ cube (d + 2))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t))
    (i : Fin (d + 2)) :
    let Δ_i := ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K i t))) ∂Inputs.unifInterval
    |meanH K i| ≤ 300 * |retainedCentroid K i| + 1500 * Δ_i := by
  dsimp only
  have := unifInterval_isProbabilityMeasure
  have hKm : MeasurableSet K := hKcl.measurableSet
  have hmarg := marginal_law_unif_estimates hKcl hsub hτ0 hτ1 hge
  set p := volFrac K
  have hp_ge : 1 - τ ≤ p := hmarg.1
  have hp_le1 : p ≤ 1 := hmarg.2.1
  have hp_pos : 0 < p := by linarith
  let q : ℝ → ℝ := fun t => volFrac (sliceInCube K i t)
  let V : ℝ → ℝ := fun t => -Real.log (q t)
  set Δ_i := ∫ t, (3 * t ^ 2 - 1) * V t ∂Inputs.unifInterval
  have hVcv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) V := negLogSlice_convexOn hKm hKcv hsub i (by linarith) (hge i)
  have hVbd : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ V t ∧ V t ≤ 2 * τ := fun t ht => by
    have hq0 : 0 < q t := lt_of_lt_of_le (by linarith) (hge i t ht)
    have hq1 : q t ≤ 1 := volFrac_le_one (sliceInCube_subset_cube hsub i t)
    exact ⟨neg_nonneg.mpr (Real.log_nonpos hq0.le hq1),
      (neg_log_one_sub_le hτ0.le (by linarith)).trans' (neg_le_neg (Real.log_le_log (by linarith) (hge i t ht)))⟩
  have hhinge := convexOn_hinge_bounds (M := 2 * τ) (by linarith) hVcv hVbd
  set s := derivWithin V (Ioi 0) 0
  let W : ℝ → ℝ := fun t => V t - V 0 - s * t
  obtain ⟨hs_abs, hW_bd, hΔ_nn, _, hW_int_le, _⟩ := hhinge
  have hq0_ge : 1 - τ ≤ q 0 := hge i 0 (by norm_num)
  have hq0_le : q 0 ≤ 1 := volFrac_le_one (sliceInCube_subset_cube hsub i 0)
  have hq0_pos : 0 < q 0 := by linarith
  have hq_meas : Measurable q := measurable_volFrac_slice hKm hsub i
  have hV_int : Integrable V Inputs.unifInterval :=
    Integrable.of_bound
      (by rw [Inputs.unifInterval]; exact ((convexOn_continuousOn_Ioo hVcv).aestronglyMeasurable measurableSet_Ioo).smul_measure _)
      (2 * τ) (ae_unifInterval_mem.mono fun t ht => by rw [Real.norm_eq_abs, abs_of_nonneg (hVbd t ht).1]; exact (hVbd t ht).2)
  have hid_int : Integrable (fun t : ℝ => t) Inputs.unifInterval :=
    (integrable_unifInterval_iff _).mpr (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)
  have hW_int : Integrable W Inputs.unifInterval :=
    (hV_int.sub (integrable_const _)).sub (hid_int.const_mul s)
  -- Pointwise error bound `|q t - q 0 * (1 - s * t)| ≤ 8 * τ * |s| + 2 * W t` on `(-1, 1)`:
  let R : ℝ → ℝ := fun t => q t - q 0 * (1 - s * t)
  have hR_bd : ∀ t ∈ Ioo (-1 : ℝ) 1, |R t| ≤ 8 * τ * |s| + 2 * W t := fun t ht => by
    have hqt_pos : 0 < q t := lt_of_lt_of_le (by linarith) (hge i t ht)
    set u := s * t + W t
    have hu_eq : u = V t - V 0 := by dsimp only [u, W]; ring
    have hu_abs : |u| ≤ 2 * τ := by
      rw [hu_eq, abs_le]; constructor <;> linarith [(hVbd t ht).1, (hVbd t ht).2, (hVbd 0 (by norm_num)).1, (hVbd 0 (by norm_num)).2]
    have hqt_exp : q t = q 0 * Real.exp (-u) := by
      rw [hu_eq, neg_sub, Real.exp_sub]
      dsimp only [V]; rw [Real.exp_neg, Real.exp_neg, Real.exp_log hq0_pos, Real.exp_log hqt_pos]
      field_simp [hq0_pos.ne', hqt_pos.ne']
    have hR_eq : R t = q 0 * ((Real.exp (-u) - (1 - u)) - W t) := by
      dsimp only [R]; rw [hqt_exp]; dsimp only [u]; ring
    have hexp := exp_neg_sub_one_sub_le_sq (by linarith : |u| ≤ 1 / 2)
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hu2 : u ^ 2 ≤ 8 * τ * |s| + W t := by
      have h1 : (s * t + W t) ^ 2 ≤ 2 * (s * t) ^ 2 + 2 * (W t) ^ 2 := by nlinarith [sq_nonneg (s * t - W t)]
      have h2 : (s * t) ^ 2 ≤ s ^ 2 := by
        have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
        rw [mul_pow]; nlinarith [sq_nonneg s]
      have h3 : s ^ 2 ≤ (4 * τ) * |s| := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      have h4 : (W t) ^ 2 ≤ (6 * τ) * W t := by nlinarith [(hW_bd t ht).1, (hW_bd t ht).2]
      dsimp only [u]; nlinarith [(hW_bd t ht).1]
    rw [hR_eq, abs_mul, abs_of_pos hq0_pos]
    calc q 0 * |(Real.exp (-u) - (1 - u)) - W t|
        ≤ 1 * (|Real.exp (-u) - (1 - u)| + |W t|) := by
          refine mul_le_mul hq0_le (abs_sub _ _) (abs_nonneg _) (by norm_num)
      _ ≤ u ^ 2 + W t := by rw [one_mul, abs_of_nonneg (hW_bd t ht).1]; linarith
      _ ≤ 8 * τ * |s| + 2 * W t := by linarith
  have hR_int : Integrable R Inputs.unifInterval :=
    (Integrable.of_bound hq_meas.aestronglyMeasurable 1 (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (volFrac_nonneg _)]; exact volFrac_le_one (sliceInCube_subset_cube hsub i t))).sub
      ((integrable_const (1 : ℝ)).sub (hid_int.const_mul s) |>.const_mul (q 0))
  have hR_abs_int : (∫ t, |R t| ∂Inputs.unifInterval) ≤ 8 * τ * |s| + 4 * Δ_i := by
    calc (∫ t, |R t| ∂Inputs.unifInterval)
        ≤ ∫ t, (8 * τ * |s| + 2 * W t) ∂Inputs.unifInterval :=
          integral_mono_ae hR_int.abs ((integrable_const _).add (hW_int.const_mul 2))
            (ae_unifInterval_mem.mono fun t ht => hR_bd t ht)
      _ = 8 * τ * |s| + 2 * ∫ t, W t ∂Inputs.unifInterval := by
          have huniv : Inputs.unifInterval.real Set.univ = 1 := by simp [Measure.real]
          rw [integral_add (integrable_const _) (hW_int.const_mul 2), integral_const, smul_eq_mul, huniv, one_mul, integral_const_mul]
      _ ≤ 8 * τ * |s| + 4 * Δ_i := by linarith
  -- Bound `|s|` from `p * retainedCentroid K i = ∫ t, q t * t ∂unifInterval`:
  have hmeanY_int : p * retainedCentroid K i = ∫ t, q t * t ∂Inputs.unifInterval := by
    have h1 := integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht))
      id measurable_id ⟨1, fun t ht => abs_le.mpr ht⟩
    have h2 : (∫ y, y i ∂(law (unif K))) = retainedCentroid K i :=
      congrFun (sliceTestVec_id_eq_retainedCentroid hKm hsub) i
    simp only [id_eq] at h1; rw [h2] at h1
    calc p * retainedCentroid K i = p * (p⁻¹ * ∫ t, q t * t ∂Inputs.unifInterval) := by rw [h1]
      _ = ∫ t, q t * t ∂Inputs.unifInterval := by field_simp [hp_pos.ne']
  have hmeanH_int : p * meanH K i = ∫ t, q t * testH t ∂Inputs.unifInterval := by
    have h1 := integral_law_unif_coord hKcl hsub hp_pos i (fun t ht => lt_of_lt_of_le (by linarith) (hge i t ht))
      testH testH_continuous.measurable ⟨20, fun t _ => testH_abs_le t⟩
    change meanH K i = p⁻¹ * ∫ t, q t * testH t ∂Inputs.unifInterval at h1
    calc p * meanH K i = p * (p⁻¹ * ∫ t, q t * testH t ∂Inputs.unifInterval) := by rw [h1]
      _ = ∫ t, q t * testH t ∂Inputs.unifInterval := by field_simp [hp_pos.ne']
  have hq_t_int : Integrable (fun t => q t * t) Inputs.unifInterval :=
    Integrable.of_bound (hq_meas.mul measurable_id).aestronglyMeasurable 1 (ae_unifInterval_mem.mono fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (volFrac_nonneg _)]
      have h1 := volFrac_le_one (sliceInCube_subset_cube hsub i t); have h2 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      nlinarith [volFrac_nonneg (sliceInCube K i t), abs_nonneg t])
  have hq_h_int : Integrable (fun t => q t * testH t) Inputs.unifInterval :=
    Integrable.of_bound (hq_meas.mul testH_continuous.measurable).aestronglyMeasurable 20 (ae_unifInterval_mem.mono fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (volFrac_nonneg _)]
      have h1 := volFrac_le_one (sliceInCube_subset_cube hsub i t); have h2 := testH_abs_le t
      nlinarith [volFrac_nonneg (sliceInCube K i t), abs_nonneg (testH t)])
  have hlin_t : (∫ t, (q 0 * (1 - s * t)) * t ∂Inputs.unifInterval) = -q 0 * s / 3 := by
    have hrew : (fun t : ℝ => (q 0 * (1 - s * t)) * t) = fun t => q 0 * t - (q 0 * s) * t ^ 2 := by ext t; ring
    have ht2 : Integrable (fun t : ℝ => t ^ 2) Inputs.unifInterval :=
      (integrable_unifInterval_iff _).mpr ((continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    rw [hrew, integral_sub (hid_int.const_mul _) (ht2.const_mul _), integral_const_mul, integral_const_mul,
      integral_unifInterval_id, integral_unifInterval_sq]; ring
  have hlin_h : (∫ t, (q 0 * (1 - s * t)) * testH t ∂Inputs.unifInterval) = -q 0 * s / 3 := by
    have hrew : (fun t : ℝ => (q 0 * (1 - s * t)) * testH t) = fun t => q 0 * testH t - (q 0 * s) * (t * testH t) := by ext t; ring
    have hh : Integrable testH Inputs.unifInterval :=
      (integrable_unifInterval_iff _).mpr (testH_continuous.continuousOn.integrableOn_compact isCompact_Icc)
    have hth : Integrable (fun t : ℝ => t * testH t) Inputs.unifInterval :=
      (integrable_unifInterval_iff _).mpr ((continuous_id.mul testH_continuous).continuousOn.integrableOn_compact isCompact_Icc)
    rw [hrew, integral_sub (hh.const_mul _) (hth.const_mul _), integral_const_mul, integral_const_mul,
      testH_integral_zero, testH_integral_mul_id]; ring
  have hRt_int : Integrable (fun t => R t * t) Inputs.unifInterval :=
    Integrable.of_bound ((hq_meas.sub (measurable_const.mul (measurable_const.sub (measurable_const.mul measurable_id)))).mul measurable_id).aestronglyMeasurable
      (1 + q 0 * (1 + |s|)) (ae_unifInterval_mem.mono fun t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        have hqt1 : |q t| ≤ 1 := by rw [abs_of_nonneg (volFrac_nonneg _)]; exact volFrac_le_one (sliceInCube_subset_cube hsub i t)
        have h1 : |R t| ≤ 1 + q 0 * (1 + |s|) := by
          dsimp only [R]; calc |q t - q 0 * (1 - s * t)| ≤ |q t| + |q 0 * (1 - s * t)| := abs_sub _ _
            _ ≤ 1 + q 0 * (1 + |s|) := by
                rw [abs_mul, abs_of_pos hq0_pos]
                have hst : |s * t| ≤ |s| := by rw [abs_mul]; nlinarith [abs_nonneg s]
                have h1st : |1 - s * t| ≤ 1 + |s| := (abs_sub (1 : ℝ) (s * t)).trans (by rw [abs_one]; linarith)
                nlinarith
        nlinarith [abs_nonneg (R t), abs_nonneg t])
  have hdiff_Y : |p * retainedCentroid K i + q 0 * s / 3| ≤ 8 * τ * |s| + 4 * Δ_i := by
    have heq : p * retainedCentroid K i + q 0 * s / 3 = ∫ t, R t * t ∂Inputs.unifInterval := by
      rw [hmeanY_int, ← neg_neg (q 0 * s / 3), show -(q 0 * s / 3) = -q 0 * s / 3 by ring, ← hlin_t, ← sub_eq_add_neg]
      have hlin_int : Integrable (fun t => (q 0 * (1 - s * t)) * t) Inputs.unifInterval := by
        have hrew : (fun t : ℝ => (q 0 * (1 - s * t)) * t) = fun t => q 0 * t - (q 0 * s) * t ^ 2 := by ext t; ring
        rw [hrew]; exact (hid_int.const_mul _).sub
          (((integrable_unifInterval_iff _).mpr ((continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc)).const_mul _)
      rw [← integral_sub hq_t_int hlin_int]; refine integral_congr_ae (Eventually.of_forall fun t => ?_); dsimp only [R]; ring
    rw [heq]
    calc |∫ t, R t * t ∂Inputs.unifInterval|
        ≤ ∫ t, |R t * t| ∂Inputs.unifInterval := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := Inputs.unifInterval) (fun t => R t * t)
      _ ≤ ∫ t, |R t| ∂Inputs.unifInterval := integral_mono_ae hRt_int.abs hR_int.abs (ae_unifInterval_mem.mono fun t ht => by
          dsimp only; rw [abs_mul]; have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩; nlinarith [abs_nonneg (R t)])
      _ ≤ 8 * τ * |s| + 4 * Δ_i := hR_abs_int
  have hs_le : |s| ≤ 7 * (|retainedCentroid K i| + 4 * Δ_i) := by
    have h1 : q 0 * |s| / 3 - p * |retainedCentroid K i| ≤ |p * retainedCentroid K i + q 0 * s / 3| := by
      have htri := abs_sub_abs_le_abs_sub (q 0 * s / 3) (-(p * retainedCentroid K i))
      have ha1 : |q 0 * s / 3| = q 0 * |s| / 3 := by rw [abs_div, abs_mul, abs_of_pos hq0_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have ha2 : |-(p * retainedCentroid K i)| = p * |retainedCentroid K i| := by rw [abs_neg, abs_mul, abs_of_pos hp_pos]
      rw [sub_neg_eq_add, ha1, ha2] at htri; rw [add_comm (q 0 * s / 3)] at htri; linarith
    have h2 : |s| / 6 ≤ q 0 * |s| / 3 := by nlinarith [abs_nonneg s]
    have h3 : p * |retainedCentroid K i| ≤ |retainedCentroid K i| := by nlinarith [abs_nonneg (retainedCentroid K i)]
    nlinarith [abs_nonneg s]
  have hdiff_HY : |p * (meanH K i - retainedCentroid K i)| ≤ 21 * (8 * τ * |s| + 4 * Δ_i) := by
    have heq : p * (meanH K i - retainedCentroid K i) = ∫ t, R t * (testH t - t) ∂Inputs.unifInterval := by
      rw [mul_sub, hmeanH_int, hmeanY_int]
      have hlin_h_int : Integrable (fun t => (q 0 * (1 - s * t)) * testH t) Inputs.unifInterval := by
        have hrew : (fun t : ℝ => (q 0 * (1 - s * t)) * testH t) = fun t => q 0 * testH t - (q 0 * s) * (t * testH t) := by ext t; ring
        rw [hrew]; exact (((integrable_unifInterval_iff _).mpr (testH_continuous.continuousOn.integrableOn_compact isCompact_Icc)).const_mul _).sub
          (((integrable_unifInterval_iff _).mpr ((continuous_id.mul testH_continuous).continuousOn.integrableOn_compact isCompact_Icc)).const_mul _)
      have hlin_t_int : Integrable (fun t => (q 0 * (1 - s * t)) * t) Inputs.unifInterval := by
        have hrew : (fun t : ℝ => (q 0 * (1 - s * t)) * t) = fun t => q 0 * t - (q 0 * s) * t ^ 2 := by ext t; ring
        rw [hrew]; exact (hid_int.const_mul _).sub
          (((integrable_unifInterval_iff _).mpr ((continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc)).const_mul _)
      have hsub1 : (∫ t, q t * testH t ∂Inputs.unifInterval) - (∫ t, q t * t ∂Inputs.unifInterval) =
          (∫ t, (q t * testH t - (q 0 * (1 - s * t)) * testH t) ∂Inputs.unifInterval) -
          (∫ t, (q t * t - (q 0 * (1 - s * t)) * t) ∂Inputs.unifInterval) := by
        rw [integral_sub hq_h_int hlin_h_int, integral_sub hq_t_int hlin_t_int, hlin_h, hlin_t]; ring
      have hsub2 : (∫ t, (q t * testH t - (q 0 * (1 - s * t)) * testH t) ∂Inputs.unifInterval) -
          (∫ t, (q t * t - (q 0 * (1 - s * t)) * t) ∂Inputs.unifInterval) =
          ∫ t, ((q t * testH t - (q 0 * (1 - s * t)) * testH t) - (q t * t - (q 0 * (1 - s * t)) * t)) ∂Inputs.unifInterval :=
        (integral_sub (hq_h_int.sub hlin_h_int) (hq_t_int.sub hlin_t_int)).symm
      rw [hsub1, hsub2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_); dsimp only [R]; ring
    rw [heq]
    have hRh_int : Integrable (fun t => R t * (testH t - t)) Inputs.unifInterval :=
      Integrable.of_bound ((hq_meas.sub (measurable_const.mul (measurable_const.sub (measurable_const.mul measurable_id)))).mul
        (testH_continuous.measurable.sub measurable_id)).aestronglyMeasurable
        (21 * (1 + q 0 * (1 + |s|))) (ae_unifInterval_mem.mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          have hht : |testH t - t| ≤ 21 := (abs_sub _ _).trans (by linarith [testH_abs_le t])
          have hqt1 : |q t| ≤ 1 := by rw [abs_of_nonneg (volFrac_nonneg _)]; exact volFrac_le_one (sliceInCube_subset_cube hsub i t)
          have h1 : |R t| ≤ 1 + q 0 * (1 + |s|) := by
            dsimp only [R]; calc |q t - q 0 * (1 - s * t)| ≤ |q t| + |q 0 * (1 - s * t)| := abs_sub _ _
              _ ≤ 1 + q 0 * (1 + |s|) := by
                  rw [abs_mul, abs_of_pos hq0_pos]
                  have hst : |s * t| ≤ |s| := by rw [abs_mul]; nlinarith [abs_nonneg s]
                  have h1st : |1 - s * t| ≤ 1 + |s| := (abs_sub (1 : ℝ) (s * t)).trans (by rw [abs_one]; linarith)
                  nlinarith
          nlinarith [abs_nonneg (R t), abs_nonneg (testH t - t)])
    calc |∫ t, R t * (testH t - t) ∂Inputs.unifInterval|
        ≤ ∫ t, |R t * (testH t - t)| ∂Inputs.unifInterval := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := Inputs.unifInterval) (fun t => R t * (testH t - t))
      _ ≤ ∫ t, 21 * |R t| ∂Inputs.unifInterval := integral_mono_ae hRh_int.abs (hR_int.abs.const_mul 21)
          (ae_unifInterval_mem.mono fun t ht => by
            dsimp only; rw [abs_mul]
            have hht : |testH t - t| ≤ 21 := (abs_sub _ _).trans (by linarith [testH_abs_le t, (abs_le.mpr ⟨ht.1.le, ht.2.le⟩ : |t| ≤ 1)])
            nlinarith [abs_nonneg (R t)])
      _ = 21 * ∫ t, |R t| ∂Inputs.unifInterval := integral_const_mul _ _
      _ ≤ 21 * (8 * τ * |s| + 4 * Δ_i) := by linarith
  rw [abs_mul, abs_of_pos hp_pos] at hdiff_HY
  have hdiff2 : |meanH K i - retainedCentroid K i| ≤ 42 * (8 * τ * |s| + 4 * Δ_i) := by nlinarith [abs_nonneg (meanH K i - retainedCentroid K i)]
  have htri : |meanH K i| ≤ |retainedCentroid K i| + |meanH K i - retainedCentroid K i| := by
    have := abs_add_le (retainedCentroid K i) (meanH K i - retainedCentroid K i); simpa using this
  nlinarith [abs_nonneg (retainedCentroid K i), abs_nonneg s]


end CubeTV.Proofs.CentroidMove
