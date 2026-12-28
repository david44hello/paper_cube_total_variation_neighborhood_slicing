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

/-! #### Scaled 1D/2D `C^2` Mollifier and Hessian Bounds -/

def psiScaled (δ t : ℝ) : ℝ := δ⁻¹ * mollPsi (t / δ)
def psiScaled' (δ t : ℝ) : ℝ := δ⁻¹ ^ 2 * mollPsi' (t / δ)
def psiScaled'' (δ t : ℝ) : ℝ := δ⁻¹ ^ 3 * mollPsi'' (t / δ)

lemma psiScaled_props {δ : ℝ} (hδ : 0 < δ) :
    (∀ t, 0 ≤ psiScaled δ t) ∧ (∀ t, δ ≤ |t| → psiScaled δ t = 0) ∧
    (∀ t, HasDerivAt (psiScaled δ) (psiScaled' δ t) t) ∧
    (∀ t, HasDerivAt (psiScaled' δ) (psiScaled'' δ t) t) ∧
    Continuous (psiScaled δ) ∧ Continuous (psiScaled' δ) ∧ Continuous (psiScaled'' δ) ∧
    (∀ s t, |psiScaled' δ s - psiScaled' δ t| ≤ (40 * δ⁻¹ ^ 3) * |s - t|) ∧
    (∀ s t, |psiScaled'' δ s - psiScaled'' δ t| ≤ (200 * δ⁻¹ ^ 4) * |s - t|) := by
  obtain ⟨hnn, hzero, _, hhd1, hhd2, hc1, hc2, hc3, hlip1, hlip2⟩ := mollPsi_props
  refine ⟨fun t => mul_nonneg (inv_nonneg.mpr hδ.le) (hnn _),
    fun t ht => by unfold psiScaled; rw [hzero (t / δ) (by rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]; linarith), mul_zero],
    fun t => ?_, fun t => ?_,
    continuous_const.mul (hc1.comp (continuous_id.div_const δ)),
    continuous_const.mul (hc2.comp (continuous_id.div_const δ)),
    continuous_const.mul (hc3.comp (continuous_id.div_const δ)),
    fun s t => ?_, fun s t => ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => x / δ) δ⁻¹ t := by simpa using (hasDerivAt_id t).div_const δ
    have h2 : HasDerivAt (fun x : ℝ => δ⁻¹ * mollPsi (x / δ)) (δ⁻¹ * (mollPsi' (t / δ) * δ⁻¹)) t :=
      by simpa [Function.comp_def] using ((hhd1 (t / δ)).comp t h1).const_mul δ⁻¹
    have heq : δ⁻¹ * (mollPsi' (t / δ) * δ⁻¹) = psiScaled' δ t := by unfold psiScaled'; ring
    rw [heq] at h2; exact h2
  · have h1 : HasDerivAt (fun x : ℝ => x / δ) δ⁻¹ t := by simpa using (hasDerivAt_id t).div_const δ
    have h2 : HasDerivAt (fun x : ℝ => δ⁻¹ ^ 2 * mollPsi' (x / δ)) (δ⁻¹ ^ 2 * (mollPsi'' (t / δ) * δ⁻¹)) t := by
      have h0 := ((hhd2 (t / δ)).comp t h1).const_mul (δ⁻¹ ^ 2)
      simp only [Function.comp_def] at h0; exact h0
    have heq : δ⁻¹ ^ 2 * (mollPsi'' (t / δ) * δ⁻¹) = psiScaled'' δ t := by unfold psiScaled''; ring
    rw [heq] at h2; exact h2
  · unfold psiScaled'
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 2)]
    have h1 := hlip1 (s / δ) (t / δ)
    rw [← sub_div, abs_div, abs_of_pos hδ, div_eq_mul_inv] at h1
    calc δ⁻¹ ^ 2 * |mollPsi' (s / δ) - mollPsi' (t / δ)|
        ≤ δ⁻¹ ^ 2 * (40 * (|s - t| * δ⁻¹)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 40 * δ⁻¹ ^ 3 * |s - t| := by ring
  · unfold psiScaled''
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 3)]
    have h1 := hlip2 (s / δ) (t / δ)
    rw [← sub_div, abs_div, abs_of_pos hδ, div_eq_mul_inv] at h1
    calc δ⁻¹ ^ 3 * |mollPsi'' (s / δ) - mollPsi'' (t / δ)|
        ≤ δ⁻¹ ^ 3 * (200 * (|s - t| * δ⁻¹)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 200 * δ⁻¹ ^ 4 * |s - t| := by ring

def moll2DKernel (V : ℝ × ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ u in (-(29 / 32 : ℝ))..(29 / 32), (∫ v in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₂ (y - v)) * φ₁ (x - u)

lemma moll2DKernel_swap {V : ℝ × ℝ → ℝ} (hVc : ContinuousOn V (Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32)))
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) (x y : ℝ) :
    moll2DKernel V φ₁ φ₂ x y =
      ∫ v in (-(29 / 32 : ℝ))..(29 / 32), (∫ u in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₁ (x - u)) * φ₂ (y - v) := by
  unfold moll2DKernel
  have h1 : ∀ u, (∫ v in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₂ (y - v)) * φ₁ (x - u) =
      ∫ v in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₂ (y - v) * φ₁ (x - u) := fun u => by
    rw [← intervalIntegral.integral_mul_const]
  have h2 : ∀ v, (∫ u in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₁ (x - u)) * φ₂ (y - v) =
      ∫ u in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₂ (y - v) * φ₁ (x - u) := fun v => by
    rw [← intervalIntegral.integral_mul_const]; exact intervalIntegral.integral_congr fun u _ => by ring
  simp_rw [h1, h2]
  have hab : (-(29 / 32 : ℝ)) ≤ 29 / 32 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  let S : Set ℝ := Icc (-(29 / 32 : ℝ)) (29 / 32)
  have hprod_c : ContinuousOn (fun p : ℝ × ℝ => V p * φ₂ (y - p.2) * φ₁ (x - p.1)) (S ×ˢ S) :=
    (hVc.mul (hφ₂.comp (continuous_const.sub continuous_snd)).continuousOn).mul
      (hφ₁.comp (continuous_const.sub continuous_fst)).continuousOn
  have hprod_int : Integrable (Function.uncurry fun u v : ℝ => V (u, v) * φ₂ (y - v) * φ₁ (x - u))
      ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    exact hprod_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact MeasureTheory.integral_integral_swap hprod_int

lemma moll2DKernel_continuous {V : ℝ × ℝ → ℝ}
    (hVc : ContinuousOn V (Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32)))
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    Continuous (fun p : ℝ × ℝ => moll2DKernel V φ₁ φ₂ p.1 p.2) := by
  let S : Set ℝ := Icc (-(29 / 32 : ℝ)) (29 / 32)
  have hab : (-(29 / 32 : ℝ)) ≤ 29 / 32 := by norm_num
  have hrew : (fun p : ℝ × ℝ => moll2DKernel V φ₁ φ₂ p.1 p.2) =
      fun p => ∫ q : ℝ × ℝ, (V q * φ₂ (p.2 - q.2) * φ₁ (p.1 - q.1)) ∂(volume.restrict (S ×ˢ S)) := by
    ext ⟨x, y⟩; unfold moll2DKernel
    simp_rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    rw [show volume.restrict (S ×ˢ S) = (volume.restrict S).prod (volume.restrict S) from (Measure.prod_restrict S S).symm]
    have hprod_c : ContinuousOn (fun q : ℝ × ℝ => V q * φ₂ (y - q.2) * φ₁ (x - q.1)) (S ×ˢ S) :=
      (hVc.mul (hφ₂.comp (continuous_const.sub continuous_snd)).continuousOn).mul
        (hφ₁.comp (continuous_const.sub continuous_fst)).continuousOn
    have hI : Integrable (fun q : ℝ × ℝ => V q * φ₂ (y - q.2) * φ₁ (x - q.1)) ((volume.restrict S).prod (volume.restrict S)) := by
      rw [Measure.prod_restrict]; exact hprod_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (MeasureTheory.integral_prod _ hI).symm
  rw [hrew, continuous_iff_continuousAt]
  intro p₀
  have hK_bd : ∃ C : ℝ, ∀ p ∈ Metric.closedBall p₀ 1, ∀ q ∈ S ×ˢ S,
      ‖V q * φ₂ (p.2 - q.2) * φ₁ (p.1 - q.1)‖ ≤ C := by
    have hcomp : IsCompact (Metric.closedBall p₀ 1 ×ˢ (S ×ˢ S)) :=
      (isCompact_closedBall p₀ 1).prod (isCompact_Icc.prod isCompact_Icc)
    have hc : ContinuousOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => V pq.2 * φ₂ (pq.1.2 - pq.2.2) * φ₁ (pq.1.1 - pq.2.1))
        (Metric.closedBall p₀ 1 ×ˢ (S ×ˢ S)) :=
      ((hVc.comp continuousOn_snd (show MapsTo Prod.snd (Metric.closedBall p₀ 1 ×ˢ (S ×ˢ S)) (S ×ˢ S) from fun _ h => h.2)).mul
        (hφ₂.comp ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))).continuousOn).mul
        (hφ₁.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))).continuousOn
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc
    exact ⟨C, fun p hp q hq => hC (p, q) ⟨hp, hq⟩⟩
  obtain ⟨C, hC⟩ := hK_bd
  have : IsFiniteMeasure (volume.restrict (S ×ˢ S)) := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => C)
    (Filter.Eventually.of_forall fun p => ?_)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds p₀ zero_lt_one) fun p hp =>
      ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc) |>.mono fun q hq => hC p hp q hq)
    (integrable_const C)
    (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc) |>.mono fun q _ =>
      ((continuousAt_const.mul (hφ₂.continuousAt.comp (continuousAt_snd.sub continuousAt_const))).mul
        (hφ₁.continuousAt.comp (continuousAt_fst.sub continuousAt_const))))
  exact (((hVc.mul (hφ₂.comp (continuous_const.sub continuous_snd)).continuousOn).mul
    (hφ₁.comp (continuous_const.sub continuous_fst)).continuousOn).aestronglyMeasurable
    (measurableSet_Icc.prod measurableSet_Icc))

lemma directional_hasDerivAt_of_partials {F Fx Fy : ℝ → ℝ → ℝ}
    (hFx : ∀ x y, HasDerivAt (fun r => F r y) (Fx x y) x)
    (hFy : ∀ x y, HasDerivAt (fun s => F x s) (Fy x y) y)
    (hFxc : Continuous (fun p : ℝ × ℝ => Fx p.1 p.2))
    (hFyc : Continuous (fun p : ℝ × ℝ => Fy p.1 p.2))
    (x y a b t₀ : ℝ) :
    HasDerivAt (fun t => F (x + t * a) (y + t * b))
      (a * Fx (x + t₀ * a) (y + t₀ * b) + b * Fy (x + t₀ * a) (y + t₀ * b)) t₀ := by
  set x₀ := x + t₀ * a; set y₀ := y + t₀ * b
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hM : 0 < |a| + |b| + 1 := by positivity
  have hε' : 0 < ε / (2 * (|a| + |b| + 1)) := by positivity
  have hnx : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y₀), |Fx p.1 p.2 - Fx x₀ y₀| < ε / (2 * (|a| + |b| + 1)) :=
    ((hFxc.continuousAt (x := (x₀, y₀))).eventually (Metric.ball_mem_nhds _ hε')).mono fun p hp => by simpa [Metric.mem_ball, Real.dist_eq] using hp
  have hny : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y₀), |Fy p.1 p.2 - Fy x₀ y₀| < ε / (2 * (|a| + |b| + 1)) :=
    ((hFyc.continuousAt (x := (x₀, y₀))).eventually (Metric.ball_mem_nhds _ hε')).mono fun p hp => by simpa [Metric.mem_ball, Real.dist_eq] using hp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hnx.and hny)
  set η := δ / (|a| + |b| + 1)
  have hη : 0 < η := by positivity
  refine Filter.eventually_of_mem
    (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hη)) self_mem_nhdsWithin)
    fun t ⟨ht, hne⟩ => ?_
  simp only [Metric.mem_ball, Real.dist_eq] at ht ⊢
  set h := t - t₀
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
  have hxt : x + t * a = x₀ + h * a := by dsimp only [x₀, h]; ring
  have hyt : y + t * b = y₀ + h * b := by dsimp only [y₀, h]; ring
  have h1 : F (x₀ + h * a) (y₀ + h * b) - F x₀ (y₀ + h * b) =
      ∫ r in x₀..(x₀ + h * a), Fx r (y₀ + h * b) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => F r (y₀ + h * b))
      (f' := fun r => Fx r (y₀ + h * b)) (fun r _ => hFx r (y₀ + h * b))
      ((hFxc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
  have h2 : F x₀ (y₀ + h * b) - F x₀ y₀ = ∫ s in y₀..(y₀ + h * b), Fy x₀ s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F x₀ s)
      (f' := fun s => Fy x₀ s) (fun s _ => hFy x₀ s)
      ((hFyc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
  have hdiff : F (x + t * a) (y + t * b) - F x₀ y₀ - h * (a * Fx x₀ y₀ + b * Fy x₀ y₀) =
      (∫ r in x₀..(x₀ + h * a), (Fx r (y₀ + h * b) - Fx x₀ y₀)) +
      (∫ s in y₀..(y₀ + h * b), (Fy x₀ s - Fy x₀ y₀)) := by
    rw [hxt, hyt]
    have hsplit : F (x₀ + h * a) (y₀ + h * b) - F x₀ y₀ =
        (F (x₀ + h * a) (y₀ + h * b) - F x₀ (y₀ + h * b)) + (F x₀ (y₀ + h * b) - F x₀ y₀) := by ring
    have hfc1 : Continuous (fun r => Fx r (y₀ + h * b)) := hFxc.comp (continuous_id.prodMk continuous_const)
    have hfc2 : Continuous (fun s => Fy x₀ s) := hFyc.comp (continuous_const.prodMk continuous_id)
    rw [hsplit, h1, h2,
      intervalIntegral.integral_sub (hfc1.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (hfc2.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]; ring
  have hbd_r : ∀ r ∈ uIcc x₀ (x₀ + h * a), |Fx r (y₀ + h * b) - Fx x₀ y₀| ≤ ε / (2 * (|a| + |b| + 1)) := fun r hr => by
    have hrx : |r - x₀| ≤ |h * a| := by
      rcases le_total x₀ (x₀ + h * a) with hle | hle
      · rw [uIcc_of_le hle] at hr; rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith)]; linarith [hr.2]
      · rw [uIcc_of_ge hle] at hr; rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith)]; linarith [hr.1]
    have hdist : dist (r, y₀ + h * b) (x₀, y₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
      have h1' : |h * a| < δ := by rw [abs_mul]; calc |h| * |a| ≤ |h| * (|a| + |b| + 1) := by nlinarith [abs_nonneg h, abs_nonneg b]
        _ < η * (|a| + |b| + 1) := mul_lt_mul_of_pos_right ht hM
        _ = δ := div_mul_cancel₀ δ hM.ne'
      have h2' : |h * b| < δ := by rw [abs_mul]; calc |h| * |b| ≤ |h| * (|a| + |b| + 1) := by nlinarith [abs_nonneg h, abs_nonneg a]
        _ < η * (|a| + |b| + 1) := mul_lt_mul_of_pos_right ht hM
        _ = δ := div_mul_cancel₀ δ hM.ne'
      exact max_lt (hrx.trans_lt h1') h2'
    exact (hball hdist).1.le
  have hbd_s : ∀ s ∈ uIcc y₀ (y₀ + h * b), |Fy x₀ s - Fy x₀ y₀| ≤ ε / (2 * (|a| + |b| + 1)) := fun s hs => by
    have hsy : |s - y₀| ≤ |h * b| := by
      rcases le_total y₀ (y₀ + h * b) with hle | hle
      · rw [uIcc_of_le hle] at hs; rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]
      · rw [uIcc_of_ge hle] at hs; rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1]
    have hdist : dist (x₀, s) (x₀, y₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have h2' : |h * b| < δ := by rw [abs_mul]; calc |h| * |b| ≤ |h| * (|a| + |b| + 1) := by nlinarith [abs_nonneg h, abs_nonneg a]
        _ < η * (|a| + |b| + 1) := mul_lt_mul_of_pos_right ht hM
        _ = δ := div_mul_cancel₀ δ hM.ne'
      exact max_lt hδ (hsy.trans_lt h2')
    exact (hball hdist).2.le
  have hI1 : |∫ r in x₀..(x₀ + h * a), (Fx r (y₀ + h * b) - Fx x₀ y₀)| ≤ (ε / (2 * (|a| + |b| + 1))) * |h * a| := by
    have hfc1 : Continuous (fun r => Fx r (y₀ + h * b) - Fx x₀ y₀) := (hFxc.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    rcases le_total x₀ (x₀ + h * a) with hle | hle
    · calc |∫ r in x₀..(x₀ + h * a), (Fx r (y₀ + h * b) - Fx x₀ y₀)| ≤ ∫ r in x₀..(x₀ + h * a), |Fx r (y₀ + h * b) - Fx x₀ y₀| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _r in x₀..(x₀ + h * a), (ε / (2 * (|a| + |b| + 1))) := intervalIntegral.integral_mono_on hle (hfc1.abs.intervalIntegrable _ _) intervalIntegrable_const fun r hr => hbd_r r (by rwa [uIcc_of_le hle])
        _ = (ε / (2 * (|a| + |b| + 1))) * |h * a| := by rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, abs_of_nonneg (show 0 ≤ h * a by linarith), mul_comm]
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ r in (x₀ + h * a)..x₀, (Fx r (y₀ + h * b) - Fx x₀ y₀)| ≤ ∫ r in (x₀ + h * a)..x₀, |Fx r (y₀ + h * b) - Fx x₀ y₀| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _r in (x₀ + h * a)..x₀, (ε / (2 * (|a| + |b| + 1))) := intervalIntegral.integral_mono_on hle (hfc1.abs.intervalIntegrable _ _) intervalIntegrable_const fun r hr => hbd_r r (by rwa [uIcc_of_ge hle])
        _ = (ε / (2 * (|a| + |b| + 1))) * |h * a| := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_add_cancel_left, abs_of_nonpos (show h * a ≤ 0 by linarith), mul_comm]
  have hI2 : |∫ s in y₀..(y₀ + h * b), (Fy x₀ s - Fy x₀ y₀)| ≤ (ε / (2 * (|a| + |b| + 1))) * |h * b| := by
    have hfc2 : Continuous (fun s => Fy x₀ s - Fy x₀ y₀) := (hFyc.comp (continuous_const.prodMk continuous_id)).sub continuous_const
    rcases le_total y₀ (y₀ + h * b) with hle | hle
    · calc |∫ s in y₀..(y₀ + h * b), (Fy x₀ s - Fy x₀ y₀)| ≤ ∫ s in y₀..(y₀ + h * b), |Fy x₀ s - Fy x₀ y₀| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _s in y₀..(y₀ + h * b), (ε / (2 * (|a| + |b| + 1))) := intervalIntegral.integral_mono_on hle (hfc2.abs.intervalIntegrable _ _) intervalIntegrable_const fun s hs => hbd_s s (by rwa [uIcc_of_le hle])
        _ = (ε / (2 * (|a| + |b| + 1))) * |h * b| := by rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, abs_of_nonneg (show 0 ≤ h * b by linarith), mul_comm]
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ s in (y₀ + h * b)..y₀, (Fy x₀ s - Fy x₀ y₀)| ≤ ∫ s in (y₀ + h * b)..y₀, |Fy x₀ s - Fy x₀ y₀| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _s in (y₀ + h * b)..y₀, (ε / (2 * (|a| + |b| + 1))) := intervalIntegral.integral_mono_on hle (hfc2.abs.intervalIntegrable _ _) intervalIntegrable_const fun s hs => hbd_s s (by rwa [uIcc_of_ge hle])
        _ = (ε / (2 * (|a| + |b| + 1))) * |h * b| := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_add_cancel_left, abs_of_nonpos (show h * b ≤ 0 by linarith), mul_comm]
  have hsl : slope (fun s => F (x + s * a) (y + s * b)) t₀ t - (a * Fx x₀ y₀ + b * Fy x₀ y₀) =
      h⁻¹ * (F (x + t * a) (y + t * b) - F x₀ y₀ - h * (a * Fx x₀ y₀ + b * Fy x₀ y₀)) := by
    have hsub : t - t₀ = h := rfl
    rw [slope_def_field, hsub]; change (F (x + t * a) (y + t * b) - F x₀ y₀) / h - _ = _; field_simp [hh_ne]
  rw [hsl, hdiff, abs_mul, abs_inv]
  have hsum := (abs_add_le _ _).trans (add_le_add hI1 hI2)
  rw [abs_mul, abs_mul] at hsum
  calc |h|⁻¹ * |(∫ r in x₀..(x₀ + h * a), (Fx r (y₀ + h * b) - Fx x₀ y₀)) + (∫ s in y₀..(y₀ + h * b), (Fy x₀ s - Fy x₀ y₀))|
      ≤ |h|⁻¹ * (ε / (2 * (|a| + |b| + 1)) * (|h| * |a|) + ε / (2 * (|a| + |b| + 1)) * (|h| * |b|)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (abs_nonneg _))
    _ = ε * (|a| + |b|) / (2 * (|a| + |b| + 1)) := by field_simp [abs_ne_zero.mpr hh_ne, hM.ne']
    _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg a, abs_nonneg b]

lemma second_deriv_nonneg_of_convex {g g' g'' : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hcv : ConvexOn ℝ (Icc (-r) r) g)
    (hg1 : ∀ t ∈ Icc (-r) r, HasDerivAt g (g' t) t)
    (hg2 : ∀ t ∈ Icc (-r) r, HasDerivAt g' (g'' t) t)
    (hg''c : ContinuousOn g'' (Icc (-r) r)) :
    0 ≤ g'' 0 := by
  by_contra hneg
  push Not at hneg
  have h0in : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hcont0 : ContinuousAt g'' 0 := hg''c.continuousAt (Icc_mem_nhds (by linarith) hr)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont0 (-(g'' 0) / 2) (by linarith)
  set h := min (r / 2) (δ / 2)
  have hh : 0 < h := lt_min (by linarith) (by linarith)
  have hhr : h ≤ r := (min_le_left _ _).trans (by linarith)
  have hneg_s : ∀ s ∈ Icc (-h) h, g'' s ≤ g'' 0 / 2 := fun s hs => by
    have hlt : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have h2 := min_le_right (r / 2) (δ / 2)
      constructor <;> linarith [hs.1, hs.2]
    have h1 := hball hlt; rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
  have hstep1 : ∀ u ∈ Icc (0 : ℝ) h, g' u - g' (-u) ≤ u * g'' 0 := fun u hu => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g') (f' := g'') (a := -u) (b := u)
      (fun s hs => hg2 s (by rw [uIcc_of_le (by linarith [hu.1])] at hs; exact ⟨by linarith [hs.1, hu.2], by linarith [hs.2, hu.2]⟩))
      ((hg''c.mono (Icc_subset_Icc (by linarith [hu.2]) (by linarith [hu.2]))) |>.intervalIntegrable_of_Icc (by linarith [hu.1]))
    rw [← hftc]
    calc (∫ s in (-u)..u, g'' s) ≤ ∫ _s in (-u)..u, (g'' 0 / 2) :=
          intervalIntegral.integral_mono_on (by linarith [hu.1])
            ((hg''c.mono (Icc_subset_Icc (by linarith [hu.2]) (by linarith [hu.2]))) |>.intervalIntegrable_of_Icc (by linarith [hu.1]))
            intervalIntegrable_const fun s hs => hneg_s s ⟨by linarith [hs.1, hu.2], by linarith [hs.2, hu.2]⟩
      _ = u * g'' 0 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hGderiv : ∀ u ∈ Icc (0 : ℝ) h, HasDerivAt (fun t => g t + g (-t)) (g' u - g' (-u)) u := fun u hu => by
    have h1 := hg1 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 : HasDerivAt (fun t => g (-t)) (-g' (-u)) u := by
      have hc := (hg1 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).comp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using hc
    have hsum := h1.add h2
    rwa [← sub_eq_add_neg] at hsum
  have hG'c : ContinuousOn (fun u => g' u - g' (-u)) (Icc (0 : ℝ) h) := by
    have h1 : ContinuousOn g' (Icc (-h) h) := fun s hs => (hg2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
    exact (h1.mono (Icc_subset_Icc (by linarith) le_rfl)).sub
      (h1.comp continuousOn_neg fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g t + g (-t))
    (f' := fun u => g' u - g' (-u)) (a := (0 : ℝ)) (b := h)
    (fun u hu => hGderiv u (by rwa [uIcc_of_le hh.le] at hu))
    ((hG'c).intervalIntegrable_of_Icc hh.le)
  have hneg_tot : g h + g (-h) - 2 * g 0 < 0 := by
    have hle : g h + g (-h) - (g 0 + g (-0)) ≤ ∫ u in (0 : ℝ)..h, (u * g'' 0) := by
      rw [← hftc2]
      exact intervalIntegral.integral_mono_on hh.le
        ((hG'c).intervalIntegrable_of_Icc hh.le)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 h) hstep1
    have hval : (∫ u in (0 : ℝ)..h, (u * g'' 0)) = h ^ 2 / 2 * g'' 0 := by
      rw [intervalIntegral.integral_mul_const, integral_id]; ring
    rw [neg_zero, hval] at hle
    have hpos2 : 0 < h ^ 2 / 2 := by positivity
    nlinarith
  have hmid := hcv.2 (show h ∈ Icc (-r) r from ⟨by linarith, hhr⟩)
    (show -h ∈ Icc (-r) r from ⟨by linarith, by linarith⟩) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * h + (1 / 2) * (-h) = 0 by ring] at hmid
  linarith

lemma moll1D_eq_avg {G : ℝ → ℝ} (hGc : ContinuousOn G (Icc (-(29 / 32 : ℝ)) (29 / 32)))
    {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 64) (hx : x ∈ Icc (-(7 / 8 : ℝ)) (7 / 8)) :
    (∫ u in (-(29 / 32 : ℝ))..(29 / 32), G u * psiScaled δ (x - u)) =
      ∫ r in (-1 : ℝ)..1, G (x - δ * r) * mollPsi r := by
  obtain ⟨_, hzero, _, _, hc, _, _, _, _⟩ := psiScaled_props hδ0
  have hI : IntervalIntegrable (fun u => G u * psiScaled δ (x - u)) volume (-(29 / 32 : ℝ)) (29 / 32) :=
    ((hGc.mul (hc.comp (continuous_const.sub continuous_id)).continuousOn)).intervalIntegrable_of_Icc (by norm_num)
  have hx1 : -(29 / 32 : ℝ) ≤ x - δ := by linarith [hx.1]
  have hx2 : x + δ ≤ 29 / 32 := by linarith [hx.2]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ⟨le_rfl, by norm_num⟩)
      (by rw [uIcc_of_le (by norm_num)]; exact ⟨hx1, by linarith⟩)))
    (hI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ⟨hx1, by linarith⟩)
      (by rw [uIcc_of_le (by norm_num)]; exact ⟨by norm_num, le_rfl⟩)))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ⟨hx1, by linarith⟩)
      (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, hx2⟩)))
    (hI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, hx2⟩)
      (by rw [uIcc_of_le (by norm_num)]; exact ⟨by norm_num, le_rfl⟩)))
  have hzL : (∫ u in (-(29 / 32 : ℝ))..(x - δ), G u * psiScaled δ (x - u)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => by
      rw [uIcc_of_le hx1] at hu; rw [hzero (x - u) (by rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.2]), mul_zero]]
    simp
  have hzR : (∫ u in (x + δ)..(29 / 32 : ℝ), G u * psiScaled δ (x - u)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => by
      rw [uIcc_of_le hx2] at hu; rw [hzero (x - u) (by rw [abs_of_nonpos (by linarith [hu.1])]; linarith [hu.1]), mul_zero]]
    simp
  rw [← hsplit1, ← hsplit2, hzL, hzR, zero_add, add_zero]
  -- Change variables `u = x - δ * r`, `r ∈ [-1, 1]`:
  have hcov := intervalIntegral.integral_comp_sub_left (fun t => G t * psiScaled δ (x - t)) x (a := -δ) (b := δ)
  have hcov2 := intervalIntegral.integral_comp_mul_left (fun t => G (x - t) * psiScaled δ t) (a := (-1 : ℝ)) (b := 1) hδ0.ne'
  simp only [sub_sub_cancel, mul_neg, mul_one] at hcov hcov2
  have hrew : (∫ t in (-δ)..δ, G (x - t) * psiScaled δ t) = δ * ∫ r in (-1 : ℝ)..1, G (x - δ * r) * psiScaled δ (δ * r) := by
    have := hcov2; rw [smul_eq_mul] at this
    calc (∫ t in (-δ)..δ, G (x - t) * psiScaled δ t) = δ * (δ⁻¹ * ∫ t in (-δ)..δ, G (x - t) * psiScaled δ t) := by field_simp [hδ0.ne']
      _ = δ * ∫ r in (-1 : ℝ)..1, G (x - δ * r) * psiScaled δ (δ * r) := by rw [this]
  have hsimp : (∫ u in (x - δ)..(x + δ), G u * psiScaled δ (x - u)) = ∫ t in (-δ)..δ, G (x - t) * psiScaled δ t := by
    rw [show x + δ = x - (-δ) by ring, ← hcov]
  rw [hsimp, hrew, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  unfold psiScaled; field_simp [hδ0.ne']

set_option maxHeartbeats 800000 in
lemma moll2D_basic {V : ℝ × ℝ → ℝ} {M δ : ℝ} (hM : 0 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 64)
    (hVcv : ConvexOn ℝ (Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) V)
    (hVbd : ∀ p ∈ Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16), 0 ≤ V p ∧ V p ≤ M) :
    let U := moll2DKernel V (psiScaled δ) (psiScaled δ)
    let Ux := moll2DKernel V (psiScaled' δ) (psiScaled δ)
    let Uy := moll2DKernel V (psiScaled δ) (psiScaled' δ)
    let Uxx := moll2DKernel V (psiScaled'' δ) (psiScaled δ)
    let Uyy := moll2DKernel V (psiScaled δ) (psiScaled'' δ)
    let Uxy := moll2DKernel V (psiScaled' δ) (psiScaled' δ)
    (∀ x ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), ∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8),
      0 ≤ U x y ∧ U x y ≤ M ∧ |U x y - V (x, y)| ≤ 64 * M * δ) ∧
    (∀ x y, HasDerivAt (fun r => U r y) (Ux x y) x ∧ HasDerivAt (fun s => U x s) (Uy x y) y ∧
      HasDerivAt (fun r => Ux r y) (Uxx x y) x ∧ HasDerivAt (fun s => Ux x s) (Uxy x y) y ∧
      HasDerivAt (fun r => Uy r y) (Uxy x y) x ∧ HasDerivAt (fun s => Uy x s) (Uyy x y) y) ∧
    (Continuous (fun p : ℝ × ℝ => Uxx p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ => Uyy p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ => Uxy p.1 p.2)) ∧
    (∀ x ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), ∀ y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), ∀ a b : ℝ,
      0 ≤ a ^ 2 * Uxx x y + 2 * a * b * Uxy x y + b ^ 2 * Uyy x y) ∧
    (∀ x ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), (∫ y in (-(13 / 16 : ℝ))..(13 / 16), Uyy x y) ≤ 32 * M) := by
  dsimp only
  let S : Set ℝ := Icc (-(29 / 32 : ℝ)) (29 / 32)
  have hVc : ContinuousOn V (S ×ˢ S) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    refine ⟨ε / (64 * M + 1), by positivity, fun q hq hd => ?_⟩
    rw [Real.dist_eq]; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have hlip := convexOn_2d_lipschitz hM hVcv hVbd hp hq
    have h1 : |q.1 - p.1| < ε / (64 * M + 1) := lt_of_le_of_lt (le_max_left _ _) hd
    have h2 : |q.2 - p.2| < ε / (64 * M + 1) := lt_of_le_of_lt (le_max_right _ _) hd
    have h3 : 32 * M * (|q.1 - p.1| + |q.2 - p.2|) ≤ 64 * M * (ε / (64 * M + 1)) := by nlinarith
    have h4 : 64 * M * (ε / (64 * M + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨hnn, _, hhd1, hhd2, hc0, hc1, hc2, hlip1, hlip2⟩ := psiScaled_props hδ0
  obtain ⟨hψnn, _, hψ1, _, _, hψc, _, _, _, _⟩ := mollPsi_props
  let U := moll2DKernel V (psiScaled δ) (psiScaled δ)
  let Ux := moll2DKernel V (psiScaled' δ) (psiScaled δ)
  let Uy := moll2DKernel V (psiScaled δ) (psiScaled' δ)
  let Uxx := moll2DKernel V (psiScaled'' δ) (psiScaled δ)
  let Uyy := moll2DKernel V (psiScaled δ) (psiScaled'' δ)
  let Uxy := moll2DKernel V (psiScaled' δ) (psiScaled' δ)
  -- Express `U x y` as an average over `[-1, 1]^2` for `x, y ∈ [-7/8, 7/8]`:
  have hU_avg : ∀ x ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), ∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8),
      U x y = ∫ r in (-1 : ℝ)..1, (∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) * mollPsi r := by
    intro x hx y hy
    have hG_c : ContinuousOn (fun u => ∫ v in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * psiScaled δ (y - v)) S := by
      have hrew : (fun u => ∫ v in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * psiScaled δ (y - v)) =
          fun u => ∫ v in S, V (u, v) * psiScaled δ (y - v) := by
        ext u; rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      rw [hrew, Metric.continuousOn_iff]
      intro u₀ hu₀ ε hε
      obtain ⟨Cψ, hCψ⟩ := (isCompact_Icc (a := -(29 / 32 : ℝ)) (b := 29 / 32)).exists_bound_of_continuousOn (hc0.comp ((continuous_const (y := y)).sub continuous_id)).continuousOn
      set Kψ := max Cψ 0 + 1
      have hKψ : 0 < Kψ := by positivity
      refine ⟨ε / (64 * (M + 1) * Kψ), by positivity, fun u hu hd => ?_⟩
      rw [Real.dist_eq] at hd ⊢
      have hI : ∀ w ∈ S, IntegrableOn (fun v => V (w, v) * psiScaled δ (y - v)) S volume := fun w hw =>
        ((hVc.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hw, hv⟩).mul
          (hc0.comp (continuous_const.sub continuous_id)).continuousOn).integrableOn_compact isCompact_Icc
      rw [← integral_sub (hI u hu) (hI u₀ hu₀)]
      calc |∫ v in S, (V (u, v) * psiScaled δ (y - v) - V (u₀, v) * psiScaled δ (y - v))|
          ≤ ∫ v in S, |V (u, v) * psiScaled δ (y - v) - V (u₀, v) * psiScaled δ (y - v)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict S) (fun v => V (u, v) * psiScaled δ (y - v) - V (u₀, v) * psiScaled δ (y - v))
        _ ≤ ∫ _v in S, (32 * M * |u - u₀| * Kψ) := setIntegral_mono_on ((hI u hu).sub (hI u₀ hu₀)).abs
            (integrableOn_const (hs := by simp [S])) measurableSet_Icc fun v hv => by
              rw [← sub_mul, abs_mul]
              have hlip := convexOn_2d_lipschitz hM hVcv hVbd (show (u₀, v) ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32) from ⟨hu₀, hv⟩) (show (u, v) ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32) from ⟨hu, hv⟩)
              simp only [sub_self, abs_zero, add_zero] at hlip
              have hψb : |psiScaled δ (y - v)| ≤ Kψ := by
                have h0 : |psiScaled δ (y - v)| ≤ Cψ := by simpa [Real.norm_eq_abs] using hCψ v hv
                dsimp only [Kψ]; linarith [le_max_left Cψ 0]
              exact mul_le_mul hlip hψb (abs_nonneg _) (by positivity)
        _ = (29 / 16 : ℝ) * (32 * M * |u - u₀| * Kψ) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num [S]
        _ < ε := by
            have h1 : (29 / 16 : ℝ) * (32 * M * |u - u₀| * Kψ) ≤ 64 * (M + 1) * Kψ * |u - u₀| := by
              have hM0 : 0 ≤ M * |u - u₀| := by positivity
              nlinarith [mul_nonneg hM0 hKψ.le, mul_nonneg (abs_nonneg (u - u₀)) hKψ.le]
            have h2 : 64 * (M + 1) * Kψ * |u - u₀| < 64 * (M + 1) * Kψ * (ε / (64 * (M + 1) * Kψ)) :=
              mul_lt_mul_of_pos_left hd (by positivity)
            rw [mul_div_cancel₀ ε (by positivity)] at h2; linarith
    unfold U moll2DKernel
    rw [moll1D_eq_avg hG_c hδ0 hδ1 hx]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hxr : x - δ * r ∈ S := ⟨by nlinarith [hx.1, hr.2], by nlinarith [hx.2, hr.1]⟩
    have hVr : ContinuousOn (fun v => V (x - δ * r, v)) S :=
      hVc.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hxr, hv⟩
    rw [moll1D_eq_avg hVr hδ0 hδ1 hy]
  have havg_inner_cont : ∀ (x y : ℝ), x ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) → y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) →
      ContinuousOn (fun r => ∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) (Icc (-1 : ℝ) 1) := by
    intro x y hx hy
    have hpt : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (x - δ * r, y - δ * s) ∈ S ×ˢ S := fun r hr s hs =>
      ⟨⟨by nlinarith [hx.1, hr.2], by nlinarith [hx.2, hr.1]⟩, ⟨by nlinarith [hy.1, hs.2], by nlinarith [hy.2, hs.1]⟩⟩
    rw [Metric.continuousOn_iff]; intro r₀ hr₀ ε hε
    obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψc.continuousOn
    set Kψ := max Cψ 0 + 1
    refine ⟨ε / (64 * (M + 1) * δ * Kψ + 1), by positivity, fun r hr hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hIc : ∀ w ∈ Icc (-1 : ℝ) 1, IntervalIntegrable (fun s => V (x - δ * w, y - δ * s) * mollPsi s) volume (-1) 1 := fun w hw =>
      (((hVc.comp (continuousOn_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn)
        fun s hs => hpt w hw s hs).mul hψc.continuousOn)).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub (hIc r hr) (hIc r₀ hr₀)]
    calc |∫ s in (-1 : ℝ)..1, (V (x - δ * r, y - δ * s) * mollPsi s - V (x - δ * r₀, y - δ * s) * mollPsi s)|
        ≤ ∫ s in (-1 : ℝ)..1, |V (x - δ * r, y - δ * s) * mollPsi s - V (x - δ * r₀, y - δ * s) * mollPsi s| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _s in (-1 : ℝ)..1, (32 * M * (δ * |r - r₀|) * Kψ) :=
          intervalIntegral.integral_mono_on (by norm_num) ((hIc r hr).sub (hIc r₀ hr₀)).abs intervalIntegrable_const fun s hs => by
            rw [← sub_mul, abs_mul]
            have hlip := convexOn_2d_lipschitz hM hVcv hVbd (hpt r₀ hr₀ s hs) (hpt r hr s hs)
            simp only [sub_self, abs_zero, add_zero] at hlip
            have hsub : |(x - δ * r) - (x - δ * r₀)| = δ * |r - r₀| := by
              rw [show (x - δ * r) - (x - δ * r₀) = -δ * (r - r₀) by ring, abs_mul, abs_neg, abs_of_pos hδ0]
            rw [hsub] at hlip
            have hψb : |mollPsi s| ≤ Kψ := by have := hCψ s hs; simp only [Real.norm_eq_abs] at this; linarith [le_max_left Cψ 0]
            exact mul_le_mul hlip hψb (abs_nonneg _) (by positivity)
      _ = 64 * M * δ * Kψ * |r - r₀| := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ < ε := by
          have h1 : 64 * M * δ * Kψ * |r - r₀| ≤ (64 * (M + 1) * δ * Kψ + 1) * |r - r₀| := by
            have hKψ0 : 0 ≤ Kψ := by positivity
            have hM0 : 0 ≤ M * δ * |r - r₀| := by positivity
            nlinarith [mul_nonneg hM0 hKψ0, mul_nonneg (mul_nonneg hδ0.le (abs_nonneg (r - r₀))) hKψ0, abs_nonneg (r - r₀)]
          have h2 := mul_lt_mul_of_pos_left hd (show 0 < 64 * (M + 1) * δ * Kψ + 1 by positivity)
          rw [mul_div_cancel₀ ε (by positivity)] at h2; linarith
  have hU_props : ∀ x ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), ∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8),
      0 ≤ U x y ∧ U x y ≤ M ∧ |U x y - V (x, y)| ≤ 64 * M * δ := by
    intro x hx y hy
    rw [hU_avg x hx y hy]
    have hpt : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
        (x - δ * r, y - δ * s) ∈ S ×ˢ S := fun r hr s hs =>
      ⟨⟨by nlinarith [hx.1, hr.2], by nlinarith [hx.2, hr.1]⟩, ⟨by nlinarith [hy.1, hs.2], by nlinarith [hy.2, hs.1]⟩⟩
    have hinner_c := havg_inner_cont x y hx hy
    have hinner_bd : ∀ r ∈ Icc (-1 : ℝ) 1,
        0 ≤ (∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) ∧
        (∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) ≤ M ∧
        |(∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) - V (x, y)| ≤ 64 * M * δ := by
      intro r hr
      have hIc : IntervalIntegrable (fun s => V (x - δ * r, y - δ * s) * mollPsi s) volume (-1) 1 :=
        (((hVc.comp (continuousOn_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn)
          fun s hs => hpt r hr s hs).mul hψc.continuousOn)).intervalIntegrable_of_Icc (by norm_num)
      have hS15 : ∀ s ∈ Icc (-1 : ℝ) 1, (x - δ * r, y - δ * s) ∈ Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16) := fun s hs =>
        ⟨⟨by linarith [(hpt r hr s hs).1.1], by linarith [(hpt r hr s hs).1.2]⟩,
         ⟨by linarith [(hpt r hr s hs).2.1], by linarith [(hpt r hr s hs).2.2]⟩⟩
      refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun s hs => mul_nonneg (hVbd _ (hS15 s hs)).1 (hψnn s), ?_, ?_⟩
      · calc (∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s)
            ≤ ∫ s in (-1 : ℝ)..1, M * mollPsi s := intervalIntegral.integral_mono_on (by norm_num) hIc
                (hψc.intervalIntegrable _ _ |>.const_mul M) fun s hs => mul_le_mul_of_nonneg_right (hVbd _ (hS15 s hs)).2 (hψnn s)
          _ = M := by rw [intervalIntegral.integral_const_mul, hψ1, mul_one]
      · have heq : (∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) - V (x, y) =
            ∫ s in (-1 : ℝ)..1, (V (x - δ * r, y - δ * s) - V (x, y)) * mollPsi s := by
          have h1 : V (x, y) = ∫ s in (-1 : ℝ)..1, V (x, y) * mollPsi s := by rw [intervalIntegral.integral_const_mul, hψ1, mul_one]
          conv_lhs => rw [h1]
          rw [← intervalIntegral.integral_sub hIc ((hψc.intervalIntegrable _ _).const_mul _)]
          exact intervalIntegral.integral_congr fun s _ => (sub_mul _ _ _).symm
        rw [heq]
        calc |∫ s in (-1 : ℝ)..1, (V (x - δ * r, y - δ * s) - V (x, y)) * mollPsi s|
            ≤ ∫ s in (-1 : ℝ)..1, |(V (x - δ * r, y - δ * s) - V (x, y)) * mollPsi s| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ s in (-1 : ℝ)..1, (64 * M * δ) * mollPsi s := intervalIntegral.integral_mono_on (by norm_num)
              (hIc.sub ((hψc.intervalIntegrable _ _).const_mul _) |>.congr (fun s _ => by ring) |>.abs)
              ((hψc.intervalIntegrable _ _).const_mul _) fun s hs => by
                rw [abs_mul, abs_of_nonneg (hψnn s)]
                have hlip := convexOn_2d_lipschitz hM hVcv hVbd (⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩ : (x, y) ∈ S ×ˢ S) (hpt r hr s hs)
                have h1 : |(x - δ * r) - x| ≤ δ := by rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hδ0]; nlinarith [abs_le.mpr hr]
                have h2 : |(y - δ * s) - y| ≤ δ := by rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hδ0]; nlinarith [abs_le.mpr hs]
                have h3 : 32 * M * (|(x - δ * r) - x| + |(y - δ * s) - y|) ≤ 64 * M * δ := by nlinarith [h1, h2]
                exact mul_le_mul_of_nonneg_right (hlip.trans h3) (hψnn s)
          _ = 64 * M * δ := by rw [intervalIntegral.integral_const_mul, hψ1, mul_one]
    have houter_I : IntervalIntegrable (fun r => (∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) * mollPsi r) volume (-1) 1 :=
      ((hinner_c.mul hψc.continuousOn)).intervalIntegrable_of_Icc (by norm_num)
    refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun r hr => mul_nonneg (hinner_bd r hr).1 (hψnn r), ?_, ?_⟩
    · calc (∫ r in (-1 : ℝ)..1, (∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) * mollPsi r)
          ≤ ∫ r in (-1 : ℝ)..1, M * mollPsi r := intervalIntegral.integral_mono_on (by norm_num) houter_I
              ((hψc.intervalIntegrable _ _).const_mul M) fun r hr => mul_le_mul_of_nonneg_right (hinner_bd r hr).2.1 (hψnn r)
        _ = M := by rw [intervalIntegral.integral_const_mul, hψ1, mul_one]
    · have heq : (∫ r in (-1 : ℝ)..1, (∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) * mollPsi r) - V (x, y) =
          ∫ r in (-1 : ℝ)..1, ((∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) - V (x, y)) * mollPsi r := by
        have h1 : V (x, y) = ∫ r in (-1 : ℝ)..1, V (x, y) * mollPsi r := by rw [intervalIntegral.integral_const_mul, hψ1, mul_one]
        conv_lhs => rw [h1]
        rw [← intervalIntegral.integral_sub houter_I ((hψc.intervalIntegrable _ _).const_mul _)]
        exact intervalIntegral.integral_congr fun r _ => (sub_mul _ _ _).symm
      rw [heq]
      calc |∫ r in (-1 : ℝ)..1, ((∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) - V (x, y)) * mollPsi r|
          ≤ ∫ r in (-1 : ℝ)..1, |((∫ s in (-1 : ℝ)..1, V (x - δ * r, y - δ * s) * mollPsi s) - V (x, y)) * mollPsi r| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ r in (-1 : ℝ)..1, (64 * M * δ) * mollPsi r := intervalIntegral.integral_mono_on (by norm_num)
            (houter_I.sub ((hψc.intervalIntegrable _ _).const_mul _) |>.congr (fun r _ => by ring) |>.abs)
            ((hψc.intervalIntegrable _ _).const_mul _) fun r hr => by
              rw [abs_mul, abs_of_nonneg (hψnn r)]; exact mul_le_mul_of_nonneg_right (hinner_bd r hr).2.2 (hψnn r)
        _ = 64 * M * δ := by rw [intervalIntegral.integral_const_mul, hψ1, mul_one]
  -- Convexity of `U` on `[-7/8, 7/8]^2`:
  have hU_cv : ConvexOn ℝ (Icc (-(7 / 8 : ℝ)) (7 / 8) ×ˢ Icc (-(7 / 8 : ℝ)) (7 / 8)) (fun p => U p.1 p.2) := by
    refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), fun p hp q hq c₁ c₂ hc₁ hc₂ hc12 => ?_⟩
    have hpq : c₁ • p + c₂ • q ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) ×ˢ Icc (-(7 / 8 : ℝ)) (7 / 8) :=
      ((convex_Icc _ _).prod (convex_Icc _ _)) hp hq hc₁ hc₂ hc12
    simp only [smul_eq_mul]
    rw [hU_avg _ hpq.1 _ hpq.2, hU_avg _ hp.1 _ hp.2, hU_avg _ hq.1 _ hq.2]
    have hIc : ∀ w : ℝ × ℝ, w ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) ×ˢ Icc (-(7 / 8 : ℝ)) (7 / 8) →
        ∀ r ∈ Icc (-1 : ℝ) 1, IntervalIntegrable (fun s => V (w.1 - δ * r, w.2 - δ * s) * mollPsi s) volume (-1) 1 := fun w hw r hr =>
      (((hVc.comp (continuousOn_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn)
        fun s (hs : s ∈ Icc (-1 : ℝ) 1) => by
          have hδr : |δ * r| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos hδ0]; nlinarith [abs_le.mpr hr]
          have hδs : |δ * s| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos hδ0]; nlinarith [abs_le.mpr hs]
          change (w.1 - δ * r, w.2 - δ * s) ∈ S ×ˢ S
          exact ⟨⟨by linarith [(abs_le.mp hδr).2, hw.1.1], by linarith [(abs_le.mp hδr).1, hw.1.2]⟩,
            ⟨by linarith [(abs_le.mp hδs).2, hw.2.1], by linarith [(abs_le.mp hδs).1, hw.2.2]⟩⟩).mul hψc.continuousOn)).intervalIntegrable_of_Icc (by norm_num)
    have hOutI : ∀ w : ℝ × ℝ, w ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) ×ˢ Icc (-(7 / 8 : ℝ)) (7 / 8) →
        IntervalIntegrable (fun r => (∫ s in (-1 : ℝ)..1, V (w.1 - δ * r, w.2 - δ * s) * mollPsi s) * mollPsi r) volume (-1) 1 := fun w hw =>
      (((havg_inner_cont w.1 w.2 hw.1 hw.2).mul hψc.continuousOn)).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hOutI p hp).const_mul c₁) ((hOutI q hq).const_mul c₂)]
    refine intervalIntegral.integral_mono_on (by norm_num) (hOutI _ hpq) (((hOutI p hp).const_mul c₁).add ((hOutI q hq).const_mul c₂)) fun r hr => ?_
    have hlin : c₁ * ((∫ s in (-1 : ℝ)..1, V (p.1 - δ * r, p.2 - δ * s) * mollPsi s) * mollPsi r) +
        c₂ * ((∫ s in (-1 : ℝ)..1, V (q.1 - δ * r, q.2 - δ * s) * mollPsi s) * mollPsi r) =
        (∫ s in (-1 : ℝ)..1, (c₁ * V (p.1 - δ * r, p.2 - δ * s) + c₂ * V (q.1 - δ * r, q.2 - δ * s)) * mollPsi s) * mollPsi r := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul]; congr 1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hIc p hp r hr).const_mul c₁) ((hIc q hq r hr).const_mul c₂)]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [hlin]
    refine mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_on (by norm_num) (hIc _ hpq r hr)
      (((hIc p hp r hr).const_mul c₁).add ((hIc q hq r hr).const_mul c₂) |>.congr fun s _ => by ring) fun s hs => ?_) (hψnn r)
    refine mul_le_mul_of_nonneg_right ?_ (hψnn s)
    have h1 : (p.1 - δ * r, p.2 - δ * s) ∈ Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16) :=
      ⟨⟨by nlinarith [hp.1.1, hr.2], by nlinarith [hp.1.2, hr.1]⟩, ⟨by nlinarith [hp.2.1, hs.2], by nlinarith [hp.2.2, hs.1]⟩⟩
    have h2 : (q.1 - δ * r, q.2 - δ * s) ∈ Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16) :=
      ⟨⟨by nlinarith [hq.1.1, hr.2], by nlinarith [hq.1.2, hr.1]⟩, ⟨by nlinarith [hq.2.1, hs.2], by nlinarith [hq.2.2, hs.1]⟩⟩
    have hcv := hVcv.2 h1 h2 hc₁ hc₂ hc12
    have hpt_eq : c₁ • (p.1 - δ * r, p.2 - δ * s) + c₂ • (q.1 - δ * r, q.2 - δ * s) =
        ((c₁ • p + c₂ • q).1 - δ * r, (c₁ • p + c₂ • q).2 - δ * s) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination -(δ * r) * hc12
      · linear_combination -(δ * s) * hc12
    rw [hpt_eq] at hcv; simpa [smul_eq_mul] using hcv
  -- Partial derivatives of `U`, `Ux`, `Uy` via `hasDerivAt_conv_of_lipschitz_deriv`:
  have hderiv_x : ∀ (φ₁ φ₁' φ₂ : ℝ → ℝ) (L₁ : ℝ), 0 ≤ L₁ →
      (∀ t, HasDerivAt φ₁ (φ₁' t) t) → Continuous φ₁' → (∀ s t, |φ₁' s - φ₁' t| ≤ L₁ * |s - t|) →
      Continuous φ₂ → ∀ x y,
      HasDerivAt (fun r => moll2DKernel V φ₁ φ₂ r y) (moll2DKernel V φ₁' φ₂ x y) x := by
    intro φ₁ φ₁' φ₂ L₁ hL₁ hφ₁ hφ₁'c hφ₁'lip hφ₂ x y
    let clamp : ℝ → ℝ := fun u => max (-(29 / 32 : ℝ)) (min (29 / 32) u)
    have hcl_mem : ∀ u, clamp u ∈ S := fun u => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hcl_eq : ∀ u ∈ S, clamp u = u := fun u hu => by dsimp only [clamp]; rw [min_eq_right hu.2, max_eq_right hu.1]
    have hcl_c : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    let F : ℝ → ℝ := fun u => ∫ v in (-(29 / 32 : ℝ))..(29 / 32), V (clamp u, v) * φ₂ (y - v)
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ₂.comp (continuous_const.sub continuous_id)).continuousOn
    have hFc : Continuous F := by
      have hF_on : ContinuousOn (fun u => ∫ v in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₂ (y - v)) S := by
        rw [Metric.continuousOn_iff]; intro u₀ hu₀ ε hε
        set K₂ := max C₂ 0 + 1
        refine ⟨ε / (64 * (M + 1) * K₂), by positivity, fun u hu hd => ?_⟩
        rw [Real.dist_eq] at hd ⊢
        have hIc : ∀ w ∈ S, IntervalIntegrable (fun v => V (w, v) * φ₂ (y - v)) volume (-(29 / 32 : ℝ)) (29 / 32) := fun w hw =>
          ((hVc.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hw, hv⟩).mul
            (hφ₂.comp (continuous_const.sub continuous_id)).continuousOn) |>.intervalIntegrable_of_Icc (by norm_num)
        rw [← intervalIntegral.integral_sub (hIc u hu) (hIc u₀ hu₀)]
        calc |∫ v in (-(29 / 32 : ℝ))..(29 / 32), (V (u, v) * φ₂ (y - v) - V (u₀, v) * φ₂ (y - v))|
            ≤ ∫ v in (-(29 / 32 : ℝ))..(29 / 32), |V (u, v) * φ₂ (y - v) - V (u₀, v) * φ₂ (y - v)| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _v in (-(29 / 32 : ℝ))..(29 / 32), (32 * M * |u - u₀| * K₂) :=
              intervalIntegral.integral_mono_on (by norm_num) ((hIc u hu).sub (hIc u₀ hu₀)).abs intervalIntegrable_const fun v hv => by
                rw [← sub_mul, abs_mul]
                have hlip := convexOn_2d_lipschitz hM hVcv hVbd (show (u₀, v) ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32) from ⟨hu₀, hv⟩) (show (u, v) ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32) from ⟨hu, hv⟩)
                simp only [sub_self, abs_zero, add_zero] at hlip
                have h2b : |φ₂ (y - v)| ≤ K₂ := by have h0 : |φ₂ (y - v)| ≤ C₂ := by simpa [Real.norm_eq_abs] using hC₂ v hv
                                                   dsimp only [K₂]; linarith [le_max_left C₂ 0]
                exact mul_le_mul hlip h2b (abs_nonneg _) (by positivity)
          _ = (29 / 16 : ℝ) * (32 * M * |u - u₀| * K₂) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ < ε := by
              have h1 : (29 / 16 : ℝ) * (32 * M * |u - u₀| * K₂) ≤ 64 * (M + 1) * K₂ * |u - u₀| := by
                have hM0 : 0 ≤ M * |u - u₀| := by positivity
                have hK2 : 0 ≤ K₂ := by positivity
                nlinarith [mul_nonneg hM0 hK2, mul_nonneg (abs_nonneg (u - u₀)) hK2]
              have h2 := mul_lt_mul_of_pos_left hd (show 0 < 64 * (M + 1) * K₂ by positivity)
              rw [mul_div_cancel₀ ε (by positivity)] at h2; linarith
      exact hF_on.comp_continuous hcl_c hcl_mem
    have hres := hasDerivAt_conv_of_lipschitz_deriv (by norm_num : (-(29 / 32 : ℝ)) ≤ 29 / 32)
      (by positivity : 0 ≤ (29 / 16 : ℝ) * M * (max C₂ 0)) hL₁ hFc.measurable
      (fun u hu => by
        dsimp only [F]; rw [hcl_eq u hu]
        have hIc : IntervalIntegrable (fun v => V (u, v) * φ₂ (y - v)) volume (-(29 / 32 : ℝ)) (29 / 32) :=
          ((hVc.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩).mul
            (hφ₂.comp (continuous_const.sub continuous_id)).continuousOn) |>.intervalIntegrable_of_Icc (by norm_num)
        calc |∫ v in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₂ (y - v)|
            ≤ ∫ v in (-(29 / 32 : ℝ))..(29 / 32), |V (u, v) * φ₂ (y - v)| := intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _v in (-(29 / 32 : ℝ))..(29 / 32), (M * max C₂ 0) := intervalIntegral.integral_mono_on (by norm_num) hIc.abs intervalIntegrable_const fun v hv => by
              rw [abs_mul, abs_of_nonneg (hVbd (u, v) ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩).1]
              exact mul_le_mul (hVbd (u, v) ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩).2
                ((by simpa [Real.norm_eq_abs] using hC₂ v hv : |φ₂ (y - v)| ≤ C₂).trans (le_max_left _ _)) (abs_nonneg _) hM
          _ = (29 / 16 : ℝ) * M * (max C₂ 0) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
      hφ₁ hφ₁'c hφ₁'lip x
    have hfun_eq : (fun r => ∫ u in (-(29 / 32 : ℝ))..(29 / 32), F u * φ₁ (r - u)) =
        fun r => moll2DKernel V φ₁ φ₂ r y := by
      ext r; unfold moll2DKernel; refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (by norm_num)] at hu; dsimp only [F]; rw [hcl_eq u hu]
    have hval_eq : (∫ u in (-(29 / 32 : ℝ))..(29 / 32), F u * φ₁' (x - u)) = moll2DKernel V φ₁' φ₂ x y := by
      unfold moll2DKernel; refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (by norm_num)] at hu; dsimp only [F]; rw [hcl_eq u hu]
    rwa [hfun_eq, hval_eq] at hres
  have hderiv_y : ∀ (φ₁ φ₂ φ₂' : ℝ → ℝ) (L₂ : ℝ), 0 ≤ L₂ →
      Continuous φ₁ → (∀ t, HasDerivAt φ₂ (φ₂' t) t) → Continuous φ₂' →
      (∀ s t, |φ₂' s - φ₂' t| ≤ L₂ * |s - t|) → ∀ x y,
      HasDerivAt (fun s => moll2DKernel V φ₁ φ₂ x s) (moll2DKernel V φ₁ φ₂' x y) y := by
    intro φ₁ φ₂ φ₂' L₂ hL₂ hφ₁ hφ₂ hφ₂'c hφ₂'lip x y
    have hφ₂c : Continuous φ₂ := continuous_iff_continuousAt.mpr fun t => (hφ₂ t).continuousAt
    let clamp : ℝ → ℝ := fun v => max (-(29 / 32 : ℝ)) (min (29 / 32) v)
    have hcl_mem : ∀ v, clamp v ∈ S := fun v => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hcl_eq : ∀ v ∈ S, clamp v = v := fun v hv => by dsimp only [clamp]; rw [min_eq_right hv.2, max_eq_right hv.1]
    have hcl_c : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    let F : ℝ → ℝ := fun v => ∫ u in (-(29 / 32 : ℝ))..(29 / 32), V (u, clamp v) * φ₁ (x - u)
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ₁.comp (continuous_const.sub continuous_id)).continuousOn
    have hFc : Continuous F := by
      have hF_on : ContinuousOn (fun v => ∫ u in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₁ (x - u)) S := by
        rw [Metric.continuousOn_iff]; intro v₀ hv₀ ε hε
        set K₁ := max C₁ 0 + 1
        refine ⟨ε / (64 * (M + 1) * K₁), by positivity, fun v hv hd => ?_⟩
        rw [Real.dist_eq] at hd ⊢
        have hIc : ∀ w ∈ S, IntervalIntegrable (fun u => V (u, w) * φ₁ (x - u)) volume (-(29 / 32 : ℝ)) (29 / 32) := fun w hw =>
          ((hVc.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, hw⟩).mul
            (hφ₁.comp (continuous_const.sub continuous_id)).continuousOn) |>.intervalIntegrable_of_Icc (by norm_num)
        rw [← intervalIntegral.integral_sub (hIc v hv) (hIc v₀ hv₀)]
        calc |∫ u in (-(29 / 32 : ℝ))..(29 / 32), (V (u, v) * φ₁ (x - u) - V (u, v₀) * φ₁ (x - u))|
            ≤ ∫ u in (-(29 / 32 : ℝ))..(29 / 32), |V (u, v) * φ₁ (x - u) - V (u, v₀) * φ₁ (x - u)| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _u in (-(29 / 32 : ℝ))..(29 / 32), (32 * M * |v - v₀| * K₁) :=
              intervalIntegral.integral_mono_on (by norm_num) ((hIc v hv).sub (hIc v₀ hv₀)).abs intervalIntegrable_const fun u hu => by
                rw [← sub_mul, abs_mul]
                have hlip := convexOn_2d_lipschitz hM hVcv hVbd (show (u, v₀) ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32) from ⟨hu, hv₀⟩) (show (u, v) ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32) from ⟨hu, hv⟩)
                simp only [sub_self, abs_zero, zero_add] at hlip
                have h1b : |φ₁ (x - u)| ≤ K₁ := by have h0 : |φ₁ (x - u)| ≤ C₁ := by simpa [Real.norm_eq_abs] using hC₁ u hu
                                                   dsimp only [K₁]; linarith [le_max_left C₁ 0]
                exact mul_le_mul hlip h1b (abs_nonneg _) (by positivity)
          _ = (29 / 16 : ℝ) * (32 * M * |v - v₀| * K₁) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ < ε := by
              have h1 : (29 / 16 : ℝ) * (32 * M * |v - v₀| * K₁) ≤ 64 * (M + 1) * K₁ * |v - v₀| := by
                have hM0 : 0 ≤ M * |v - v₀| := by positivity
                have hK1 : 0 ≤ K₁ := by positivity
                nlinarith [mul_nonneg hM0 hK1, mul_nonneg (abs_nonneg (v - v₀)) hK1]
              have h2 := mul_lt_mul_of_pos_left hd (show 0 < 64 * (M + 1) * K₁ by positivity)
              rw [mul_div_cancel₀ ε (by positivity)] at h2; linarith
      exact hF_on.comp_continuous hcl_c hcl_mem
    have hres := hasDerivAt_conv_of_lipschitz_deriv (by norm_num : (-(29 / 32 : ℝ)) ≤ 29 / 32)
      (by positivity : 0 ≤ (29 / 16 : ℝ) * M * (max C₁ 0)) hL₂ hFc.measurable
      (fun v hv => by
        dsimp only [F]; rw [hcl_eq v hv]
        have hIc : IntervalIntegrable (fun u => V (u, v) * φ₁ (x - u)) volume (-(29 / 32 : ℝ)) (29 / 32) :=
          ((hVc.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, hv⟩).mul
            (hφ₁.comp (continuous_const.sub continuous_id)).continuousOn) |>.intervalIntegrable_of_Icc (by norm_num)
        calc |∫ u in (-(29 / 32 : ℝ))..(29 / 32), V (u, v) * φ₁ (x - u)|
            ≤ ∫ u in (-(29 / 32 : ℝ))..(29 / 32), |V (u, v) * φ₁ (x - u)| := intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _u in (-(29 / 32 : ℝ))..(29 / 32), (M * max C₁ 0) := intervalIntegral.integral_mono_on (by norm_num) hIc.abs intervalIntegrable_const fun u hu => by
              rw [abs_mul, abs_of_nonneg (hVbd (u, v) ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩).1]
              exact mul_le_mul (hVbd (u, v) ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩).2
                ((by simpa [Real.norm_eq_abs] using hC₁ u hu : |φ₁ (x - u)| ≤ C₁).trans (le_max_left _ _)) (abs_nonneg _) hM
          _ = (29 / 16 : ℝ) * M * (max C₁ 0) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
      hφ₂ hφ₂'c hφ₂'lip y
    have hfun_eq : (fun s => ∫ v in (-(29 / 32 : ℝ))..(29 / 32), F v * φ₂ (s - v)) =
        fun s => moll2DKernel V φ₁ φ₂ x s := by
      ext s; rw [moll2DKernel_swap hVc hφ₁ hφ₂c]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (by norm_num)] at hv; dsimp only [F]; rw [hcl_eq v hv]
    have hval_eq : (∫ v in (-(29 / 32 : ℝ))..(29 / 32), F v * φ₂' (y - v)) = moll2DKernel V φ₁ φ₂' x y := by
      rw [moll2DKernel_swap hVc hφ₁ hφ₂'c]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (by norm_num)] at hv; dsimp only [F]; rw [hcl_eq v hv]
    rwa [hfun_eq, hval_eq] at hres
  have hpart : ∀ x y, HasDerivAt (fun r => U r y) (Ux x y) x ∧ HasDerivAt (fun s => U x s) (Uy x y) y ∧
      HasDerivAt (fun r => Ux r y) (Uxx x y) x ∧ HasDerivAt (fun s => Ux x s) (Uxy x y) y ∧
      HasDerivAt (fun r => Uy r y) (Uxy x y) x ∧ HasDerivAt (fun s => Uy x s) (Uyy x y) y := fun x y =>
    ⟨hderiv_x _ _ _ (40 * δ⁻¹ ^ 3) (by positivity) hhd1 hc1 hlip1 hc0 x y,
     hderiv_y _ _ _ (40 * δ⁻¹ ^ 3) (by positivity) hc0 hhd1 hc1 hlip1 x y,
     hderiv_x _ _ _ (200 * δ⁻¹ ^ 4) (by positivity) hhd2 hc2 hlip2 hc0 x y,
     hderiv_y _ _ _ (40 * δ⁻¹ ^ 3) (by positivity) hc1 hhd1 hc1 hlip1 x y,
     hderiv_x _ _ _ (40 * δ⁻¹ ^ 3) (by positivity) hhd1 hc1 hlip1 hc1 x y,
     hderiv_y _ _ _ (200 * δ⁻¹ ^ 4) (by positivity) hc0 hhd2 hc2 hlip2 x y⟩
  have hUx_c := moll2DKernel_continuous hVc hc1 hc0
  have hUy_c := moll2DKernel_continuous hVc hc0 hc1
  have hUxx_c := moll2DKernel_continuous hVc hc2 hc0
  have hUyy_c := moll2DKernel_continuous hVc hc0 hc2
  have hUxy_c := moll2DKernel_continuous hVc hc1 hc1
  have hpsd : ∀ x ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), ∀ y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), ∀ a b : ℝ,
      0 ≤ a ^ 2 * Uxx x y + 2 * a * b * Uxy x y + b ^ 2 * Uyy x y := by
    intro x hx y hy a b
    set r := 1 / (16 * (|a| + |b| + 1))
    have hr : 0 < r := by positivity
    let g : ℝ → ℝ := fun t => U (x + t * a) (y + t * b)
    let g' : ℝ → ℝ := fun t => a * Ux (x + t * a) (y + t * b) + b * Uy (x + t * a) (y + t * b)
    let g'' : ℝ → ℝ := fun t =>
      a ^ 2 * Uxx (x + t * a) (y + t * b) + 2 * a * b * Uxy (x + t * a) (y + t * b) + b ^ 2 * Uyy (x + t * a) (y + t * b)
    have hmap : ∀ t ∈ Icc (-r) r, (x + t * a, y + t * b) ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) ×ˢ Icc (-(7 / 8 : ℝ)) (7 / 8) := fun t ht => by
      have hta : |t * a| ≤ 1 / 16 := by
        rw [abs_mul]
        have h1 : |t| ≤ r := abs_le.mpr ht
        have h2 : |a| ≤ |a| + |b| + 1 := by linarith [abs_nonneg b]
        calc |t| * |a| ≤ r * (|a| + |b| + 1) := mul_le_mul h1 h2 (abs_nonneg _) hr.le
          _ = 1 / 16 := by dsimp only [r]; field_simp [(by positivity : |a| + |b| + 1 ≠ 0)]
      have htb : |t * b| ≤ 1 / 16 := by
        rw [abs_mul]
        have h1 : |t| ≤ r := abs_le.mpr ht
        have h2 : |b| ≤ |a| + |b| + 1 := by linarith [abs_nonneg a]
        calc |t| * |b| ≤ r * (|a| + |b| + 1) := mul_le_mul h1 h2 (abs_nonneg _) hr.le
          _ = 1 / 16 := by dsimp only [r]; field_simp [(by positivity : |a| + |b| + 1 ≠ 0)]
      exact ⟨⟨by linarith [(abs_le.mp hta).1, hx.1], by linarith [(abs_le.mp hta).2, hx.2]⟩,
        ⟨by linarith [(abs_le.mp htb).1, hy.1], by linarith [(abs_le.mp htb).2, hy.2]⟩⟩
    have hg_cv : ConvexOn ℝ (Icc (-r) r) g := by
      refine ⟨convex_Icc _ _, fun t₁ ht₁ t₂ ht₂ c₁ c₂ hc₁ hc₂ hc12 => ?_⟩
      have hcv := hU_cv.2 (hmap t₁ ht₁) (hmap t₂ ht₂) hc₁ hc₂ hc12
      have hpt : c₁ • (x + t₁ * a, y + t₁ * b) + c₂ • (x + t₂ * a, y + t₂ * b) =
          (x + (c₁ * t₁ + c₂ * t₂) * a, y + (c₁ * t₁ + c₂ * t₂) * b) := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · linear_combination x * hc12
        · linear_combination y * hc12
      rw [hpt] at hcv; simpa [g, smul_eq_mul] using hcv
    have hg1 : ∀ t ∈ Icc (-r) r, HasDerivAt g (g' t) t := fun t _ =>
      directional_hasDerivAt_of_partials (fun u v => (hpart u v).1) (fun u v => (hpart u v).2.1) hUx_c hUy_c x y a b t
    have hg2 : ∀ t ∈ Icc (-r) r, HasDerivAt g' (g'' t) t := fun t _ => by
      have h1 := (directional_hasDerivAt_of_partials (fun u v => (hpart u v).2.2.1) (fun u v => (hpart u v).2.2.2.1)
        hUxx_c hUxy_c x y a b t).const_mul a
      have h2 := (directional_hasDerivAt_of_partials (fun u v => (hpart u v).2.2.2.2.1) (fun u v => (hpart u v).2.2.2.2.2)
        hUxy_c hUyy_c x y a b t).const_mul b
      convert h1.add h2 using 1; dsimp only [g'']; ring
    have hline_c : Continuous (fun t : ℝ => (x + t * a, y + t * b)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).prodMk (continuous_const.add (continuous_id.mul continuous_const))
    have hg''c : ContinuousOn g'' (Icc (-r) r) :=
      (((continuous_const.mul (hUxx_c.comp hline_c)).add (continuous_const.mul (hUxy_c.comp hline_c))).add
        (continuous_const.mul (hUyy_c.comp hline_c))).continuousOn
    have h0 := second_deriv_nonneg_of_convex hr hg_cv hg1 hg2 hg''c
    simpa [g''] using h0
  have hUyy_int : ∀ x ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), (∫ y in (-(13 / 16 : ℝ))..(13 / 16), Uyy x y) ≤ 32 * M := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Uy x y) (f' := fun y => Uyy x y)
      (a := -(13 / 16 : ℝ)) (b := 13 / 16) (fun y _ => (hpart x y).2.2.2.2.2)
      ((hUyy_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    rw [hftc]
    have hU_y_cv : ConvexOn ℝ (Icc (-(7 / 8 : ℝ)) (7 / 8)) (fun y => U x y) := by
      refine ⟨convex_Icc _ _, fun y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12 => ?_⟩
      have hx78 : x ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcv := hU_cv.2 (show (x, y₁) ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) ×ˢ Icc (-(7 / 8 : ℝ)) (7 / 8) from ⟨hx78, hy₁⟩)
        (show (x, y₂) ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) ×ˢ Icc (-(7 / 8 : ℝ)) (7 / 8) from ⟨hx78, hy₂⟩) hc₁ hc₂ hc12
      have hpt : c₁ • (x, y₁) + c₂ • (x, y₂) = (x, c₁ * y₁ + c₂ * y₂) := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · linear_combination x * hc12
      rw [hpt] at hcv; simpa [smul_eq_mul] using hcv
    have hUy_hi : Uy x (13 / 16) ≤ 16 * M := by
      have hseq0 : Tendsto (fun n : ℕ => (16 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        by simpa using Tendsto.const_mul (16 : ℝ)⁻¹ (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hseq : Tendsto (fun n : ℕ => (13 / 16 : ℝ) + (16 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (13 / 16)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_const_nhds (x := (13 / 16 : ℝ))).add hseq0)
          (Filter.Eventually.of_forall fun n : ℕ => by
            have hpos : (0 : ℝ) < (16 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹ := by positivity
            exact ne_of_gt (by linarith))
      have hlim := (hasDerivAt_iff_tendsto_slope.mp (hpart x (13 / 16)).2.1).comp hseq
      refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n : ℕ => ?_)
      set t := (16 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹
      have ht0 : 0 < t := by positivity
      have ht16 : 16 * t ≤ 1 := by
        dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hcv := hU_y_cv.2 (by norm_num : (13 / 16 : ℝ) ∈ Icc (-(7 / 8)) (7 / 8))
        (by norm_num : (7 / 8 : ℝ) ∈ Icc (-(7 / 8)) (7 / 8)) (by linarith : 0 ≤ 1 - 16 * t) (show (0 : ℝ) ≤ 16 * t by positivity) (by ring)
      simp only [smul_eq_mul] at hcv
      rw [show (1 - 16 * t) * (13 / 16) + 16 * t * (7 / 8) = 13 / 16 + t by ring] at hcv
      change slope (fun s => U x s) (13 / 16) (13 / 16 + t) ≤ 16 * M
      rw [slope_def_field, add_sub_cancel_left, div_le_iff₀ ht0]
      have hb1 := hU_props x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (7 / 8) (by norm_num)
      have hb2 := hU_props x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (13 / 16) (by norm_num)
      nlinarith
    have hUy_lo : -(16 * M) ≤ Uy x (-(13 / 16)) := by
      have hseq0 : Tendsto (fun n : ℕ => (16 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        by simpa using Tendsto.const_mul (16 : ℝ)⁻¹ (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hseq : Tendsto (fun n : ℕ => -(13 / 16 : ℝ) - (16 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (-(13 / 16))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_const_nhds (x := -(13 / 16 : ℝ))).sub hseq0)
          (Filter.Eventually.of_forall fun n : ℕ => by
            have hpos : (0 : ℝ) < (16 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹ := by positivity
            exact ne_of_lt (by linarith))
      have hlim := (hasDerivAt_iff_tendsto_slope.mp (hpart x (-(13 / 16))).2.1).comp hseq
      refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n : ℕ => ?_)
      set t := (16 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹
      have ht0 : 0 < t := by positivity
      have ht16 : 16 * t ≤ 1 := by
        dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hcv := hU_y_cv.2 (by norm_num : -(13 / 16 : ℝ) ∈ Icc (-(7 / 8)) (7 / 8))
        (by norm_num : -(7 / 8 : ℝ) ∈ Icc (-(7 / 8)) (7 / 8)) (by linarith : 0 ≤ 1 - 16 * t) (show (0 : ℝ) ≤ 16 * t by positivity) (by ring)
      simp only [smul_eq_mul] at hcv
      rw [show (1 - 16 * t) * (-(13 / 16)) + 16 * t * (-(7 / 8)) = -(13 / 16) - t by ring] at hcv
      change -(16 * M) ≤ slope (fun s => U x s) (-(13 / 16)) (-(13 / 16) - t)
      rw [slope_def_field, show -(13 / 16 : ℝ) - t - -(13 / 16) = -t by ring, div_neg, le_neg, div_le_iff₀ ht0]
      have hb1 := hU_props x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (-(7 / 8)) (by norm_num)
      have hb2 := hU_props x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (-(13 / 16)) (by norm_num)
      nlinarith
    linarith
  exact ⟨hU_props, hpart, ⟨hUxx_c, hUyy_c, hUxy_c⟩, hpsd, hUyy_int⟩


end CubeTV.Proofs.CentroidMove
