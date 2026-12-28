-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.BodyTransfer

@[expose] public section
noncomputable section
open MeasureTheory LogConcaveEntropy278.Affine

namespace LogConcaveEntropy278

variable {n : ℕ} {f : Vec n → ℝ}

/-- A multiplicative log-concavity condition imposed only at interior weights
implies concavity of the logarithm on the positive set. -/
theorem LogLaw.of_rpow (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1)
    (hu : UpperSemicontinuous f) (hc : ∀ x y, ∀ t : ℝ, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) : LogLaw f := by
  have aux {x y : Vec n} {a b : ℝ} (hx : 0 < f x) (hy : 0 < f y)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      0 < f (a • x + b • y) ∧
      a * Real.log (f x) + b * Real.log (f y) ≤ Real.log (f (a • x + b • y)) := by
    rcases ha.eq_or_lt with h | ha
    · subst a
      rw [zero_add] at hab
      simpa [hab] using hy
    rcases hb.eq_or_lt with h | hb
    · subst b
      rw [add_zero] at hab
      simpa [hab] using hx
    have h := hc x y b hb (by linarith)
    rw [show 1 - b = a by linarith] at h
    have hx' := Real.rpow_pos_of_pos hx a
    have hy' := Real.rpow_pos_of_pos hy b
    have hpos := mul_pos hx' hy'
    refine ⟨hpos.trans_le h, ?_⟩
    have hl := Real.log_le_log hpos h
    rwa [Real.log_mul hx'.ne' hy'.ne', Real.log_rpow hx, Real.log_rpow hy] at hl
  exact ⟨hn,hm,hu,⟨fun _ hx _ hy _ _ ha hb hab => (aux hx hy ha hb hab).1,
    fun _ hx _ hy _ _ ha hb hab => (aux hx hy ha hb hab).2⟩⟩

theorem LogLaw.peak_zero (hf : LogLaw f) (he : ∀ x, f (-x) = f x) :
    0 < f 0 ∧ ∀ x, f x ≤ f 0 := by
  obtain ⟨z,hz,hmax⟩ := hf.mode
  have hn : 0 < f (-z) := by rwa [he]
  have hmid : (1/2:ℝ) • z + (1/2:ℝ) • -z = 0 := by rw [smul_neg,add_neg_cancel]
  have h0 := hf.concave.1 hz hn (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hlog := hf.concave.2 hz hn (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  change 0 < f _ at h0
  rw [hmid] at h0
  simp only [hmid, he, smul_eq_mul] at hlog
  exact ⟨h0, fun x => (hmax x).trans ((Real.log_le_log_iff hz h0).mp (by linarith))⟩

/-- The coordinate integrals vanish by reflection. To use this as a mean vector,
integrability of the first moments is needed, as provided by LogLaw.moments. -/
theorem mean_zero_of_even (he : ∀ x, f (-x) = f x) : mean f = 0 := by
  funext i
  have h := (Measure.measurePreserving_neg (volume : Measure (Vec n))).integral_comp
    (MeasurableEquiv.neg _).measurableEmbedding (fun x => x i * f x)
  simp only [Pi.neg_apply, he, neg_mul, integral_neg] at h
  change (∫ x, x i * f x) = 0
  linarith

/-- With evenness and finite second moments the covariance is the raw second
moment. This is the conversion used for centered cube formulas. -/
theorem cov_of_even (hf : LogLaw f) (he : ∀ x, f (-x) = f x) :
    cov f = Matrix.of (fun i j => ∫ x, x i * x j * f x) ∧ (cov f).PosDef := by
  refine ⟨?_,hf.positive_covariance⟩
  simp only [cov, mean_zero_of_even he, sub_zero]

theorem cubeGap_of_even (hf : LogLaw f) (he : ∀ x, f (-x) = f x) :
    cubeGap f = 2 * entropy volume f - n * Real.log 12 -
      Real.log (Matrix.of (fun i j => ∫ x, x i * x j * f x)).det := by
  rw [cubeGap, gap, Fintype.card_fin, (cov_of_even hf he).1]

end LogConcaveEntropy278
