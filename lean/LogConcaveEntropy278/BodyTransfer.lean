-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.LogConcave

@[expose] public section
noncomputable section
open MeasureTheory Set Filter LogConcaveEntropy278.Affine
open scoped Topology

namespace LogConcaveEntropy278.Cube

variable {n k : ℕ} {f : Vec n → ℝ} {r : Vec n → ℝ}

/-- Centered parallelepipeds in the base space. -/
def parallels (n : ℕ) : Set (Set (Vec n)) :=
  {P | ∃ A : Vec n ≃ₗ[ℝ] Vec n, P = A '' box n 1}

/-- All centered parallelepipeds, including those mixing the coordinate blocks. -/
def jointParallels (n k : ℕ) : Set (Set (Vec n × Vec k)) :=
  {P | ∃ A : (Vec n × Vec k) ≃ₗ[ℝ] (Vec n × Vec k), P = A '' (box n 1 ×ˢ box k 1)}

theorem parallel_references (n : ℕ) : References volume (parallels n) := by
  constructor
  · exact ⟨_, LinearEquiv.refl ℝ _, rfl⟩
  · rintro _ ⟨A,rfl⟩
    have hK : IsCompact (box n 1) := by
      change IsCompact (verticalCube n 1)
      rw [verticalCube_eq_Icc]
      exact isCompact_Icc
    exact (hK.image A.toContinuousLinearEquiv.continuous).measurableSet
  · rintro _ ⟨A,rfl⟩
    have hd : (A : Vec n →ₗ[ℝ] Vec n).det ≠ 0 := A.isUnit_det'.ne_zero
    have he : volume (A '' box n 1) =
        ENNReal.ofReal |(A : Vec n →ₗ[ℝ] Vec n).det| * volume (box n 1) := by
      simpa using Measure.addHaar_image_linearMap (volume : Measure (Vec n))
        (A : Vec n →ₗ[ℝ] Vec n) (box n 1)
    rw [Measure.real_def, he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    exact mul_pos (abs_pos.mpr hd) (measureReal_verticalCube_pos n zero_lt_one)

theorem prod_mem_jointParallels {P : Set (Vec n)} (hP : P ∈ parallels n)
    {b : ℝ} (hb : 0 < b) : P ×ˢ box k b ∈ jointParallels n k := by
  obtain ⟨A,rfl⟩ := hP
  let B : Vec k ≃ₗ[ℝ] Vec k :=
    { toLinearMap := b • (1 : Vec k →ₗ[ℝ] Vec k)
      invFun := fun y => b⁻¹ • y
      left_inv := fun y => inv_smul_smul₀ hb.ne' y
      right_inv := fun y => smul_inv_smul₀ hb.ne' y }
  refine ⟨A.prodCongr B, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨x,hx,he⟩,hy⟩
    refine ⟨(x,b⁻¹ • z.2),⟨hx, fun i => ?_⟩, Prod.ext he (B.apply_symm_apply z.2)⟩
    change |(b⁻¹ • z.2) i| ≤ 1
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hb,
      inv_mul_le_iff₀ hb, mul_one]
    exact hy i
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,fun i => ?_⟩
    change |b * y i| ≤ b
    rw [abs_mul, abs_of_pos hb]
    exact mul_le_of_le_one_right hb.le (hy i)

/-- Distance to unrestricted centered parallelepipeds cannot increase on lifting. -/
theorem distance_lift (hk : 1 ≤ k) (hK : IsCompact (region r k))
    (hV : 0 < (volume.prod volume).real (region r k)) :
    distance (volume.prod volume) (jointParallels n k) (joint r k) ≤
      distance volume (parallels n) (horizontal r k) := by
  rw [← marginal_eq hK]
  exact distance_lift_le (parallel_references n)
    (fun _ h _ hb => prod_mem_jointParallels h hb) (sections (by omega : k ≠ 0) r)
    (by omega) hK.measurableSet hV

theorem region_symmetric (he : ∀ x, f (-x) = f x) (M : ℝ) (k : ℕ)
    (z : Vec n × Vec k) : z ∈ region (roof f M k) k ↔ -z ∈ region (roof f M k) k := by
  simp [region, box, roof, he]

/-- Transfer a local lower estimate for uniform bodies using the geometric
reverse distance comparison in at least two new coordinates. These two
geometric bounds are explicit inputs, each restricted to the actual lifts. -/
theorem transfer_lower_bound (hf : LogLaw f) {z : Vec n} (hz : 0 < f z)
    (hb : ∀ x, f x ≤ f z) {c C δ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hd : distance volume (parallels n) f < δ)
    (hreverse : ∀ k, 2 ≤ k → let r := roof f (f z) k
      IsCompact (region r k) → Convex ℝ (region r k) →
      0 < (volume.prod volume).real (region r k) →
      distance volume (parallels n) (horizontal r k) ≤
        C * distance (volume.prod volume) (jointParallels n k) (joint r k))
    (hbody : ∀ k, 2 ≤ k → let r := roof f (f z) k
      IsCompact (region r k) → Convex ℝ (region r k) →
      0 < (volume.prod volume).real (region r k) →
      distance (volume.prod volume) (jointParallels n k) (joint r k) ≤ δ →
      c * distance (volume.prod volume) (jointParallels n k) (joint r k) ≤ jointGap (joint r k)) :
    c / C * distance volume (parallels n) f ≤ cubeGap f := by
  have h : BoundedLaw f (f z) := ⟨hf.law, hf.upper.measurable, hz, hb⟩
  have ht := h.tendsto_distance (parallel_references n)
  have hl := (hf.cube_lift hz hb).2.2.2
  refine le_of_tendsto_of_tendsto (ht.const_mul (c / C)) hl ?_
  filter_upwards [eventually_ge_atTop 2, (hf.cube_lift hz hb).1, ht.eventually (gt_mem_nhds hd)]
    with k hk hK hδ
  refine le_trans ?_ (hbody k hk hK.1 hK.2.1 hK.2.2.1
    ((distance_lift (by omega) hK.1 hK.2.2.1).trans hδ.le))
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_assoc, mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (hreverse k hk hK.1 hK.2.1 hK.2.2.1) hc.le

end LogConcaveEntropy278.Cube
