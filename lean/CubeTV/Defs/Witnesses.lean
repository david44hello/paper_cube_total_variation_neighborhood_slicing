-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Defs.Basic
public import CubeTV.Inputs.Published

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Witnesses

/-!
# Concrete Non-Vacuous Witnesses for `CubeTV.Defs.Basic`

The cube witnesses `SymmBody`, `EvenLogConcave` (for its uniform density),
`Unconditional`, `parallelotope` and `IsIntervalDiamondProduct`, with volume
fraction one and missing fraction zero. The two-dimensional diamond and a
proper coordinate strip in the square give examples beyond the whole cube.
-/

theorem cube_eq_pi (n : ℕ) :
    cube n = Set.univ.pi (fun _ : Fin n => Icc (-1 : ℝ) 1) := by
  ext x
  simp only [cube, mem_Icc, mem_univ_pi, Pi.le_def]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem vol_cube (n : ℕ) : vol (cube n) = (2 : ℝ) ^ n := by
  change (volume (Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ : Fin n => (1 : ℝ)))).toReal =
    (2 : ℝ) ^ n
  rw [Real.volume_Icc_pi_toReal]
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · intro _; norm_num

theorem cube_symmBody (n : ℕ) : SymmBody (cube n) where
  compact := isCompact_Icc
  convex := convex_Icc _ _
  interiorNonempty := by
    refine ⟨0, ?_⟩
    have hopen : IsOpen (Set.univ.pi fun _ : Fin n => Ioo (-1 : ℝ) 1) :=
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have hsub : (Set.univ.pi fun _ : Fin n => Ioo (-1 : ℝ) 1) ⊆ cube n := by
      intro x hx
      rw [cube_eq_pi, mem_univ_pi]
      intro i
      exact Ioo_subset_Icc_self (hx i (mem_univ i))
    exact interior_maximal hsub hopen (fun i _ => by simp only [Pi.zero_apply]; norm_num)
  symm := by
    intro x hx
    rw [cube_eq_pi, mem_univ_pi] at hx ⊢
    intro i
    have hi := hx i
    simp only [Pi.neg_apply, mem_Icc] at hi ⊢
    constructor <;> linarith [hi.1, hi.2]

theorem cube_unconditional (n : ℕ) : Unconditional (cube n) := by
  intro i x hx
  rw [cube_eq_pi, mem_univ_pi] at hx ⊢
  intro j
  by_cases h : j = i
  · subst h
    simp only [coordReflect, Function.update_self]
    have hi := hx j
    constructor <;> linarith [hi.1, hi.2]
  · simp only [coordReflect, Function.update_of_ne h]
    exact hx j

theorem cube_parallelotope (n : ℕ) : parallelotope (cube n) :=
  ⟨LinearEquiv.refl ℝ (Space n), by ext x; simp⟩

theorem cube_isIntervalDiamondProduct (n : ℕ) : IsIntervalDiamondProduct (cube n) := by
  refine ⟨Finset.univ, ∅, fun _ => 1, fun _ => zero_lt_one, by simp, by simp, by simp,
    fun k => Or.inl (Finset.mem_univ k), ?_⟩
  ext x
  simp only [cube, mem_Icc, Pi.le_def, mem_ofPred_eq, Finset.mem_univ, forall_true_left,
    Finset.notMem_empty, IsEmpty.forall_iff, abs_le]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun i => ⟨h1 i, h2 i⟩, fun _ => trivial⟩,
    fun ⟨h, _⟩ => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem diamond2_isIntervalDiamondProduct :
    IsIntervalDiamondProduct {x : Space 2 | |x 0| / 2 + |x 1| / 3 ≤ 1} := by
  refine ⟨∅, {(0, 1)}, ![2, 3], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro p hp; simp only [Finset.mem_singleton] at hp; subst hp; decide
  · intro p _; simp
  · intro p hp q hq hpq
    simp only [Finset.mem_singleton] at hp hq
    exact absurd (hp.trans hq.symm) hpq
  · intro k
    fin_cases k
    · exact Or.inr ⟨(0, 1), Finset.mem_singleton_self _, Or.inl rfl⟩
    · exact Or.inr ⟨(0, 1), Finset.mem_singleton_self _, Or.inr rfl⟩
  · ext x
    simp

theorem cube_volFrac (n : ℕ) : volFrac (cube n) = 1 := by
  rw [volFrac, vol_cube, div_self (by positivity)]

theorem cube_missingFrac (n : ℕ) : missingFrac (cube n) = 0 := by
  rw [missingFrac, cube_volFrac, sub_self]

theorem cube_evenLogConcave (n : ℕ) : EvenLogConcave (unif (cube n)) := by
  have hvol : 0 < vol (cube n) := by rw [vol_cube]; positivity
  have hK := cube_symmBody n
  refine
    { nonneg := fun x => by by_cases hx : x ∈ cube n <;> simp [unif, hx, hvol.le]
      even := fun x => by
        have hmem : -x ∈ cube n ↔ x ∈ cube n :=
          ⟨fun h => by simpa using hK.symm (-x) h, hK.symm x⟩
        by_cases hx : x ∈ cube n
        · simp [unif, hx, hmem.mpr hx]
        · simp [unif, hx, mt hmem.mp hx]
      measurable := measurable_const.indicator hK.compact.isClosed.measurableSet
      concave := by
        intro x y t ht0 ht1
        have ht1' : 0 < 1 - t := sub_pos.mpr ht1
        by_cases hx : x ∈ cube n
        · by_cases hy : y ∈ cube n
          · have hxy : (1 - t) • x + t • y ∈ cube n :=
              hK.convex hx hy ht1'.le ht0.le (sub_add_cancel 1 t)
            refine le_of_eq ?_
            rw [show unif (cube n) x = (vol (cube n))⁻¹ by simp [unif, hx],
              show unif (cube n) y = (vol (cube n))⁻¹ by simp [unif, hy],
              show unif (cube n) ((1 - t) • x + t • y) = (vol (cube n))⁻¹ by simp [unif, hxy],
              ← Real.rpow_add (inv_pos.mpr hvol), sub_add_cancel, Real.rpow_one]
          · rw [show unif (cube n) y = 0 by simp [unif, hy], Real.zero_rpow ht0.ne', mul_zero]
            by_cases hxy : (1 - t) • x + t • y ∈ cube n <;> simp [unif, hxy, hvol.le]
        · rw [show unif (cube n) x = 0 by simp [unif, hx], Real.zero_rpow ht1'.ne', zero_mul]
          by_cases hxy : (1 - t) • x + t • y ∈ cube n <;> simp [unif, hxy, hvol.le]
      mass := by
        change (∫ x, (cube n).indicator (fun _ => (vol (cube n))⁻¹) x) = 1
        rw [integral_indicator hK.compact.isClosed.measurableSet, setIntegral_const, smul_eq_mul]
        exact mul_inv_cancel₀ hvol.ne' }

/-- Concrete nontrivial strip witness: `Q_2 ∩ {|x_0| ≤ 1/2}` is an unconditional convex body
inside `Q_2` with volume fraction `p = 1/2` and missing fraction `a = 1/2`. -/
theorem strip_half_witness :
    ConvexBody (coordStrip (0 : Fin 2) (1 / 2)) ∧
    coordStrip (0 : Fin 2) (1 / 2) ⊆ cube 2 ∧
    Unconditional (coordStrip (0 : Fin 2) (1 / 2)) ∧
    volFrac (coordStrip (0 : Fin 2) (1 / 2)) = 1 / 2 := by
  have heq : coordStrip (0 : Fin 2) (1 / 2) =
      Icc (![(-1 / 2 : ℝ), -1]) (![(1 / 2 : ℝ), 1]) := by
    ext x
    simp only [coordStrip, cube_eq_pi, mem_ofPred_eq, mem_univ_pi, mem_Icc, Pi.le_def, abs_le]
    constructor
    · rintro ⟨hx, h0⟩
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
      · linarith [h0.1]
      · exact (hx 1).1
      · exact h0.2
      · exact (hx 1).2
    · rintro ⟨h1, h2⟩
      have h10 : (-1 / 2 : ℝ) ≤ x 0 := by simpa using h1 0
      have h20 : x 0 ≤ (1 / 2 : ℝ) := by simpa using h2 0
      have h11 : (-1 : ℝ) ≤ x 1 := by simpa using h1 1
      have h21 : x 1 ≤ (1 : ℝ) := by simpa using h2 1
      refine ⟨fun i => ?_, ⟨by linarith, h20⟩⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨h11, h21⟩
  refine ⟨?_, fun _ hx => hx.1, ?_, ?_⟩
  · rw [heq]
    refine ⟨isCompact_Icc, convex_Icc _ _, ⟨0, ?_⟩⟩
    have hopen : IsOpen (Set.univ.pi fun i : Fin 2 =>
        Ioo ((![(-1 / 2 : ℝ), -1]) i) ((![(1 / 2 : ℝ), 1]) i)) :=
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have hsub : (Set.univ.pi fun i : Fin 2 =>
        Ioo ((![(-1 / 2 : ℝ), -1]) i) ((![(1 / 2 : ℝ), 1]) i)) ⊆
        Icc (![(-1 / 2 : ℝ), -1]) (![(1 / 2 : ℝ), 1]) := by
      intro x hx
      refine ⟨fun i => le_of_lt (hx i (mem_univ i)).1, fun i => le_of_lt (hx i (mem_univ i)).2⟩
    refine interior_maximal hsub hopen ?_
    intro i _
    fin_cases i <;> norm_num
  · intro i x hx
    refine ⟨cube_unconditional 2 i x hx.1, ?_⟩
    have hx0 : |x 0| ≤ 1 / 2 := hx.2
    by_cases h : i = 0
    · subst h; simpa [coordReflect] using hx0
    · simpa [coordReflect, Function.update_of_ne (Ne.symm h)] using hx0
  · rw [volFrac, vol, heq]
    change (volume (Icc (![(-1 / 2 : ℝ), -1]) (![(1 / 2 : ℝ), 1]))).toReal / (2 : ℝ) ^ 2 = 1 / 2
    rw [Real.volume_Icc_pi_toReal]
    · simp [Fin.prod_univ_two]
      norm_num
    · intro i; fin_cases i <;> norm_num

end CubeTV.Witnesses
