import UV.ChordFlatField

/-! Bounds in the normalized chart. The dual gap controls exponential
decay and the transverse covariance. No sample bounds are assumed. -/
noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

open private chordK chordK_nonneg chord_poly chordMode chordMode_sum from UV.ChordMaxwellBound

private theorem chord_one {r : ℝ} (hr : 0 < r) (u : UnitVector OSFourSpace)
    (X : Sample) {n : ℕ} (hn : n ≤ 6) (k : MeanZeroMode) (z : OSFourSpace) :
    ‖iteratedFDeriv ℝ n (fun x => read D r u X k • modeOnCover k x) z‖ ≤
      (chordK D.gap * (r⁻¹)^12 * 2 * D.gap⁻¹) * chordMode X k := by
  rw [iteratedFDeriv_const_smul_apply' (modeOnCover_contDiff k n).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (mode_derivative_norm_bound n k z) (abs_nonneg _)).trans
  apply le_trans _ (compare D hr u X k n (chord_poly D.gap_pos hr hn k))
  exact le_of_eq (by ring)

private def chordComp (r : ℝ) (X : Sample) :=
  (chordK D.gap * (r⁻¹)^12 * 2 * D.gap⁻¹) * (4 * chordSize X)

private theorem chord_component {r : ℝ} (hr : 0 < r) (u : UnitVector OSFourSpace)
    (X : Sample) {n : ℕ} (hn : n ≤ 6) (z : OSFourSpace) :
    ‖iteratedFDeriv ℝ n (fun x => component D r u X (coverPoint x)) z‖ ≤
      chordComp D r X := by
  simp_rw [component_on_cover D hr]
  let M := chordK D.gap * (r⁻¹)^12 * 2 * D.gap⁻¹
  have hg := D.gap_pos
  have hm : 0 ≤ M := by have := chordK_nonneg D.gap; positivity
  have hs := (chordMode_sum X).1.mul_left M
  let f := fun k => read D r u X k • modeOnCover k
  have hf (k) : ContDiff ℝ ((6:ℕ∞) : WithTop ℕ∞) (f k) :=
    (modeOnCover_contDiff k ((6:ℕ∞) : WithTop ℕ∞)).const_smul (read D r u X k)
  have hq (q : ℕ) (k) (x) (hq : (q:ℕ∞) ≤ 6) :
      ‖iteratedFDeriv ℝ q (f k) x‖ ≤ M * chordMode X k :=
    chord_one D hr u X (by exact_mod_cast hq) k x
  have he := iteratedFDeriv_tsum (v := fun _ k => M * chordMode X k) hf (fun _ _ => hs)
    hq (k := n) (by exact_mod_cast hn)
  change ‖iteratedFDeriv ℝ n (fun y => ∑' k, f k y) z‖ ≤ _
  rw [he]
  have hb := fun k => chord_one D hr u X hn k z
  have hnorm := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  apply (norm_tsum_le_tsum_norm hnorm).trans
  apply (hnorm.tsum_le_tsum hb hs).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (chordMode_sum X).2 hm

private theorem chord_field {r : ℝ} (s : ℝ) (hr : 0 < r)
    (X : Sample) {n : ℕ} (hn : n ≤ 6) (z : OSFourSpace) :
    ‖iteratedFDeriv ℝ n (chart D s r X) z‖ ≤
      2 * (|s| * chordComp D r X) := by
  have hK := chordK_nonneg D.gap
  have hg := D.gap_pos
  have hx := zero_le_one.trans (chordSize_one X)
  have hM : 0 ≤ |s| * chordComp D r X := by unfold chordComp; positivity
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg zero_le_two hM)
  intro v
  let W := iteratedFDeriv ℝ n (chart D s r X) z
  let A := |s| * chordComp D r X * ∏ i, ‖v i‖
  have hb (i : Fin 4) : ‖W v i‖ ≤ A := by
    let L : OSFourSpace →L[ℝ] ℝ := EuclideanSpace.proj i
    change ‖L.compContinuousMultilinearMap W v‖ ≤ A
    unfold W
    rw [← L.iteratedFDeriv_comp_left (chart_smooth D s hr X).contDiffAt
      (i := n) (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))]
    apply (ContinuousMultilinearMap.le_opNorm _ v).trans
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    change ‖iteratedFDeriv ℝ n (fun x => s • component D r (osAxis i) X (coverPoint x)) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      ((component_smooth D hr (osAxis i) X).of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt,
      norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (chord_component D hr (osAxis i) X hn z) (abs_nonneg s)
  rw [mul_assoc]
  change ‖W v‖ ≤ 2 * A
  have hA : 0 ≤ A := by unfold A; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)).trans
  simp
  nlinarith

/-- Simultaneous uniform operator-norm bounds (including order zero).
All moments are finite and lose at most twelve inverse depth powers per
moment. The comparison constant may depend on the period basis. -/
theorem chart_six_control (s : ℝ) :
    ∃ R : DepthPoint → Sample → ℝ, Measurable (Function.uncurry R) ∧
      (∀ r X, 1 ≤ R r X) ∧
      (∀ r X (n : ℕ), n ≤ 6 → ∀ z, ‖iteratedFDeriv ℝ n (chart D s r.val X) z‖ ≤ R r X) ∧
      (∀ p : ℕ, ∃ C : ℝ, ∃ k : ℕ, ∀ r : DepthPoint,
        Integrable (fun X => R r X ^ p) (commonGaussian 4) ∧
        (∫ X, R r X ^ p ∂commonGaussian 4) ≤ C * (r.val⁻¹)^k) := by
  let B := 1+16*|s| *chordK D.gap * D.gap⁻¹
  have hK := chordK_nonneg D.gap
  have hg := D.gap_pos
  have hD : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  let R := fun (r : DepthPoint) (X : Sample) => (B * (r.val⁻¹)^12) * chordSize X
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · exact (measurable_const.mul
      (((measurable_subtype_coe.comp measurable_fst).inv).pow_const 12)).mul
      (chordSize_meas.comp measurable_snd)
  · intro r X
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀
        ((one_le_inv₀ r.property.1).mpr r.property.2))) (chordSize_one X)
  · intro r X n hn z
    apply (chord_field D s r.property.1 X hn z).trans
    calc
      _ = (16 * |s| * chordK D.gap * D.gap⁻¹ * (r.val⁻¹)^12) * chordSize X := by
        unfold chordComp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
        (zero_le_one.trans (chordSize_one X))
  · intro p
    refine ⟨B^p * (∫ X, chordSize X ^ p ∂commonGaussian 4),12*p,?_⟩
    intro r
    simp only [R, mul_pow]
    refine ⟨(chord_moments p).const_mul _, ?_⟩
    rw [integral_const_mul,pow_mul]
    exact le_of_eq (by ring)

end UV.RelativeSoft.FlatPhoton
