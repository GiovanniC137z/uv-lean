import UV.ZeroMaxwellPulse
import UV.ZeroFlatScale

/-! Continuity of the physical readout with respect to the uniform
coordinate norm. The transverse support point can be used as a
smooth background with the same derivative bounds as every sample. -/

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


open UV.RelativeSoft.Chord UV.RelativeSoft.ChordUnits

variable (k : MeanZeroMode) (u : UnitVector V) (t : ℝ)

theorem pulse_regular : sample (pulse D k u t) = pulse D k u t := by
  have hs : Summable (rawWeight (pulse D k u t)) := by
    apply summable_of_ne_finset_zero (s:=({k} : Finset MeanZeroMode) ×ˢ Finset.univ)
    intro i hi
    have h : i.1 ≠ k := fun h => hi (Finset.mem_product.mpr
      ⟨Finset.mem_singleton.mpr h,Finset.mem_univ _⟩)
    simp [rawWeight,pulse,h]
  exact if_pos (show pulse D k u t ∈ regularSet from hs.tsum_ofReal_ne_top.lt_top)

theorem pulse_picture (hu : ⟪D.mom k,u.val⟫ = 0) (r : DepthPoint) :
    picture D r.val (pulse D k u t) = realShape D k u t r.val := by
  have h := picture_limit D r.property.1 (pulse D k u t)
  rw [pulse_regular] at h
  exact tendsto_nhds_unique h (pulse_limit D k u t hu _)

theorem rescaled_cosine (hu : ⟪D.mom k,u.val⟫ = 0) (hk : 0 < k.val 0)
    (r : DepthPoint) (L s : ℝ) (x : V) :
    (rescaled D L s r (pulse D k u t)).A x =
      (L*(s*t*exp (-r.val*‖D.mom k‖)*cos ⟪L • D.mom k,x⟫)) • u.val := by
  change L • realize D s (picture D r.val (pulse D k u t)) (L • x) = _
  rw [pulse_picture D k u t hu,realize_cosine D k u t hk,smul_smul,
    real_inner_smul_right,real_inner_smul_left]

theorem picture_gap (P Q : Picture) (s : ℝ) (x : V) :
    ‖realize D s P x - realize D s Q x‖ ≤ 2 * (|s| * ‖P-Q‖) := by
  let v := realize D s P x - realize D s Q x
  have h (i : Fin 4) : ‖v i‖ ≤ |s| * ‖P-Q‖ := by
    let y := coverPoint (pull D x)
    change ‖s * P i y - s * Q i y‖ ≤ _
    rw [←mul_sub,norm_mul,Real.norm_eq_abs s]
    exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm (P i-Q i) y).trans
      (norm_le_pi_norm (P-Q) i)) (abs_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans
  simp
  nlinarith

theorem background_gap (L s : ℝ) (r : DepthPoint) (X Y : Sample) (x : V) :
    ‖(rescaled D L s r X).A x - (rescaled D L s r Y).A x‖ ≤
      |L| * (2 * (|s| * ‖picture D r.val X-picture D r.val Y‖)) := by
  change ‖L • realize D s (picture D r.val X) (L • x) -
    L • realize D s (picture D r.val Y) (L • x)‖ ≤ _
  rw [←smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (picture_gap D _ _ s _) (abs_nonneg _)

end UV.RelativeSoft.FlatPhoton