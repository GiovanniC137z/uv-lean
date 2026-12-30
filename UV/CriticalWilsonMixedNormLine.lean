import UV.CriticalWilsonMixedNormBends
import UV.CriticalWilsonMixedNormShift
import UV.CriticalWilsonMixedNormRay

/-! Split the endpoint derivative into the value and oscillatory derivative contributions. The displacement norm stays with the second contribution even at zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)
variable (h1 : σ≤1) (u : UnitVector V) (x z : V)
open UV.RelativeSoft.Chord
variable (X : Sample) {A : V → V} {U : ℝ}

def variation (D : ChordFrame) (s r σ U : ℝ) (u : UnitVector V)
    (X : Sample) (x z : V) :=
  ray D s r X x z +
    ENNReal.ofReal (√(σ/r^3)) * (∑ j, ‖normalizedBend D s r σ u X x z j‖ₑ) +
    ENNReal.ofReal (2*U)

include hr hs in
theorem weighted_bend (j : Fin 4) :
    ‖z j * bend (field D s r X) x z u j‖ₑ ≤
      ENNReal.ofReal (gauge r σ z)*‖normalizedBend D s r σ u X x z j‖ₑ := by
  simp_rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_mul (gauge_pos hr hs z).le]
  apply ENNReal.ofReal_le_ofReal
  have a := gauge_pos hr hs z
  rw [norm_mul,normalizedBend,norm_mul,Real.norm_of_nonneg (by positivity :
    0 ≤ ‖z‖/gauge r σ z),←mul_assoc,mul_div_cancel₀ _ a.ne']
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z j) (norm_nonneg _)

include hr r1 hs in
theorem field_slope :
    ‖slopeChord (field D s r X) x z u‖ₑ ≤ ENNReal.ofReal (grow σ z) *
      (ray D s r X x z + ENNReal.ofReal (√(σ/r^3)) *
        (∑ j, ‖normalizedBend D s r σ u X x z j‖ₑ)) := by
  have b := physical_coarse D s ⟨r,hr,r1⟩ X
  let G := field D s r X
  have f : Continuous (fun t : ℝ => inner ℝ u.val (G (x+t • z))) :=
    continuous_const.inner (𝕜:=ℝ) (b.smooth.continuous.comp
      (continuous_const.add (continuous_id'.smul continuous_const)))
  have a : Continuous (fun t : ℝ => t*inner ℝ z (fderiv ℝ G (x+t • z) u.val)) :=
    continuous_id'.mul (continuous_const.inner (𝕜:=ℝ)
      (((b.smooth.continuous_fderiv (by simp)).comp
        (continuous_const.add (continuous_id'.smul continuous_const))).clm_apply continuous_const))
  change ‖slopeChord G x z u‖ₑ ≤ _
  rw [slopeChord,intervalIntegral.integral_add (f.intervalIntegrable _ _) (a.intervalIntegrable _ _),
    show (∫ t in (0:ℝ)..1,t*inner ℝ z (fderiv ℝ G (x+t • z) u.val)) = _ from
      bend_inner b u x z,mul_add]
  apply (enorm_add_le _ _).trans
  apply add_le_add
  · apply (straight D s X x z u.val).trans
    rw [←ofReal_norm_eq_enorm,u.property]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (grow_one _ _)) _
  · apply (enorm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun j _ => weighted_bend D hr hs s u x z X j)).trans_eq
    rw [←Finset.mul_sum,gauge,ENNReal.ofReal_mul (sqrt_nonneg _)]
    ac_rfl

include hr r1 hs h1 in
theorem shifted_slope (a : ShiftBound A U) :
    ‖slopeChord (field D s r X + A) x z u‖ₑ ≤
      ENNReal.ofReal (grow σ z)*variation D s r σ U u X x z := by
  rw [slope_add u x z (FlatPhoton.smooth D s hr X) a.smooth,variation,mul_add]
  apply (enorm_add_le _ _).trans
  refine add_le_add (field_slope D hr r1 hs s u x z X) ?_
  rw [Real.enorm_eq_ofReal_abs,←ENNReal.ofReal_mul (grow_pos _ _).le]
  apply ENNReal.ofReal_le_ofReal
  apply (bounded_slope u x z a).trans
  nlinarith only [mul_le_mul_of_nonneg_right (norm_le_grow z hs h1) a.nn,
    mul_le_mul_of_nonneg_right (grow_one σ z) a.nn]


end UV.CriticalWilson.MixedNorm
