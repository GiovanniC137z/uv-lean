import UV.OpticalEndpointArbitraryCorner
import UV.OpticalEndpointArbitrarySpread
import UV.OpticalEndpointOrderedWave

/-! Scalar and spinor multipliers of the very same lifted Wilson chord. The scalar uses a single active entry. The derivative acts on the heat kernel before transport. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator


def scalarBit (i j:Slot) : ℂ := if i=0 ∧ j=0 then 1 else 0
def matrixWeight (s:ℝ) (z:Spatial) (i j:Slot) : ℂ :=
  if M.E.b=0 then scalarBit i j else Complex.I*corner z i j/((-2*s^2:ℝ):ℂ)

theorem weight_flip (s:ℝ) (z:Spatial) (i j:Slot) :
    M.matrixWeight s (-z) j i=conj (M.matrixWeight s z i j) := by
  have e:conj (corner z i j)=corner z j i:=congrArg (fun A:Spin=>A j i) (corner_star z)
  unfold matrixWeight
  split
  · by_cases h:i=0 ∧ j=0
    · simp [scalarBit,h.1,h.2]
    · simp [scalarBit,h,mt And.symm h]
  · rw [corner_odd,Matrix.neg_apply,map_div₀,map_mul,Complex.conj_I,e,Complex.conj_ofReal]
    ring

theorem weight_meas {Y:Type} [MeasurableSpace Y] {s:Y→ℝ} {z:Y→Spatial}
    {i j:Y→Slot} (hs:Measurable s) (hz:Measurable z) (hi:Measurable i) (hj:Measurable j) :
    Measurable (fun y=>M.matrixWeight (s y) (z y) (i y) (j y)) := by
  have w:Measurable (fun t:(Slot × Slot) × Spatial=>corner t.2 t.1.1 t.1.2) :=
    measurable_from_prod_countable_right (fun a=>(corner_ct a.1 a.2).measurable)
  unfold matrixWeight
  split_ifs
  · exact (measurable_of_countable (fun l:Slot × Slot=>scalarBit l.1 l.2)).comp (hi.prodMk hj)
  · exact (measurable_const.mul (w.comp ((hi.prodMk hj).prodMk hz))).div (by fun_prop)

theorem entry_width {s:ℝ} (hs:0<s) (z:Spatial) (i j:Slot) :
    ‖M.matrixWeight s z i j‖*twoBandDisplacementDensity s z ≤
      8*s⁻¹^M.E.b*twoBandDisplacementDensity (2*s) z := by
  have h:0≤twoBandDisplacementDensity s z:=by unfold twoBandDisplacementDensity;positivity
  rcases M.E.slots with b|b
  · have c:‖scalarBit i j‖≤1:=by unfold scalarBit;split <;> simp
    simp only [matrixWeight,b,pow_zero,mul_one]
    exact (mul_le_of_le_one_left h c).trans (wider_density hs z).1
  · have k:0<2*s^2:=by positivity
    simp only [matrixWeight,b,one_ne_zero,if_false,pow_one,norm_div,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,neg_mul,abs_neg,abs_of_pos k]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (corner_bound z i j) k.le) h).trans
      (wider_density hs z).2

end Model

end UV.OpticalMoment
