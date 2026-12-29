import UV.CriticalWilsonWave
import UV.CriticalWilsonLaw

/-! Point evaluations of the complete Maxwell field. Scaling by r yields a common Gaussian moment bound at every torus point. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical

variable (s:ℝ) (j:Fin 4) (X:Sample)

include hr in
theorem component_series (x:V):HasSum (fun k=>FlatPhoton.read D r (osAxis j) X k * wave k ⟪D.mom k,x⟫)
    (component D r (osAxis j) X (coverPoint (pull D x))):=by
  have h:Summable (fun k=>FlatPhoton.read D r (osAxis j) X k * wave k ⟪D.mom k,x⟫):=by
    apply Summable.of_norm_bounded (cost D hr (osAxis j) X 0)
    intro k
    rw [Real.norm_eq_abs,abs_mul,pow_zero,one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (wave_le _ _) (abs_nonneg _)
  rw [component_on_cover D hr]
  simpa only [wave_eq,smul_eq_mul] using h.hasSum

include hr in
theorem field_series (x:V):HasSum (fun k=>FlatPhoton.read D r (osAxis j) X k * (s*wave k ⟪D.mom k,x⟫))
    (field D s r X x j):=by
  convert (component_series D hr j X x).mul_left s using 1
  funext k
  ring

def fieldCost (s:ℝ):=varCost D*(s^2*2)

include hr r1 in
theorem field_normal (x:V): Normal (fieldCost D s) (fun X=>r * field D s r X x j):=by
  apply read_law D (r:=r) (osAxis j) (fun k=>r*(s*wave k ⟪D.mom k,x⟫))
  · intro X
    convert (field_series D hr s j X x).mul_left r using 1
    funext k
    ring
  intro F
  have c:∀ k:MeanZeroMode, (r*(s*wave k ⟪D.mom k,x⟫))^2≤r^2*(s^2*2):=by
    intro k
    rw [mul_pow,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [sq_abs,sq_sqrt (by norm_num:(0:ℝ)≤2)] using
      pow_le_pow_left₀ (abs_nonneg _) (wave_le k ⟪D.mom k,x⟫) 2
  apply (Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (c k)
    (show 0≤heatVariance D r k from sq_nonneg _))).trans
  rw [←Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right (field_sum D hr r1 F) (by positivity)).trans_eq
  unfold fieldCost
  field_simp


end UV.CriticalWilson
