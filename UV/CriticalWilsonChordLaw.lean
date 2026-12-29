import UV.CriticalWilsonDifferentiate
import UV.CriticalWilsonOscVariance

/-! The weighted line integral of the physical Maxwell derivative is a continuous linear readout of the same real sample. No independent fields are introduced for separate endpoints. -/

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

def bend (A:V→V) (x z:V) (u:UnitVector V) (j:Fin 4):=
  ∫ t in (0:ℝ)..1,t*(fderiv ℝ A (x+t • z) u.val) j

variable (s:ℝ) (j:Fin 4) (x z:V) (u:UnitVector V)

include hr in
theorem bend_series (X:Sample): HasSum (fun k=>FlatPhoton.read D r (osAxis j) X k *
    (s*chordMode D k x z u)) (bend (field D s r X) x z u j):=by
  let f (k:MeanZeroMode) (t:ℝ):= t * modeD D s j X r k (x+t • z) u.val
  have he (k:MeanZeroMode):(∫ t in (0:ℝ)..1,f k t)=
      FlatPhoton.read D r (osAxis j) X k * (s*chordMode D k x z u):=by
    simp only [chordMode,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f,modeD,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  simp_rw [←he]
  unfold bend
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _=>modeM D s j X r k)
  · intro k
    apply Continuous.aestronglyMeasurable
    simp only [f,modeD,transversal,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have h:=speed_cont k
    fun_prop
  · intro k
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    dsimp only [f]
    rw [norm_mul,Real.norm_of_nonneg ht.1.le]
    apply (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
    apply ((modeD D s j X r k _).le_opNorm u.val).trans
    rw [u.property,mul_one]
    exact modeD_bound D s j X k _
  · exact .of_forall fun _ _=>modeM_sum D hr s j X
  · exact intervalIntegrable_const
  exact .of_forall fun t _=>(differentiated D hr s j X (x+t • z) u).mul_left t

include hr r1 in
theorem chord_normal {σ:ℝ} (hs:0<σ) (hσ:σ≤1):Normal (chordCost D s)
    (fun X=>(‖z‖/gauge r σ z)*bend (field D s r X) x z u j):=by
  apply read_law D (r:=r) (osAxis j) _ _ (osc_variance D hr r1 s x z u hs hσ)
  intro X
  convert (bend_series D hr s j x z u X).mul_left (‖z‖/gauge r σ z) using 1
  funext k
  ring


end UV.CriticalWilson
