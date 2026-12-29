import UV.CriticalWilsonWave

/-! The weighted directional derivative of a real wave along a chord. Integration by parts gives the longitudinal reciprocal factor with a uniform estimate at resonance. -/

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

variable (k:MeanZeroMode) (a b:ℝ)

def drift := ∫ t in (0:ℝ)..1,t*speed k (a+t*b)

theorem drift_mul :
    drift k a b * b = wave k (a+b) - ∫ t in (0:ℝ)..1, wave k (a+t*b):=by
  have d (t:ℝ):HasDerivAt (fun y=>wave k (a+y*b)) (speed k (a+t*b)*b) t:=by
    simpa only [one_mul,Function.comp_def] using
      (wave_der k (a+t*b)).comp t (((hasDerivAt_id' t).mul_const b).const_add a)
  have hw:Continuous (fun t=>wave k (a+t*b)):=continuous_iff_continuousAt.mpr fun t=>(d t).continuousAt
  have hv:Continuous (fun t=>speed k (a+t*b)*b):=((speed_cont k).comp
    (continuous_const.add (continuous_id'.mul continuous_const))).mul continuous_const
  have w:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) (u':=fun _:ℝ=>1) continuous_id'.continuousOn hw.continuousOn
    (fun t _=>hasDerivAt_id' t) (fun t _=>d t)
    (continuous_const.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  simpa only [drift,←intervalIntegral.integral_mul_const,one_mul,zero_mul,sub_zero,mul_assoc] using w

theorem drift_le :
    |drift k a b|≤ (3*√2)*(1+|b|)⁻¹:=by
  have d:|drift k a b|≤√2:=by
    unfold drift
    rw [←Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=√2) _).trans (by simp)
    intro t ht
    rw [Real.norm_eq_abs,abs_mul]
    rw [uIoc_of_le zero_le_one] at ht
    exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_pos ht.1];exact ht.2)).trans
      (speed_le k _)
  have bnd: |∫ t in (0:ℝ)..1,wave k (a+t*b)|≤√2:=by
    rw [←Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=√2) _).trans (by simp)
    intro t _
    exact (Real.norm_eq_abs _).trans_le (wave_le k _)
  have c:|drift k a b| *|b|≤√2+√2:=by
    rw [←abs_mul,drift_mul]
    exact (abs_sub _ _).trans (add_le_add (wave_le k _) bnd)
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [c,d]

def chordMode (x z:V) (u:UnitVector V):=
  ∫ t in (0:ℝ)..1,t*transversal D k (x+t • z) u.val

theorem chordMode_le (x z:V) (u:UnitVector V):
    |chordMode D k x z u|≤3*√2*(1+|⟪D.mom k,z⟫|)⁻¹*‖D.mom k‖:=by
  have e:chordMode D k x z u = drift k ⟪D.mom k,x⟫ ⟪D.mom k,z⟫*⟪D.mom k,u.val⟫:=by
    simp only [chordMode,drift,transversal,ContinuousLinearMap.smul_apply,innerSL_apply,
      smul_eq_mul,inner_add_right,real_inner_smul_right,←intervalIntegral.integral_mul_const,mul_assoc]
  rw [e,abs_mul]
  exact mul_le_mul (drift_le k _ _) ((abs_real_inner_le_norm _ _).trans_eq
    (by rw [u.property,mul_one])) (abs_nonneg _) (by positivity)


end UV.CriticalWilson
