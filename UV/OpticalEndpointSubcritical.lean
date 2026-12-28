import UV.OpticalEndpointVectors
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Below the inverse-square endpoint the occupied potential is infinitesimal in form norm, without restricting its coupling constant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
def inverse (s r : ℝ) := |r|^(-s)
theorem inverse_nn (s r : ℝ) : 0 ≤ inverse s r := Real.rpow_nonneg (abs_nonneg _) _
theorem inverse_ct (s : ℝ) : ContinuousOn (inverse s) (Ioi 0) := by
  apply continuous_abs.continuousOn.rpow_const
  exact fun r hr => Or.inl (abs_ne_zero.mpr (show 0<r from hr).ne')

def power {s : ℝ} (hs : s<2) : Cost where
  V := inverse s
  nn := inverse_nn _
  measurable := continuous_abs.measurable.pow_const _
  cont := inverse_ct s
  small := by
    have i : IntegrableOn (fun r:ℝ=>r^(-s+1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    apply Integrable.congr i
    filter_upwards [radial_in] with r hr
    rw [inverse,abs_of_pos hr.1,Real.rpow_add_one hr.1.ne',mul_comm]

def scale (P : Cost) {c : ℝ} (hc : 0≤c) : Cost where
  V r := c*P.V r
  nn r := mul_nonneg hc (P.nn _)
  measurable := measurable_const.mul P.measurable
  cont := continuousOn_const.mul P.cont
  small := (P.small.const_mul c).congr (.of_forall fun _=>by ring)

def plus (P Q : Cost) : Cost where
  V r := P.V r+Q.V r
  nn r := add_nonneg (P.nn _) (Q.nn _)
  measurable := P.measurable.add Q.measurable
  cont := P.cont.add Q.cont
  small := (P.small.add Q.small).congr (.of_forall fun r=>by simp [mul_add])

def occupy (P : Cost) {T : ℝ} (p : RadialHistory T) := neutralRadialOccupation P.V p

theorem sampled_cont (P : Cost) {T : ℝ} (p : RadialHistory T) :
    ContinuousOn (fun t=>P.V (p.val t)) (Icc 0 T) :=
  P.cont.comp p.val.continuous.continuousOn p.property

theorem occupy_nonneg (P : Cost) {T : ℝ} (ht : 0<T) (p : RadialHistory T) :
    0≤occupy P p := intervalIntegral.integral_nonneg ht.le fun _ _ => P.nn _

theorem occupy_scale (P : Cost) {T c : ℝ} (hc : 0≤c) (p : RadialHistory T) :
    occupy (scale P hc) p=c*occupy P p :=
  intervalIntegral.integral_const_mul c _

theorem occupy_add (P Q : Cost) {T : ℝ} (ht : 0<T) (p : RadialHistory T) :
    occupy (plus P Q) p=occupy P p+occupy Q p :=
  intervalIntegral.integral_add ((sampled_cont P p).intervalIntegrable_of_Icc ht.le)
    ((sampled_cont Q p).intervalIntegrable_of_Icc ht.le)

end UV.OpticalMoment
