import UV.MovingSeamMaxTestsHeat

/-! A test which agrees in the interior with a C² function. Values outside the open radial interval play no part in the generator computation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

structure Probe where
  H : Test
  p : ℝ → ℝ
  q : ℝ → ℝ
  d : ℝ → ℝ
  read : ∀ r ∈ Ioo (0:ℝ) 1, H.f r = p r
  dp : ∀ r, HasDerivAt p (q r) r
  dq : ∀ r, HasDerivAt q (d r) r
  cd : Continuous d

namespace Probe
variable (P : Probe)

theorem cp : Continuous P.p := continuous_iff_continuousAt.mpr (fun r => (P.dp r).continuousAt)
theorem cq : Continuous P.q := continuous_iff_continuousAt.mpr (fun r => (P.dq r).continuousAt)

def identity : Probe where
  H := one
  p _ := 1
  q _ := 0
  d _ := 0
  read _ _ := rfl
  dp _ := hasDerivAt_const _ _
  dq _ := hasDerivAt_const _ _
  cd := continuous_const

def squared : Probe where
  H := times P.H P.H
  p r := P.p r ^ 2
  q r := 2*P.p r*P.q r
  d r := 2*P.q r ^ 2 + 2*P.p r*P.d r
  read r h := by simp [times,P.read _ h,sq]
  dp r := by
    convert (P.dp r).pow 2 using 1
    norm_num
  dq r := by
    convert ((P.dp r).const_mul 2).mul (P.dq r) using 1
    ring
  cd := (continuous_const.mul (P.cq.pow 2)).add ((continuous_const.mul P.cp).mul P.cd)

def generator (r : ℝ) :=
  energy*(P.p r/baseScale)*mode r - 2*(P.q r/baseScale)*deriv mode r -
      (P.d r/baseScale)*mode r

open private UV.OpticalPairVolume.smooth_neutral_mode from UV.OpticalVolumeHeatLaw

theorem cg : Continuous P.generator := by
  have h := UV.OpticalPairVolume.smooth_neutral_mode neutralFrequency
  have h' := (contDiff_infty_iff_deriv.mp h).2
  exact (((continuous_const.mul (P.cp.div_const _)).mul h.continuous).sub
    ((continuous_const.mul (P.cq.div_const _)).mul h'.continuous)).sub ((P.cd.div_const _).mul h.continuous)

def source := radialComplexLift (regularRadial P.generator P.cg)

theorem source_coe : (P.source : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (P.generator r : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (regularRadial P.generator P.cg),
    regularRadial_coe P.generator P.cg] with r h e
  exact h.trans (congrArg Complex.ofReal e)

end Probe

end UV.MovingChargedDepth.Maximal
