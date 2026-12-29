import UV.OpticalEndpointBundleTransport

/-! Dimensionless chord factor. Each transverse and harmonic mark supplies one optical heat length before widening. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

def relativeLength (p:M.Path) (t:ℝ) (x y:Spatial) (k:LiftIndex) :=
  1+‖M.cord x y k‖/(2*M.lapseAt p t)

theorem relative_one (p:M.Path) (t:ℝ) (x y:Spatial) (k:LiftIndex) :
    1≤M.relativeLength p t x y k :=
  le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by have:=M.lapseAt_pos p t; positivity))

theorem absorb_displacement (p:M.Path) (t:ℝ) (x y:Spatial) (k:LiftIndex) :
    ‖M.cord x y k‖ ≤ (2*√M.κ)*M.relativeLength p t x y k*M.pulse (p.val (M.clip t)) := by
  have a:=M.lapseAt_pos p t
  have b:0<M.pulse (p.val (M.clip t)):=M.pulse_pos (p.property _ (M.clip_in _))
  have c:=M.hk
  rw [relativeLength,lapseAt,spread]
  field_simp
  nlinarith [mul_pos (sqrt_pos.mpr c) b]

theorem scaled_image (p:M.Path) (t:ℝ) (x y:Spatial) (k:LiftIndex) (n:ℕ) :
    M.liftedDensity (2*M.lapseAt p t) x y k * M.relativeLength p t x y k ^n ≤
    gain n*M.liftedDensity (4*M.lapseAt p t) x y k := by
  rw [show 4*M.lapseAt p t=2*(2*M.lapseAt p t) by ring]
  exact gaussian_power (mul_pos (by norm_num) (M.lapseAt_pos p t)) (M.cord x y k) n

end Model

end UV.OpticalMoment
