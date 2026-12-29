import UV.OpticalEndpointBundleTraceVacuum

/-! A positive sector factor common to all unnormalized terms cancels. Its logarithm contributes the classical magnetic action with the Euclidean sign. -/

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

open UV.SlabPhoton.Vacuum Rotor


def fluxEnergy (n:Site) (e L:ℝ) := 2*π^2*‖omegaTorusInteger n‖^2/(e^2*L)
def sectorWeight (n:Site) (e L:ℝ) := exp (-M.T*fluxEnergy n e L)

theorem sector_positive (n:Site) (e L:ℝ) : 0<M.sectorWeight n e L :=
  exp_pos _

variable (S:Static) (d:Preparation) (n:Site) {e:ℝ}

theorem sector_ratio (N:Term) :
    (N.scale (M.sectorWeight n e S.L)).value /
      ((M.neutralVacuum S d).scale (M.sectorWeight n e S.L)).value=
      N.value/(M.neutralVacuum S d).value := by
  have c : (M.sectorWeight n e S.L:ℂ)≠0:=
    Complex.ofReal_ne_zero.mpr (M.sector_positive ..).ne'
  rw [Term.value_scale,Term.value_scale,mul_div_mul_left _ _ c]

theorem sector_log (he:e≠0) (hL:0<S.L) :
    0≤fluxEnergy n e S.L ∧
    log ((M.neutralVacuum S d).scale (M.sectorWeight n e S.L)).value.re=
      -M.T*fluxEnergy n e S.L+log (M.neutralVacuum S d).value.re := by
  refine ⟨by unfold fluxEnergy;positivity,?_⟩
  rw [Term.value_scale,Complex.re_ofReal_mul,log_mul (M.sector_positive ..).ne'
    (M.sector_strict S d).1.ne',sectorWeight,log_exp]

end Model

end UV.OpticalMoment
