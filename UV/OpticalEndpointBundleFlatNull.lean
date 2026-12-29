import UV.OpticalEndpointBundleFlatSplit

/-! Null diagonal transfer forces every shorter dyadic prefix to have zero pairing against every endpoint state. -/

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

variable (S:Static)
variable (w:Rotor.Cell)

theorem flat_comparison (v:State) :
    (∫ q,M.reflected (M.half.flatAmp S w v) q ∂M.geometry).re≤(M.flatPair S w v v).re ∧
    (M.flatPair S w v v).im=0 := by
  obtain ⟨I,h,⟨d⟩⟩:=has_complex_basis M.meshLaw
  exact M.gram_comparison d (M.half.conversion S w) (M.half.conversion_m S w d)
    (fun q=>M.half.relay_square M.meshLaw (M.half.flatEntry S q w) M.half.defaultBasis d)
    (M.half.flatAmp_m S w v) (M.lower_int S w v) (M.flat_integrable S w v v)
    (M.good_geo.mono fun q a=>M.lower_exact S w d v q a)

theorem flat_nonneg (v:State) : 0≤(M.flatPair S w v v).re :=
  (M.reflected_positive (M.half.flatAmp_m S w v) (M.lower_int S w v)).1.trans
    (M.flat_comparison S w v).1

theorem flat_halve {v:State} (h:(M.flatPair S w v v).re=0) (u:State) :
    M.half.flatPair S w v u=0 := by
  have m:=M.half.flatAmp_m S w v
  have i:=M.lower_int S w v
  have a := (M.reflected_positive m i).1
  have b := M.null_center m i (le_antisymm ((M.flat_comparison S w v).1.trans_eq h) a)
  exact M.half.null_pairing m b (state_m u) (M.half.flat_integrable S w v u)

theorem flat_prefix_zero {v:State} (h:(M.flatPair S w v v).re=0) (n:ℕ) (u:State) :
    (M.shorter (n+1)).flatPair S w v u=0 := by
  induction n generalizing u with
  | zero => exact M.flat_halve S w h u
  | succ n ih =>
    exact (M.shorter (n+1)).flat_halve S w (by rw [ih v];rfl) u

end Model

end UV.OpticalMoment
