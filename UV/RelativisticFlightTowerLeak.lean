import UV.RelativisticFlightTowerBands

/-! Exact cross-polarization estimate from the graph equation in the onsite basis. We keep the spatial weight before summing all levels. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)

theorem opposite (i:Label) (j:D.index M x) (h:hole i≠D.filled M x j):
    M.m≤|D.band M x j-D.signed M x i|:=by
  have lo:= (D.rates M x).lo (lab i)
  have hp:=M.hm
  cases i with
  | inl i=>
    have a:D.band M x j<0:=by simpa [hole,filled] using h
    change M.m≤(D.rates M x).speed i at lo
    rw [signed,abs_of_neg (by linarith)]
    linarith
  | inr i=>
    have a:0≤D.band M x j:=by simpa [hole,filled] using h
    change M.m≤(D.rates M x).speed i at lo
    rw [signed,abs_of_pos (by linarith)]
    linarith

def leak (i:Label) (j:D.index M x):ℝ:=
  if hole i=D.filled M x j then 0 else ‖⟪D.onsite i,D.modes M x j⟫‖^2

theorem leak_nn (i:Label) (j:D.index M x):0≤D.leak M x i j:=by unfold leak;split <;> positivity

theorem leak_le (i:Label) (j:D.index M x):
    D.leak M x i j≤M.m⁻¹^2*‖⟪D.mix x (D.onsite i),D.modes M x j⟫‖^2:=by
  unfold leak;split
  · positivity
  next h=>
    have a:=(D.acts M x j).1 i
    rw [inner_sub_right,inner_smul_right,←D.mix_self] at a
    have w:⟪D.mix x (D.onsite i),D.modes M x j⟫=((D.band M x j:ℂ)-(D.signed M x i:ℂ))*⟪D.onsite i,D.modes M x j⟫:=by linear_combination -a
    rw [←mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [inv_mul_eq_div,le_div_iff₀ M.hm,w,
      ←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (D.opposite M x i j h) (norm_nonneg _)

theorem mass_row (u:D.Space):
    HasSum (fun j=>‖⟪u,D.modes M x j⟫‖^2) (‖u‖^2):=by
  have a:=lp.hasSum_norm (p:=2) (by norm_num) ((D.modes M x).repr u)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply] at a
  simpa only [norm_inner_symm _ u] using a

theorem row (i:Label):Summable (D.leak M x i) ∧
    (∑' j,D.leak M x i j)≤M.m⁻¹^2*‖D.mix x (D.onsite i)‖^2:=by
  have a:=(D.mass_row M x (D.mix x (D.onsite i))).mul_left (M.m⁻¹^2)
  have b:=a.summable.of_nonneg_of_le (D.leak_nn M x i) (D.leak_le M x i)
  exact ⟨b,hasSum_le (D.leak_le M x i) b.hasSum a⟩

end Hop
end Tower
end Model
end UV.OpticalMoment
