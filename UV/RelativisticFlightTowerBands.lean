import UV.RelativisticFlightTowerCompactBand

/-! Spectral slots, including the two signs, come from compactness of the inverse. No dimension or level cut is used. -/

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

def index:Type:=(D.spectrum M x).choose

def modes:HilbertBasis (D.index M x) ℂ D.Space:=(D.spectrum M x).choose_spec.choose

def band:D.index M x→ℝ:=(D.spectrum M x).choose_spec.choose_spec.choose

theorem acts (j:D.index M x):
    D.domain M x (D.modes M x j) ((D.band M x j:ℂ) • D.modes M x j) ∧
    limit M x≤|D.band M x j|:=(D.spectrum M x).choose_spec.choose_spec.choose_spec j

theorem nonzero (j:D.index M x):D.band M x j≠0:=
  abs_pos.mp ((limit_pos M x).trans_le (D.acts M x j).2)

instance numbered:Countable (D.index M x):=by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : IsSeparable D.C.ν := isSeparable_of_sigmaFinite _
  exact complex_basis_countable (D.modes M x)

def hole:Label→Bool:=Sum.elim (fun _=>false) (fun _=>true)
def polarity (d:Bool):ℝ:=if d then -1 else 1
def filled (j:D.index M x):Bool:=decide (D.band M x j<0)

theorem polarized (j:D.index M x):polarity (D.filled M x j)*D.band M x j=|D.band M x j|:=by
  by_cases a:D.band M x j<0
  · simp [polarity,filled,a,abs_of_neg a]
  simp [polarity,filled,a,abs_of_nonneg (not_lt.mp a)]

theorem oriented (i:Label):polarity (hole i)*D.signed M x i=|D.signed M x i|:=by
  rw [D.magnitude]
  cases i <;> simp [hole,polarity,signed,lab]

theorem inv_at (j:D.index M x) (v:D.Space):
    ⟪D.modes M x j,D.inverse M x v⟫=((D.band M x j)⁻¹:ℝ)*⟪D.modes M x j,v⟫:=by
  have h:=D.symmetry M x (D.acts M x j).1 (D.applied M x v)
  rw [inner_smul_left,Complex.conj_ofReal] at h
  rw [Complex.ofReal_inv,←h,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (D.nonzero M x j))]

end Hop
end Tower
end Model
end UV.OpticalMoment
