import UV.RelativisticFlightTowerAverage

/-! Undoing the coordinate weights leaves precisely the physical two-heat-transfer spin hop at zero field. -/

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
open UV.FixedShell
open UV.Flight
variable {b:ℕ}
namespace Hop
variable (D:Hop)

def symbol (a:ℝ) (x:S) (i j:State):ℂ:=
  D.C.character D.l a i.1 j.1 • D.spin i.2 j.2 ((D.g*exp (-(a*‖x‖)^2)) • x)

theorem cancel {a:ℝ} (h:0<a) (x:S) (i j:State):
    (D.C.w i:ℂ)*((D.C.w j:ℂ)*D.piece a noAxis x i j)=D.symbol a x i j:=by
  have w:=use_jet D.g a noAxis x
  rw [FixedShell.mark,iteratedFDeriv_zero_apply,pow_zero,one_smul,base_form _ h] at w
  have u:(D.C.w i:ℂ)≠0:=by exact_mod_cast (D.C.w_pos i).ne'
  have v:(D.C.w j:ℂ)≠0:=by exact_mod_cast (D.C.w_pos j).ne'
  simp only [piece,←w,symbol,Complex.real_smul,Collar.coeff,Complex.ofReal_div,Complex.ofReal_mul]
  field_simp

def bare (x:S):D.C.H→L[ℂ]D.C.H:=operator D.C.ν ((D.pair x).atTime 0)
theorem measured (x:S) (i j:State):
    ⟪D.C.basis i,D.bare x (D.C.basis j)⟫=∫ a,D.symbol a x i j ∂visits:=by
  rw [bare,D.C.matrix]
  change (D.C.w i:ℂ)*((D.C.w j:ℂ)*D.link x i j)=_
  rw [link,←integral_const_mul,←integral_const_mul]
  exact integral_congr_ae (visit_full.mono fun a ha=>D.cancel ha.1 x i j)

theorem physical_bound (x:S) (i j:State):
    ‖⟪D.C.basis i,D.bare x (D.C.basis j)⟫‖≤
      D.C.w i*(D.C.w j*(D.price 0*Grid.shell 4 x)):=by
  rw [bare,D.C.matrix,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (D.C.w_pos i).le,Real.norm_of_nonneg (D.C.w_pos j).le]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (D.link_bound x i j)
    (D.C.w_pos j).le) (D.C.w_pos i).le

end Hop
end Tower
end Model
end UV.OpticalMoment
