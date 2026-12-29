import UV.RelativisticFlightInterval

/-! Inside the measured slab the random increment carries the exact plane phase. Outside it the incoming and outgoing frequencies receive their own unmarked propagators. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}

def early (s u:ℝ):=M.clip (min s u)
def late (s u:ℝ):=M.clip (max s u)
theorem clip_mono:Monotone M.clip:=fun _ _ h=>min_le_min le_rfl (max_le_max le_rfl h)
theorem times_le (s u:ℝ):M.early s u≤M.late s u:=M.clip_mono (min_le_max ..)
theorem time_add (s u:ℝ):
    leading s u+(M.late s u-M.early s u)+trailing M.T s u=|u-s|:=by
  unfold leading late early clip trailing
  have h:=M.ht
  rcases le_total s u with l|l
  · rw [max_eq_right l,min_eq_left l,abs_of_nonneg (sub_nonneg.mpr l)]
    grind
  rw [max_eq_left l,min_eq_right l,abs_of_nonpos (sub_nonpos.mpr l)]
  grind
def intervalFactor (m s u:ℝ) (x y:S):=
  exp (-(leading s u*Flight.energy m ‖x‖+m*(M.late s u-M.early s u)+trailing M.T s u*Flight.energy m ‖y‖))

theorem interval_le (m s u:ℝ) (x y:S):
    M.intervalFactor m s u x y≤exp (-m*|u-s|):=by
  rw [intervalFactor,exp_le_exp,←M.time_add s u]
  have a:=mul_le_mul_of_nonneg_left (energy_ge m ‖x‖) (leading_nn s u)
  have b:=mul_le_mul_of_nonneg_left (energy_ge m ‖y‖) (trailing_nn M.T s u)
  linarith

theorem interval_m {Y:Type} [MeasurableSpace Y] {m s u:Y→ℝ} {x y:Y→S}
    (d:Measurable m) (b:Measurable s) (c:Measurable u) (a:Measurable x) (e:Measurable y):
    Measurable (fun t=>M.intervalFactor (m t) (s t) (u t) (x t) (y t)):=by
  have k:=M.clip_m
  unfold intervalFactor leading early late trailing Flight.energy
  fun_prop

end Model

end UV.OpticalMoment
