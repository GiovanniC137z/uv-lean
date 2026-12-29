import UV.RelativisticFlightTowerCooling
import UV.RelativisticFlightTowerSymbol

/-! The spatial spin and the normal matrix receive the very same optical visit. Independent spin entries are real-linear components of the vector symbol. -/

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

structure Hop where
  C:Collar
  g:ℝ
  l:ℤ
  spin:Fin 2→Fin 2→S→L[ℝ]ℂ

namespace Hop
variable (D:Hop)

def spinSize:=∑ i,∑ j,‖D.spin i j‖
theorem spin_nn:0≤D.spinSize:=Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>norm_nonneg _
theorem component (i j:Fin 2):‖D.spin i j‖≤D.spinSize:=
  (Finset.single_le_sum (f:=fun j=>‖D.spin i j‖) (fun _ _=>norm_nonneg _)
    (Finset.mem_univ j)).trans
  (Finset.single_le_sum (f:=fun i=>∑ j,‖D.spin i j‖)
    (fun _ _=>Finset.sum_nonneg fun _ _=>norm_nonneg _) (Finset.mem_univ i))

def piece (a:ℝ) (u:Directions b) (x:S) (i j:State):ℂ:=
  D.C.coeff D.l a i j • D.spin i.2 j.2 (jet D.g a u x)
def factor (b:ℕ):=16*64*D.spinSize*(hop_derivatives zero_lt_one D.g b).choose
theorem factor_nn (b:ℕ):0≤D.factor b:=
  mul_nonneg (mul_nonneg (by norm_num) D.spin_nn) (hop_derivatives zero_lt_one D.g b).choose_spec.1

theorem piece_price (u:Directions b) (x:S) (i j:State) {a:ℝ} (p:a∈Ioc (0:ℝ) 1):
    ‖D.piece a u x i j‖≤D.factor b/a^7*Grid.shell 4 x:=by
  let J:=hop_derivatives zero_lt_one D.g b
  have t:=J.choose_spec.1
  have r:=D.spin_nn
  have v:=p.1
  rw [piece,norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul (D.C.price _ p _ _) ((D.spin i.2 j.2).le_opNorm _) (norm_nonneg _)
    (by positivity)).trans
  have h:‖jet D.g a u x‖≤a⁻¹*(J.choose*(64/a^4*Grid.shell 4 x)):=by
    rw [jet,norm_smul,Real.norm_of_nonneg (by positivity:0≤a⁻¹)]
    exact mul_le_mul_of_nonneg_left (((mark_norm _ _ _).trans (J.choose_spec.2 _)).trans
      (mul_le_mul_of_nonneg_left (gaussian _ p) t)) (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (D.component _ _) h (norm_nonneg _) r)
    (by positivity:0≤16/a^2)).trans_eq
  unfold factor J;ring

theorem piece_x (a:ℝ) (u:Directions b) (i j:State):
    Continuous (fun x=>D.piece a u x i j):=by
  have c:=mark_cont (vhop_smooth D.g 1) u
  exact continuous_const.smul ((D.spin i.2 j.2).continuous.comp
    (continuous_const.smul (c.comp (continuous_const.smul continuous_id))))

theorem piece_m (u:Directions b) (i j:State):Measurable (fun z:ℝ × S=>D.piece z.1 u z.2 i j):=by
  have c:=mark_cont (vhop_smooth D.g 1) u
  exact ((D.C.coeff_c ..).measurable.comp measurable_fst).smul
    ((D.spin i.2 j.2).continuous.measurable.comp (measurable_fst.inv.smul
      (c.measurable.comp (measurable_fst.smul measurable_snd))))

end Hop

end Tower

end Model

end UV.OpticalMoment
