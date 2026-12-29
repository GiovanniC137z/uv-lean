import UV.RelativisticFlightTowerPair
import UV.RelativisticFlightTowerReversal

/-! An actual single-visit pair matrix and its adjoint on the infinite tower. The spin derivative is evaluated before the common optical average. -/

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

def price (b:ℕ):=15*D.factor b
theorem price_nn (b:ℕ):0≤D.price b:=mul_nonneg (by norm_num) (D.factor_nn b)

theorem weighted {a:ℝ} (p:a∈Ioc (0:ℝ) 1) (u:Directions b) (x:S) (i j:State):
    ‖(15*a^14) • D.piece a u x i j‖≤D.price b*Grid.shell 4 x:=by
  have h:=p.1
  rw [norm_smul,Real.norm_of_nonneg (by positivity:0≤15*a^14)]
  apply (mul_le_mul_of_nonneg_left (D.piece_price u x i j p) (by positivity:0≤15*a^14)).trans
  have e:15*a^14*(D.factor b/a^7*Grid.shell 4 x)=a^7*(D.price b*Grid.shell 4 x):=by
    rw [price];field_simp
  rw [e];exact mul_le_of_le_one_left (mul_nonneg (D.price_nn _) (Grid.shell_nn ..))
    (pow_le_one₀ h.le p.2)

theorem shell_le (x:S):Grid.shell 4 x≤1:=rpow_le_one_of_one_le_of_nonpos
  (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)

def link (x:S) (i j:State):ℂ:=∫ a,D.piece a noAxis x i j ∂visits
theorem link_bound (x:S) (i j:State):‖D.link x i j‖≤D.price 0*Grid.shell 4 x:=by
  rw [link,visit_mass]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
    (integrable_const (D.price 0*Grid.shell 4 x))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h=>D.weighted h _ _ _ _)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul]

theorem link_c (i j:State):Continuous (fun x=>D.link x i j):=by
  simp_rw [link,visit_mass]
  apply continuous_of_dominated (bound:=fun _=>D.price 0) _ _ (integrable_const _)
  · exact ae_of_all _ fun a=>continuous_const.smul (D.piece_x a _ i j)
  · intro x
    exact (Measurable.smul (by fun_prop) ((D.piece_m _ i j).comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  exact fun x=>(ae_restrict_mem measurableSet_Ioc).mono fun _ h=>
    (D.weighted h _ x i j).trans (mul_le_of_le_one_right (D.price_nn 0) (shell_le x))

def pair (x:S):Entry State where
  hop _:=D.link x
  m:= (measurable_of_countable (fun z:State × State=>D.link x z.1 z.2)).comp measurable_snd
  C:=D.price 0*Grid.shell 4 x
  nn:=mul_nonneg (D.price_nn _) (Grid.shell_nn ..)
  b _:=D.link_bound x

theorem constant (x:S):Rates.held (D.pair x):=fun _ _ _ _=>rfl

end Hop
end Tower
end Model
end UV.OpticalMoment
