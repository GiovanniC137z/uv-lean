import UV.RelativisticFlightTowerOptical

/-! Absolute convergence includes repeated ends on one integration variable. Seven powers for both weights and the Gaussian plus at most one fractional-power loss leave six spare powers of height. -/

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
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
open UV.FixedShell

namespace Mark
variable {M} (A:Mark M n) (D:Hop)

variable (z:Modes Photon n) (t:ℝ) (x:S) (v:A.Fractions) (i j:State) {a:ℝ}
  (h:0<a) (y:a≤(A.fee D).gain)
include h y

theorem weighted {r:ℝ} (p:r∈Ioc (0:ℝ) 1):
    ‖(15*r^14) • A.raw D z t r x v i j‖≤
      (A.fee D).due M a z*Grid.shell 4 (x+A.delta z v):=by
  have g:=p.1
  obtain ⟨l,b⟩:=A.degree_ok D h y
  have w:=batch M A.list t z p h l
  rw [show A.list.length=A.degree from List.length_ofFn] at w
  have m:=w.trans (mul_le_mul_of_nonneg_right (allowance_many b p) (Fee.paid ..))
  rw [norm_smul,Real.norm_of_nonneg (by positivity:0≤15*r^14),raw,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (D.piece_price (A.polar (A.lookup z)) (x+A.delta z v) i j p) m (norm_nonneg _)
    ((norm_nonneg _).trans (D.piece_price (A.polar (A.lookup z)) (x+A.delta z v) i j p))) (by positivity:0≤15*r^14)).trans
  suffices u:15*r^14*(D.factor A.degree/r^7*Grid.shell 4 (x+A.delta z v)*
      (r⁻¹*(visitsBill M A.list).due M a z))=r^6*((A.fee D).due M a z*Grid.shell 4 (x+A.delta z v)) by
    rw [u]
    exact mul_le_of_le_one_left (mul_nonneg (Fee.paid ..) (Grid.shell_nn ..))
      (pow_le_one₀ g.le p.2)
  rw [A.charged D,Hop.price]
  field_simp

theorem absolute:
    (∫ r,‖A.raw D z t r x v i j‖ ∂visits)≤
      (A.fee D).due M a z*Grid.shell 4 (x+A.delta z v):=by
  rw [visit_mass]
  apply (integral_mono_of_nonneg _
    (integrable_const ((A.fee D).due M a z*Grid.shell 4 (x+A.delta z v))) _).trans_eq
  · rw [setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul]
  · exact .of_forall fun r=>by simp only [Pi.zero_apply,smul_eq_mul];positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r p
  have w:=A.weighted D z t x v i j h y p
  rwa [norm_smul,Real.norm_of_nonneg (by positivity:0≤15*r^14)] at w

theorem mean_bound:‖A.mean D z t x v i j‖≤
    (A.fee D).due M a z*Grid.shell 4 (x+A.delta z v):=
  (norm_integral_le_integral_norm _).trans (A.absolute D z t x v i j h y)

end Mark

end Visits
end Tower
end Model
end UV.OpticalMoment
