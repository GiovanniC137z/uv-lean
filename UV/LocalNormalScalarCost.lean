import UV.LocalNormalJetLine
import UV.LocalNormalPoissonLift
import UV.RigidSpatialCurrentFourier

/-! A fixed unit Gaussian displacement carries all spatial moments, even at coincident or equal-time scalar vertices. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.RigidFinish Clock
namespace Scalar
local notation "R" => (ℝ × ℝ)
local notation "Ω" => ((ℝ × ℝ) × S)

def mass (y:S):ℝ:=twoBandDisplacementDensity 1 y
def budget (y:S):ℝ:=mass y*(2*(1+‖y‖))^4

theorem mass_nn (y:S):0≤mass y:=by unfold mass twoBandDisplacementDensity;positivity

theorem moment (n:ℕ):Integrable (fun y=>‖y‖^n*mass y):=by
  have q (z:S):‖twoBandDisplacementDensity 1 z‖=mass z:=Real.norm_of_nonneg (mass_nn z)
  simpa only [Complex.ofReal_one,one_mul,Complex.norm_real,
    q]
    using twoBand_displacement_density_moment 1 (by norm_num:(0:ℝ)<1) n

theorem budget_pos (y:S):0≤budget y:=mul_nonneg (mass_nn y) (by positivity)
theorem budget_i:Integrable budget:=by
  have h:Integrable mass:=by simpa using moment 0
  refine ((h.add (moment 4)).const_mul 256).mono' (by unfold budget mass
                                                       twoBandDisplacementDensity;fun_prop) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (budget_pos y),budget]
  change _≤256*(mass y+‖y‖^4*mass y)
  rw [←one_add_mul,mul_comm (1+‖y‖^4),←mul_assoc,mul_comm 256,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_nn y)
  rcases le_total ‖y‖ 1 with e|e
  · refine le_trans (pow_le_pow_left₀ (by positivity) (by linarith:2*(1+‖y‖)≤4) 4) ?_
    nlinarith [show 0≤‖y‖^4 by positivity]
  refine le_trans (pow_le_pow_left₀ (by positivity) (by linarith:2*(1+‖y‖)≤4*‖y‖) 4) ?_
  rw [mul_pow];linarith

def loc (d:ℝ) (z:S) (p:Ω):S:=z-√(shift d p.1) • p.2

theorem ratio (d:ℝ) (z:S) (p:Ω):
    (1+‖z‖)^4/(1+‖loc d z p‖)^4≤(1+shift d p.1)^4*(2*(1+‖p.2‖))^4:=by
  have e:=pos d p.1
  have h:√(shift d p.1)≤1+shift d p.1:=by
    nlinarith [sq_sqrt e,sq_nonneg (√(shift d p.1)-1)]
  have t:=norm_sub_norm_le z (√(shift d p.1) • p.2)
  rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)] at t
  rw [div_le_iff₀ (by positivity),←mul_pow,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  change ‖z‖-√(shift d p.1)*‖p.2‖≤‖loc d z p‖ at t
  refine le_trans ?_ (show (1+shift d p.1)*(2*(1+‖p.2‖))+‖loc d z p‖≤_ from ?_)
  · nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg p.2),norm_nonneg p.2]
  nlinarith [show 1≤(1+shift d p.1)*(2*(1+‖p.2‖)) from
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [norm_nonneg p.2]),
    norm_nonneg (loc d z p)]

end Scalar
end UV.LocalNormal
