import UV.LocalNormalPieceFourier
import UV.LocalNormalScalarIntegrable

/-! Exact spatial Fourier factors for a translated Poisson packet and a unit heat displacement, with the positive spatial phase. -/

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

theorem translated {a:ℝ} (p:0<a) (y k:S):
    fourier k (fun z=>(poissonDensity a (z-y):ℂ))=
    twoBandDisplacementWave k y*(exp (-a*‖k‖):ℂ):=by
  have e:=poisson_forward p (-k)
  rw [norm_neg] at e
  rw [fourier,←integral_add_right_eq_self _ y,←e,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [add_sub_cancel_right,twoBandDisplacementWave,inner_add_left,
    inner_neg_right,Complex.ofReal_neg,neg_neg,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

theorem unit (k:S) {s:ℝ} (q:0≤s):
    (∫ y:S,twoBandDisplacementWave k (√s • y)*(mass y:ℂ))=
    (exp (-(‖k‖^2)*s):ℂ):=by
  have e:=twoBand_displacement_fourier 1 (by norm_num:(0:ℝ)<1) (√s • k)
  rw [twoBandSpatialHop,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,
    sq_sqrt q,one_pow,one_mul,one_mul,show -(s*‖k‖^2)=-(‖k‖^2)*s by ring] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards with y
  simp only [Complex.ofReal_one,one_mul,mass,twoBandDisplacementWave,
    real_inner_smul_left,real_inner_smul_right]

theorem move {a:ℝ} (p:0<a) (k:S) (m d:ℝ) (r:Ω):
    fourier k (part m d a r)=((rate m d r.1:ℂ)*exp (-a*‖k‖))*
      (twoBandDisplacementWave k (√(Clock.shift d r.1) • r.2)*(mass r.2:ℂ)):=by
  unfold part loc
  simp only [Complex.ofReal_mul]
  rw [Clock.fourier_const _ _ (fun z=>(poissonDensity a (z-√(Clock.shift d r.1) • r.2):ℂ)),
    translated p]
  ring

end Scalar
end UV.LocalNormal
