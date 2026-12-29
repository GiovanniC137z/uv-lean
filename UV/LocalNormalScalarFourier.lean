import UV.LocalNormalPoissonShift

/-! Identification with the massive scalar mass-shell multiplier before its factor 1/2, at every time difference including zero. -/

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

theorem recover {m a:ℝ} (p:0<m) (h:0<a) (d:ℝ) (k:S):
    fourier k (fun z=>line m d z a)=
    (exp (-a*‖k‖):ℂ)*((exp (-√(m^2+‖k‖^2)*|d|)*(√(m^2+‖k‖^2))⁻¹:ℝ):ℂ):=by
  have j:=part_i p h d
  have u:Integrable (fun r=>fourier k (part m d a r)) (Clock.green.measure.prod volume):=by
    let f:=fun r:Ω × S=>twoBandDisplacementWave k r.2*part m d a r.1 r.2
    have l:Integrable f (law.prod volume):=by
      refine j.norm.mono' ?_ (ae_of_all _ (fun y=>by
        simp only [f,Function.uncurry,norm_mul,twoBand_displacement_wave_norm,one_mul,le_refl]))
      exact (show Measurable (fun r:Ω × S=>twoBandDisplacementWave k r.2) by
        unfold twoBandDisplacementWave;fun_prop).aestronglyMeasurable.mul j.1
    exact l.integral_prod_left
  refine (mix j k).trans ?_
  have e:=Clock.green.multiplier p d k
  rw [Clock.coeff] at e
  rw [law,integral_prod _ u,←e,←integral_complex_ofReal,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp_rw [move h]
  rw [integral_const_mul,unit k (Clock.pos d r),Complex.ofReal_mul]
  ring

end Scalar
end UV.LocalNormal
