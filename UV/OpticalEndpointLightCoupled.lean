import UV.OpticalEndpointLightProbe
import UV.OpticalEndpointLightTotal
import UV.OpticalEndpointLightAbsolute
import UV.OpticalEndpointLightCovariance

/-! The coupled oscillator and its free product initial state on the full graph. The probe coefficient varies on the same radial probability space as the rest of the magnetic form. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Free
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable [IsProbabilityMeasure P] (F:Free V P) (D:Other P)
open UV.RadialPhoton
variable (R:Depth P) (e k:ℝ) (p:0<k)

def coupled:Mode (F.graph D) (State P):=
  ⟨k,p,F.physical D,F.physical_bound D,F.physical_inj D,F.physical_total D,F.physical_comp D,
    (R.probe e k p).op⟩

def cone:(F.coupled D R e k p).Cone (vacuum P) where
  A:=F.mag D
  radial:=F.mag_cost D
  physical:=by
    intro v
    change ‖F.physical D (F.mag D v)‖=_
    rw [F.mag_at,positive_norm]
    rfl
  same:=by
    intro v
    change ‖(R.probe e k p).op (F.physical D (F.mag D v))‖=_
    rw [F.mag_at,Factor.preserve]
    rfl
  better:=by
    intro v w
    simp only [coupled,F.mag_at]
    exact Factor.better ..
  visible:=by
    intro v h
    change ⟪F.physical D (F.mag D v),_⟫≠0
    rw [F.mag_at]
    exact overlap (fun a=>h (F.physical_inj D (a.trans (map_zero _).symm)))

theorem unit_bound {x:(F.coupled D R e k p).D} (a:‖(F.coupled D R e k p).base x‖=1):
    4*‖(F.coupled D R e k p).read x‖^2≤e^2*k*depthDelta R.R k:=by
  let M:=F.coupled D R e k p
  have b:‖M.read x‖^2≤R.ceiling e k^2*‖M.base x‖^2:=by
    refine hasSum_le ?_ (squares _) ((squares _).mul_left _)
    intro n
    rw [Mode.read,image_at,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((R.probe e k p).estimate (M.base x n)) _
  change ‖M.base x‖=1 at a
  rw [a,one_pow,mul_one,R.ceiling_sq e p] at b
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

end Free

end UV.RadialLight
