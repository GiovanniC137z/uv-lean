import UV.LocalNormalScalarCost

/-! Massive scalar line with both Poisson endpoints. The factor 1/2 is inserted in the Wick rule. No decay estimate on an unsmeared position-space distribution is assumed. -/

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

def law:Measure Ω:=Clock.green.measure.prod volume

instance sfinite:SigmaFinite law:=by unfold law;infer_instance

def line (m d:ℝ) (z:S) (a:ℝ):ℂ:=
  ∫ p:Ω,((rate m d p.1*mass p.2*poissonDensity a (loc d z p):ℝ):ℂ) ∂law

theorem line_m {α:Type} [MeasurableSpace α] (m:ℝ) {d t:α→ℝ} {z:α→S}
    (a:Measurable d) (b:Measurable z) (u:Measurable t):
    Measurable (fun x=>line m (d x) (z x) (t x)):=by
  have h:Measurable (fun y:α × Ω=>
    ((rate m (d y.1) y.2.1*mass y.2.2*poissonDensity (t y.1) (loc (d y.1) (z y.1) y.2):ℝ):ℂ)):=by
    unfold rate loc Clock.shift mass twoBandDisplacementDensity poissonDensity;fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

def tax (m d:ℝ) (z:S) (p:Ω):ℂ:=
  ((rate m d p.1*mass p.2*((1+‖z‖)^4/(1+‖loc d z p‖)^4):ℝ):ℂ)

theorem tax_bound {m:ℝ} (p:0<m):∃ W:Ω→ℝ,(∀ r,0≤W r) ∧ Integrable W law ∧
    ∀ d z r,‖tax m d z r‖≤W r:=by
  obtain ⟨w,n,b,e⟩:=Clock.green.major p 4
  refine ⟨_,fun r=>mul_nonneg (n r.1) (budget_pos r.2),b.mul_prod budget_i,fun d z r=>?_⟩
  have q:=mass_nn r.2
  have t:0≤rate m d r.1:=(exp_pos _).le
  rw [tax,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (ratio d z r) (mul_nonneg t q)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (e d r.1) (budget_pos r.2))
  unfold budget;ring

end Scalar
end UV.LocalNormal
