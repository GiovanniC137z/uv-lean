import UV.LocalNormalClock

/-! Positive heat representation of both free time orderings and the massive scalar contraction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Clock
variable (c:Clock)
local notation "R" => (ℝ × ℝ)

def rate (m d:ℝ) (r:R):ℝ:=exp (-(m^2)*shift d r)

theorem inner {m:ℝ} (p:0<m) (d x:ℝ):
    (∫ s,rate m d (x,s) ∂oqedMeasure 0)=exp (-m*|d|)*exp (-m*|x|):=by
  rw [←exp_add,←mul_add]
  simp only [rate,shift]
  exact stable (|d|+|x|) p (by positivity)

theorem lap {m:ℝ} (p:0<m) (d:ℝ):
    Integrable (rate m d) c.measure ∧
    (∫ r,rate m d r ∂c.measure)=exp (-m*|d|)*c.coeff m:=by
  have g:Integrable (rate m d) c.measure:=by
    unfold measure
    refine (integrable_prod_iff (by unfold rate shift;fun_prop)).mpr ⟨?_,?_⟩
    · filter_upwards with x
      refine (integrable_const (μ:=oqedMeasure 0) (1:ℝ)).mono'
        (by unfold rate shift;fun_prop) ?_
      filter_upwards with s
      rw [Real.norm_of_nonneg (show 0≤rate m d (x,s) from (exp_pos _).le)]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg m)) (pos ..))
    have e (r:R):‖rate m d r‖=rate m d r:=Real.norm_of_nonneg (exp_pos _).le
    simp_rw [e,inner p]
    exact (c.line p).1.const_mul _
  refine ⟨g,?_⟩
  unfold measure
  rw [integral_prod (rate m d) (show Integrable (rate m d) (c.extra.prod (oqedMeasure 0)) from g)]
  simp_rw [inner p,integral_const_mul,(c.line p).2]

theorem multiplier {m:ℝ} (p:0<m) (d:ℝ) (k:S):
    (∫ r,rate m d r*exp (-(‖k‖^2)*shift d r) ∂c.measure)=
    exp (-√(m^2+‖k‖^2)*|d|)*c.coeff (√(m^2+‖k‖^2)):=by
  refine Eq.trans ?_ (c.lap (by positivity:0<√(m^2+‖k‖^2)) d).2
  apply integral_congr_ae
  filter_upwards with r
  rw [rate,rate,←exp_add,sq_sqrt (by positivity)]
  congr 1;ring

end Clock
end UV.LocalNormal
