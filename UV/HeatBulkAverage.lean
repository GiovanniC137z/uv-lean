import UV.HeatBulkCorrection
import UV.HeatBulkMarginal
import UV.PhotonLimitReweight

/-! The averaged mark uses the original source probability, with exactly one vacuum normalization. Pulling the finite marginal back does not change the central difference. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

open PhotonLimit
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} {X:Ω→Cube n}
  (m:MeasurePreserving X μ (normal n)) (hv:BoundedLog V) (u:Cube n)
  (W:Weight μ) (w:∀ x,W.f x=exp (V (X x)))

include m hv w
theorem mass_eq:
    W.mass=amplitude n*Z V u 0:=by
  rw [Weight.mass,funext w]
  simpa only [testMoment,pow_zero,one_mul,moment,inserted,Z] using projected_moment m hv u 0

theorem mean_mark (t:ℝ):
    (∫ x,diff V (X x) (t • u) ∂W.lawMeasure)=bill V u t/Z V u 0:=by
  let F:=fun y=>diff V y (t • u)*exp (V y)
  have c:Continuous F:=by unfold F diff;have :=hv.cont;fun_prop
  rw [W.integral,mass_eq m hv u W w,funext w]
  change (∫ x,F (X x) ∂μ)/(amplitude n*Z V u 0)=_
  rw [←integral_map m.measurable.aemeasurable (c.aestronglyMeasurable (μ:=μ.map X)),m.map_eq,
    normal_integral,mul_div_mul_left _ _ (amplitude_pos n).ne',bill]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [F,tilt,exponent,zero_mul,add_zero,mul_assoc,←exp_add,sub_eq_add_neg,neg_div]

theorem replace_estimate {g:ℝ→ℝ} {r:ℝ}
    (y:∀ t,|(∫ x,diff V (X x) (t • u) ∂W.lawMeasure)-g t|≤r*t^2):
    Replaces V u g r:=by
  intro t
  have q:=y t
  rw [mean_mark m hv u W w,div_sub' (Z_pos hv u 0).ne',mul_comm (Z V u 0) (g t),abs_div,abs_of_pos (Z_pos hv u 0),
    div_le_iff₀ (Z_pos hv u 0)] at q
  exact q

end Source
end UV.HeatBulk
