import UV.OpticalEndpointLightIntersection

/-! Clamp a form vector to its modulus truncated at one. Approximation of an indicator improves under this operation, and the unbounded magnetic square is now integrable. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Free
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable [IsProbabilityMeasure P] (F:Free V P) (D:Other P)


def clamp (v:V):V:=((2:ℂ)⁻¹) • (F.A v+F.unit-F.A (F.A v-F.unit))

theorem clamp_at (v:V):∀ᵐ w ∂P,F.J (F.clamp v) w=(min ‖F.J v w‖ 1:ℝ):=by
  simp only [clamp,map_smul,map_add,map_sub,F.abs,F.ground]
  let f:=positive (F.J v)
  let g:=vacuum P
  let d:=positive (f-g)
  change ∀ᵐ w ∂P,(((2:ℂ)⁻¹) • (f+g-d)) w=_
  filter_upwards [Lp.coeFn_smul (2:ℂ)⁻¹ (f+g-d),Lp.coeFn_sub (f+g) d,Lp.coeFn_add f g,
    positive_at (f-g),Lp.coeFn_sub f g,positive_at (F.J v),vacuum_at] with w a b c e h i j
  change f w=_ at i
  change g w=_ at j
  change d w=_ at e
  rw [a,Pi.smul_apply,b,Pi.sub_apply,c,Pi.add_apply,e,h,Pi.sub_apply,i,j,smul_eq_mul,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total ‖F.J v w‖ 1 with s|s
  · rw [abs_of_nonpos (sub_nonpos.mpr s),min_eq_left s]
    push_cast;ring
  rw [abs_of_nonneg (sub_nonneg.mpr s),min_eq_right s]
  push_cast;ring

theorem clamp_bound (v:V):∀ᵐ w ∂P,‖F.J (F.clamp v) w‖≤1:=by
  filter_upwards [F.clamp_at v] with w a
  rw [a,Complex.norm_real,Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
  exact min_le_right ..

theorem clamp_dist (v:V) {s:Set Ω} (h:MeasurableSet s) (a:P s≠⊤):
    let f:=indicatorConstLp 2 h a (1:ℂ)
    dist f (F.J (F.clamp v))≤dist f (F.J v):=by
  intro f
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub f (F.J (F.clamp v)),Lp.coeFn_sub f (F.J v),
    F.clamp_at v,show ∀ᵐ w ∂P,f w=s.indicator (fun _=>1) w from indicatorConstLp_coeFn]
    with w b c d e
  rw [b,c,Pi.sub_apply,Pi.sub_apply,d,e]
  by_cases t:w∈s
  · rw [indicator_of_mem t]
    by_cases j:‖F.J v w‖≤1
    · rw [min_eq_left j,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        Complex.ofReal_one]
      simpa using abs_norm_sub_norm_le (1:ℂ) (F.J v w)
    rw [min_eq_right (le_of_not_ge j),Complex.ofReal_one,sub_self,norm_zero]
    exact norm_nonneg _
  rw [indicator_of_notMem t,zero_sub,zero_sub,norm_neg,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
  exact min_le_left ..

end Free

end UV.RadialLight
