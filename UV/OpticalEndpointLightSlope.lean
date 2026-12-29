import UV.OpticalEndpointLightPrice

/-! The scalar right derivative, and the exact positive heat deficit. No differentiation of an infinite series is required. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution.Frame
open Transfer
variable {V Z:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable {J:V→L[ℂ]Z} (F:Frame J)


def ratio (t:ℝ) (i:F.I):ℝ:=(1-damping t (F.E i))/t
theorem ratio_limit (i:F.I):
    Tendsto (fun t=>F.ratio t i) (𝓝[>] 0) (𝓝 (F.E i)):=by
  have d:HasDerivAt (fun t:ℝ=>1-exp (-t*F.E i)) (F.E i) 0:=by
    convert (((hasDerivAt_id' (0:ℝ)).neg.mul_const (F.E i)).exp.const_sub 1) using 1
    simp
  apply d.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with t (h:0<t)
  rw [ratio,damping,abs_of_pos h,max_eq_right (F.strict i).le]
  simp [div_eq_mul_inv,mul_comm]

theorem ratio_bounds {t:ℝ} (p:0<t) (i:F.I):F.ratio t i∈Icc 0 (F.E i):=by
  refine ⟨div_nonneg (sub_nonneg.mpr (cost ..).2) p.le,?_⟩
  rw [ratio,damping,abs_of_pos p,max_eq_right (F.strict i).le,div_le_iff₀ p]
  linarith only [add_one_le_exp (-t*F.E i)]

def deficit (z:Z) (t:ℝ):ℝ:=(‖z‖^2-⟪z,flow F.b z F.E t⟫.re)/t
theorem deficit_sum (z:Z) (t:ℝ):
    HasSum (fun i=>F.ratio t i*coeff F.b z i) (F.deficit z t):=by
  have s:Summable fun i=>coeff F.b z i*damping t (F.E i):=by
    refine (parseval F.b z).summable.of_nonneg_of_le (fun i=>mul_nonneg (sq_nonneg _) (cost ..).1)
      (fun i=>mul_le_of_le_one_right (sq_nonneg _) (cost ..).2)
  rw [deficit,Transfer.matrix]
  exact (((parseval F.b z).sub s.hasSum).div_const t).congr_fun fun i=>by unfold ratio;ring

theorem deficit_le (x:V) {t:ℝ} (p:0<t):F.deficit (J x) t≤‖x‖^2:=by
  apply le_trans _ (F.finite_charge x).2
  exact hasSum_le (fun i=>mul_le_mul_of_nonneg_right (F.ratio_bounds p i).2 (sq_nonneg _))
    (F.deficit_sum _ _) (F.finite_charge x).1.hasSum

end Resolution.Frame

end UV.RadialLight
