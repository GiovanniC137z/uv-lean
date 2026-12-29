import UV.LocalNormalVariance

/-! Derivation of the inverse-width bound and integrability of the raw variance integral at every positive local depth. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace EqualTime
variable {m a:ℝ}

theorem maj_nn (p:0<m):0≤maj m:=by
  unfold maj
  exact mul_nonneg (by positivity) (integral_nonneg fun _=>by positivity)

theorem bound (h:0<m) (p:0<a):
    Integrable (density m a) ∧ var m a≤maj m*a⁻¹^3:=by
  have i:Integrable (fun k=>density m a (a⁻¹ • k)):=by
    refine (maj_i m).mono' (show Measurable (fun k=>density m a (a⁻¹ • k)) by unfold density;fun_prop).aestronglyMeasurable ?_
    filter_upwards with k
    rw [Real.norm_of_nonneg (by unfold density;positivity)]
    exact point h p k
  refine ⟨(integrable_comp_smul_iff volume _ (inv_ne_zero p.ne')).mp i,?_⟩
  have t:=integral_mono i (maj_i m) (point h p)
  rw [Measure.integral_comp_inv_smul_of_nonneg _ _ p.le,smul_eq_mul] at t
  rw [var,maj,inv_pow a,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,mul_comm
    (∫ k,density m a k)]
  simp only [Spatial,finrank_euclideanSpace_fin] at t
  exact mul_le_mul_of_nonneg_left t (by positivity)

end EqualTime
end UV.LocalNormal
