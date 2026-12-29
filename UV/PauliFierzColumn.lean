import UV.PauliFierzSlope
import UV.PauliFierzLimits

/-! Differentiation of the exact heat column on the domain of the generator, with the spectral edge handled by dominated convergence. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
open UV.SeamResummed
variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)
variable (p:A.IsPositive)

def diff (t s q:ℝ):=(s-t)⁻¹*(col s q-col t q)+ht t q

theorem col_cont (t:ℝ):Continuous (col t):=(ht_cont t).mul continuous_id
theorem diff_cont (t s:ℝ):Continuous (diff t s):=
  (continuous_const.mul ((col_cont s).sub (col_cont t))).add (ht_cont t)

theorem diff_le {s t q:ℝ} (k:0≤s) (h:0≤t) (r:0<q):‖diff t s q‖≤2:=by
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_inv]
  have a:=col_diff k h r
  have b:‖s-t‖⁻¹ * ‖col s q-col t q‖ ≤1:=
    (mul_le_mul_of_nonneg_left a (by positivity)).trans inv_mul_le_one
  linarith [ht_one t r.le]

theorem diff_limit {t q:ℝ} (h:0<t) (r:0<q):
    Tendsto (fun s=>diff t s q) (𝓝[≠] t) (𝓝 0):=by
  have m:=(hasDerivAt_iff_tendsto_slope.mp (col_deriv r h)).add_const (ht t q)
  simpa only [slope_def_module,smul_eq_mul,neg_add_cancel,diff] using m

include a
theorem col_apply (s:ℝ):cfc (col s) A u=heat A s (A u):=by
  rw [show col s=(fun q=>ht s q * id q) from rfl,
    cfc_mul _ _ _ (ht_cont s).continuousOn continuous_id.continuousOn,
    cfc_id ℝ _ a,mul_apply]
  rfl

theorem diff_apply (t s:ℝ):
    cfc (diff t s) A u=slope (fun r=>heat A r (A u)) t s - -heat A t u:=by
  rw [show diff t s=(fun q=>(s-t)⁻¹*(col s q-col t q)+ht t q) from rfl,
    cfc_add _ _ _ (continuous_const.mul ((col_cont s).sub (col_cont t))).continuousOn
      (ht_cont t).continuousOn,
    cfc_const_mul _ _ _ ((col_cont s).sub (col_cont t)).continuousOn,
    cfc_sub _ _ _ (col_cont s).continuousOn (col_cont t).continuousOn,add_apply,smul_apply,
    sub_apply,col_apply a,col_apply a,slope_def_module,sub_neg_eq_add]
  rfl

include p
theorem heat_derivative (hd:DenseRange A) {t:ℝ} (h:0<t):
    HasDerivAt (fun r=>heat A r (A u)) (-heat A t u) t:=by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [←diff_apply a]
  exact multiplier_lim a u (diff_cont t) hd (C:=2)
    (eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds h).mono fun _ k _ q n=>
      diff_le k.le h.le ((sp_nn p q).lt_of_ne n.symm)))
    (fun _ q n=>diff_limit h ((sp_nn p q).lt_of_ne n.symm))

end UV.PauliFierz.Spectral
