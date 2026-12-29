import UV.PauliFierzHeat
import UV.OpticalEndpointFormLowest

/-! The ground-relative spectral measure applies to any endpoint vector. Its mass includes the exact equal-time value. No inverse-energy moment of that vector is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ} {μ:ℝ}
variable [CompleteSpace X] (c:Closed ι q) (a:Trial ι q) (f:Bottom ι q μ)

open UV.PauliFierz.Spectral

def push (c:Closed ι q) (μ:ℝ) (t:↥(spectrum ℝ c.R)):=t.val⁻¹-μ
theorem push_m (μ:ℝ):Measurable (push c μ):=measurable_subtype_coe.inv.sub_const _
def spectral (c:Closed ι q) (μ:ℝ) (u:X):Measure ℝ:=(law c.symmetric u).map (push c μ)

variable (u:X)
instance finite (μ:ℝ): IsFiniteMeasure (spectral c μ u):=by unfold spectral;infer_instance

include a f in
theorem spectral_nn [Nontrivial X]:∀ᵐ E ∂spectral c μ u,0≤E:=by
  rw [spectral,ae_map_iff (push_m c μ).aemeasurable measurableSet_Ici]
  filter_upwards [law_away c.symmetric u (c.dense_R a)] with t z
  have r:0<t.val:=(sp_nn c.positive t.property).lt_of_ne z.symm
  exact sub_nonneg.mpr ((le_inv_comm₀ (zero_lt_one.trans_le (pos a f)) r).mpr
    ((le_abs_self t.val).trans ((spectrum.norm_le_norm_of_mem t.property).trans (resolvent c a f))))

include a in
theorem spectral_heat (μ:ℝ) {t:ℝ} (b:0≤t):
    Integrable (fun E=>exp (-t*E)) (spectral c μ u) ∧
    (∫ E, exp (-t*E) ∂spectral c μ u)=exp (t*μ)*⟪u,heat c.R t u⟫.re:=by
  have k:Integrable (fun z=>ht t z.val) (law c.symmetric u):=
    ((ht_cont t).comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq:(fun z=>exp (-t*push c μ z))=ᵐ[law c.symmetric u]
      fun z=>exp (t*μ)*ht t z.val:=by
    filter_upwards [law_away c.symmetric u (c.dense_R a)] with z n
    rw [ht_pos b ((sp_nn c.positive z.property).lt_of_ne n.symm),←exp_add,push];ring_nf
  have m:Measurable (fun E:ℝ=>exp (-t*E)):=by fun_prop
  rw [spectral,integral_map (push_m c μ).aemeasurable m.aestronglyMeasurable,
    integrable_map_measure m.aestronglyMeasurable (push_m c μ).aemeasurable,integral_congr_ae eq,
    integral_const_mul,int_law c.symmetric u (ht_cont t).continuousOn]
  exact ⟨(k.const_mul _).congr eq.symm,rfl⟩

include a in
theorem spectral_mass (μ:ℝ):(spectral c μ u).real univ=‖u‖^2:=by
  have h:=(spectral_heat c a u μ (le_refl 0)).2
  simpa [heat_zero c.symmetric,norm_sq_eq_re_inner (𝕜:=ℂ)] using h

end Lowest

end UV.WilsonForm
