import UV.PhotonLimitVersion
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Commutation between L² integration and the sample integral is proved by testing against indicators of all measurable events. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Law
variable (D:Law)
namespace Version
variable {D} {E:Type} [MeasurableSpace E] {μ:Measure E} [SFinite μ]
    {X:E→D.H} (r:D.Version X) {f:E→ℝ}


def series (f:E→ℝ) (z:E×D.Ω):=f z.1*r.value z.1 z.2
theorem series_m (a:Measurable f):Measurable (r.series f):=
  (a.comp measurable_fst).mul r.joint

omit [SFinite μ] in
theorem integrable (a:Measurable f) (i:Integrable (fun x=>f x • X x) μ):
    Integrable (r.series f) (μ.prod D.μ):=by
  have m:StronglyMeasurable (r.series f):=(r.series_m a).stronglyMeasurable
  have e (x:E):(fun ω=>r.series f (x,ω))=ᵐ[D.μ] ⇑(f x • X x):=by
    filter_upwards [Lp.coeFn_smul (f x) (X x),r.agrees x] with ω b c
    rw [series,b,c]
    rfl
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun x=>(D.first _).congr (e x).symm),
    i.norm.mono' m.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (D.mean_abs (f x • X x))
  filter_upwards [e x] with ω t
  exact congrArg norm t

theorem commutes (a:Measurable f) (i:Integrable (fun x=>f x • X x) μ):
    (fun ω=>∫ x,f x*r.value x ω ∂μ)=ᵐ[D.μ] ⇑(∫ x,f x • X x ∂μ):=by
  have t:=r.integrable a i
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _=>t.integral_prod_right.integrableOn)
    (fun _ _ _=>(D.first _).integrableOn) ?_
  intro s hs hs'
  have j:Integrable (r.series f) (μ.prod (D.μ.restrict s)):=by
    have h:=t.restrict (s:=univ ×ˢ s)
    rwa [←Measure.prod_restrict,Measure.restrict_univ] at h
  change (∫ y in s, ∫ x,r.series f (x,y) ∂μ ∂D.μ)=_
  rw [←L2.inner_indicatorConstLp_one hs hs'.ne,←integral_inner i,
    ←integral_prod_symm _ j,integral_prod _ j]
  apply integral_congr_ae
  filter_upwards with x
  rw [L2.inner_indicatorConstLp_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (f x) (X x)),ae_restrict_of_ae (r.agrees x)]
    with ω b c
  rw [series,b,c]
  rfl
end Version

end Law
end UV.PhotonLimit
