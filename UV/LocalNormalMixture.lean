import UV.LocalNormalFourier

/-! Justify spatial Fourier transformation under a heat-mixture integral before projecting onto individual matrix entries. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field


theorem Jet.transform (j:Jet) {t:ℝ} (p:0<t) (k:S):
    fourier k (fun z=>(j.K z t:ℂ))=j.symbol k*exp (-(t*‖k‖^2)):=by
  rw [←sq_sqrt p.le]
  cases j with
  | scalar=>
    simp only [fourier,Jet.physical (sqrt_pos.mpr p),Jet.symbol,one_mul]
    simpa only [Complex.ofReal_one,one_mul,twoBandSpatialHop] using
      twoBand_displacement_fourier 1 (sqrt_pos.mpr p) k
  | partialD i=>exact Jet.phase i (sqrt_pos.mpr p) k

theorem mix {α:Type} [MeasurableSpace α] {μ:Measure α} [SFinite μ]
    {f:α→S→ℂ} (h:Integrable (Function.uncurry f) (μ.prod volume)) (k:S):
    fourier k (fun z=>∫ a,f a z ∂μ)=∫ a,fourier k (f a) ∂μ:=by
  have t:Integrable (Function.uncurry (fun a z=>twoBandDisplacementWave k z*f a z))
      (μ.prod volume):=by
    refine h.norm.mono' ?_ (ae_of_all _ (fun y=>by
      simp only [Function.uncurry,norm_mul,twoBand_displacement_wave_norm,one_mul,le_refl]))
    exact (show Measurable (fun y:α × S=>twoBandDisplacementWave k y.2) by
      unfold twoBandDisplacementWave;fun_prop).aestronglyMeasurable.mul h.1
  unfold fourier
  simp_rw [←integral_const_mul]
  exact (integral_integral_swap t).symm

theorem by_weight {α:Type} [MeasurableSpace α] {μ:Measure α} [SFinite μ]
    {f:α × S→ℂ} (h:Measurable f) {W:α→ℝ} (wi:Integrable W μ)
    (b:∀ a z,(1+‖z‖)^4*‖f (a,z)‖≤W a):
    Integrable f (μ.prod volume):=by
  have w:Integrable (fun z:S=>weight 4 ‖z‖):=
    w_integrable (by norm_num [Spatial,finrank_euclideanSpace])
  refine (wi.mul_prod w).mono' h.aestronglyMeasurable ?_
  filter_upwards with y
  rw [weight,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact b _ _


end UV.LocalNormal
