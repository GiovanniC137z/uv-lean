import UV.ParityAnalyticRescale

/-! The same covariance supplies the heat weight. For strictly
positive eigenvalues the anchored heat representation is absolutely
convergent. No claim about the unanchored trace follows from it. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {x a : ℝ} {b : ℝ → ℝ} {M : ℝ} (hb : Measurable b) (hm : ∀ v,|b v|≤M)
  (hx : 0<x) (ha : 0<a)

include hb hm hx ha

theorem melted_int :
    Integrable (melted b x a) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have h : Measurable (melted b x a) := by unfold melted ray; fun_prop
  rw [integrable_prod_iff' h.aestronglyMeasurable]
  obtain ⟨_,hc⟩ := guard_real hx
  obtain ⟨_,hd⟩ := guard_real ha
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact ((ray_int hx hv).sub (ray_int ha hv)).const_mul (b v)
  exact (resolvent_int hb hm hc hd).norm.congr ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ hv => (melted_norm hx ha hv b).symm)

def heatPair (b : ℝ → ℝ) (x a t : ℝ) :=
  (Real.exp (-t*x)-Real.exp (-t*a))*parityHeatPhase b t

omit hb hm hx ha in
theorem melted_time (b : ℝ → ℝ) (x a t : ℝ) :
    (∫ v in Ioi 0,melted b x a (t,v))=heatPair b x a t := by
  rw [heatPair,parityHeatPhase,←integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only [melted,ray]
  rw [show -(v+x)*t= -t*x+ -t*v by ring,show -(v+a)*t= -t*a+ -t*v by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem heat_pair :
    IntegrableOn (heatPair b x a) (Ioi 0) ∧
    ((∫ t in Ioi 0,heatPair b x a t : ℝ):ℂ)=transform b a x := by
  have hi := melted_int hb hm hx ha
  have he : heatPair b x a=fun t => ∫ v in Ioi 0,melted b x a (t,v) :=
    (funext fun t => melted_time b x a t).symm
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap (f:=fun t v => melted b x a (t,v)) hi,←integral_complex_ofReal,transform]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv =>
    melted_fibre hx ha hv b)

omit hb hm in
theorem heat_symbol {n : ℕ} (G : Covariance n) (hg : Holomorphic G) :
    paritySymbol G x-paritySymbol G a=((∫ t in Ioi 0,heatPair G.phase x a t : ℝ):ℂ)/2 := by
  rw [dispersion_axis G ha hg hx,(heat_pair G.measurable G.bound hx ha).2]

end UV.ParityFinish
