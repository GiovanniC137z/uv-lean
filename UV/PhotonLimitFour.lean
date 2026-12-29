import UV.PhotonLimitOpposite

/-! Pull back the fourth moment estimate from a whitened finite marginal. It applies to every continuous readout below the fourth power. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}


def SmallFour (μ:Measure Ω) (W Y:Ω→ℝ) (b:ℝ):Prop:=
  8*|testMoment μ W Y 1|≤(∫ x,W x ∂μ)→∀ f:ℝ→ℝ,Continuous f→(∀ x,‖f x‖≤x^4)→
    (∫ x,f (Y x)*W x ∂μ)≤b*(∫ x,W x ∂μ)

theorem projected {n:ℕ} {X:Ω→Cube n} (m:MeasurePreserving X μ (normal n))
    {V:Cube n→ℝ} (h:BoundedLog V) {δ:ℝ} (d:Curvature V δ)
    (e:δ<1) (u:Cube n):
    SmallFour μ (fun w=>exp (V (X w))) (fun w=>probe u (X w)) (risk δ (quad u)):=by
  have a: (∫ w,exp (V (X w)) ∂μ)=amplitude n*Z V u 0:=by
    simpa [testMoment,SlabPhoton.moment,inserted,Z] using projected_moment m h u 0
  intro p f c b
  rw [projected_moment m h,a,abs_mul,abs_of_pos (amplitude_pos n)] at p
  have l:8*|SlabPhoton.moment V u 1 0|≤Z V u 0:=by
    apply le_of_mul_le_mul_left _ (amplitude_pos n)
    linarith
  let F:=fun x=>f (probe u x)*exp (V x)
  have g:Continuous F:=(c.comp (probe_cont u)).mul h.cont.rexp
  have z (x:Cube n):F x*exp (-quad x/2)=f (probe u x)*tilt V u 0 x:=by
    unfold F tilt exponent
    rw [mul_assoc,←Real.exp_add,zero_mul,add_zero,sub_eq_add_neg,neg_div]
  change (∫ w,F (X w) ∂μ)≤_
  rw [←integral_map m.measurable.aemeasurable (g.aestronglyMeasurable (μ:=μ.map X)),
    m.map_eq,normal_integral,a,mul_left_comm (risk ..)]
  simp_rw [z]
  exact mul_le_mul_of_nonneg_left (clip_four h d u e l b) (amplitude_pos n).le

theorem finite_four {I:Type} [Fintype I] {X:Ω→I→ℝ} (hx:MeasurePreserving X μ (iid I))
    {V:(I→ℝ)→ℝ} (hc:Continuous V) (hb:∃ C:ℝ,∀ x,V x≤C)
    {δ:ℝ} (e:δ<1)
    (hv:∀ x h,|V (x+h)+V (x-h)-2*V x|≤δ*power h) (u:I→ℝ):
    SmallFour μ (fun z=>exp (V (X z))) (fun z=>pairing u (X z)) (risk δ (power u)):=by
  let j:=Fintype.equivFin I
  let T:=relabel j.symm
  have ht:Continuous T:=continuous_pi fun i=>continuous_apply _
  have he (x:I→ℝ):T (relabel j x)=x:=by ext i;simp [T,relabel]
  have hr (x:Cube (Fintype.card I)):power (T x)=quad x:=j.sum_comp (fun i=>x i^2)
  have h:BoundedLog (V ∘ T):=⟨hc.comp ht,hb.imp fun _ h x=>h (T x)⟩
  have hq:Curvature (V ∘ T) δ:=fun x y=>by rw [←hr];exact hv (T x) (T y)
  have hu:quad (relabel j u)=power u:=by rw [←hr,he]
  have hp (x:I→ℝ):probe (relabel j u) (relabel j x)=pairing u x:=
    j.symm.sum_comp (fun i=>u i*x i)
  simpa only [Function.comp_apply,he,hu,hp] using
    projected ((relabel_preserving j).comp hx) h hq e (relabel j u)


end UV.PhotonLimit
