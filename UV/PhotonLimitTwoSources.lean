import UV.PhotonLimitSlab

/-! Symmetric source product estimate for the real, unexpanded density. The projected log need not be even. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}

def turnOn (w y:Ω→ℝ) (t:ℝ):Ω→ℝ:=fun a=>exp (t*y a)*w a
def priceTilt (t δ v:ℝ):=exp (t^2*v/(1-δ)/2)
def TwoSources (μ:Measure Ω) (w y:Ω→ℝ) (δ v:ℝ):Prop:=∀ t:ℝ,
  Integrable (turnOn w y t) μ ∧
  (∫ a,turnOn w y t a ∂μ)*(∫ a,turnOn w y (-t) a ∂μ)≤(priceTilt t δ v*(∫ a,w a ∂μ))^2

theorem sources {n:ℕ} {X:Ω→Cube n} (m:MeasurePreserving X μ (normal n))
    {V:Cube n→ℝ} (h:BoundedLog V) {δ:ℝ} (d:Curvature V δ)
    (e:δ<1) (u:Cube n):
    TwoSources μ (fun w=>exp (V (X w))) (fun w=>probe u (X w)) δ (quad u):=by
  have a: (∫ w,exp (V (X w)) ∂μ)=amplitude n*Z V u 0:=by
    simpa [testMoment,SlabPhoton.moment,inserted,Z] using projected_moment m h u 0
  have r (s:ℝ):(∫ w,turnOn (fun w=>exp (V (X w))) (fun w=>probe u (X w)) s w ∂μ)=
      amplitude n*Z V u s:=by
    let F:=fun x=>exp (s*probe u x)*exp (V x)
    have g:Continuous F:=(continuous_const.mul (probe_cont u)).rexp.mul h.cont.rexp
    have z (x:Cube n):F x*exp (-quad x/2)=tilt V u s x:=by
      unfold F tilt exponent
      rw [←Real.exp_add,←Real.exp_add];congr 1;ring
    change (∫ w,F (X w) ∂μ)=_
    rw [←integral_map m.measurable.aemeasurable (g.aestronglyMeasurable (μ:=μ.map X)),
      m.map_eq,normal_integral,Z]
    simp_rw [z]
  intro t
  constructor
  · by_contra b
    have f:=r t
    rw [integral_undef b] at f
    exact (mul_pos (amplitude_pos n) (Z_pos h u t)).ne f
  rw [a,r,r,mul_mul_mul_comm,mul_pow,mul_pow,←sq]
  rw [priceTilt,←Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ)*(t^2*quad u/(1-δ)/2)=t^2*quad u/(1-δ) by ring,mul_left_comm _ (amplitude n^2)]
  exact mul_le_mul_of_nonneg_left (tilt_upper h d u t e) (sq_nonneg _)

theorem finite_sources {I:Type} [Fintype I] {X:Ω→I→ℝ} (hx:MeasurePreserving X μ (iid I))
    {V:(I→ℝ)→ℝ} (hc:Continuous V) (hb:∃ C:ℝ,∀ x,V x≤C)
    {δ:ℝ} (e:δ<1)
    (hv:∀ x h,|V (x+h)+V (x-h)-2*V x|≤δ*power h) (u:I→ℝ):
    TwoSources μ (fun z=>exp (V (X z))) (fun z=>pairing u (X z)) δ (power u):=by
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
    sources ((relabel_preserving j).comp hx) h hq e (relabel j u)


end UV.PhotonLimit
