import UV.HeatBulkAverage

/-! Reduction from a general finite Gaussian projection to the mean second-difference estimate. The subtracted deterministic term can be any function with a quadratic limit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}
variable {I Ω:Type} [Fintype I] [MeasurableSpace Ω] {μ:Measure Ω} {X:Ω→I→ℝ}
  {F:(I→ℝ)→ℝ} (m:MeasurePreserving X μ (iid I)) (c:Continuous F)
  (b:∃ C:ℝ,∀ x,F x≤C) (u:I→ℝ)

open PhotonLimit
def delta (F:(I→ℝ)→ℝ) (x u:I→ℝ) (t:ℝ):=F (x+t • u)+F (x-t • u)-2*F x

include m c b
theorem finite (W:Weight μ) (w:∀ x,W.f x=exp (F (X x))) (d:0≤δ) (e:δ≤1/8)
    (h:∀ x y,|F (x+y)+F (x-y)-2*F x|≤δ*power y) {g:ℝ→ℝ} {B r:ℝ}
    (y:∀ t,|(∫ x,delta F (X x) u t ∂W.lawMeasure)-g t|≤r*t^2)
    (v:Tendsto (fun t=>g t/t^2) (𝓝[≠] 0) (𝓝 B)):
    |variance μ W.f (fun z=>pairing u (X z))-power u-B|≤r+24*δ^2*power u:=by
  let j:=Fintype.equivFin I
  let T:=relabel j.symm
  have ht:Continuous T:=continuous_pi fun _=>continuous_apply _
  have he (x:I→ℝ):T (relabel j x)=x:=by ext;simp [T,relabel]
  have hv:BoundedLog (F ∘ T):=⟨c.comp ht,b.imp fun _ h x=>h (T x)⟩
  have hr (x:Cube (Fintype.card I)):power (T x)=quad x:=j.sum_comp (fun i=>x i^2)
  have hh:Curvature (F ∘ T) δ:=fun x z=>by rw [←hr];exact h _ _
  have hu:quad (relabel j u)=power u:=by rw [←hr,he]
  have hp (x:I→ℝ):probe (relabel j u) (relabel j x)=pairing u x:=
    j.symm.sum_comp (fun i=>u i*x i)
  have rj:=(relabel_preserving j).comp m
  have wr (x:Ω):W.f x=exp ((F ∘ T) ((relabel j ∘ X) x)):=by simp only [Function.comp_apply,he,w]
  have a (x:Ω) (t:ℝ):
      diff (F ∘ T) ((relabel j ∘ X) x) (t • relabel j u)=delta F (X x) u t:=by
    change F (T (relabel j (X x+t • u)))+F (T (relabel j (X x-t • u)))-2*F (T (relabel j (X x)))=_
    rw [he,he,he];rfl
  have l:=correction hv (relabel j u) d e hh
    (replace_estimate rj hv _ W wr (g:=g) (r:=r) (fun t=>by simp_rw [a];exact y t)) v
  rw [←projected_variance rj hv] at l
  simp only [hp,hu,Function.comp_apply,he] at l
  rw [funext w];exact l

end Source
end UV.HeatBulk
