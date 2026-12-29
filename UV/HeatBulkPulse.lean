import UV.HeatBulkRule

/-! A common integrable majorant, uniform in the radial parameter. Only its expectation enters the deterministic matrix estimates. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}


def Pulse (μ:Measure Ω) (c p:ℝ) (f:Path Ω):Prop:=
  0≤p ∧ ∃ r:Ω→ℝ, (∀ x,0≤r x) ∧ Measurable r ∧ Integrable r μ ∧ (∫ x,r x ∂μ)≤p ∧
    ∀ᵐ x ∂μ,∀ t,Bound p (c*r x) (f x t)

namespace Pulse
variable {f g:Path Ω} (h:Pulse μ c p f) (k:Pulse μ c q g)
include h
theorem grow (l:p≤q):Pulse μ c q f:=by
  obtain ⟨a,r,r₀,m,i,b,e⟩:=h
  exact ⟨a.trans l,r,r₀,m,i,b.trans l,e.mono fun _ t v=>(t v).grow l le_rfl⟩

theorem scale {a:ℝ} {z:Radius→ℂ} (b:∀ t,‖z t‖≤a):
    Pulse μ c (a*p) (fun x t s=>z t*f x t s):=by
  obtain ⟨p₀,r,r₀,m,i,d,e⟩:=h
  have a₀:0≤a:=(norm_nonneg _).trans (b ⟨0,left_mem_Icc.mpr zero_le_one⟩)
  refine ⟨mul_nonneg a₀ p₀,fun x=>a*r x,fun _=>mul_nonneg a₀ (r₀ _),measurable_const.mul m,
    i.const_mul _,?_,?_⟩
  · rw [integral_const_mul];gcongr
  filter_upwards [e] with x l
  intro t
  rw [mul_left_comm c a]
  exact (l t).scale (b t)

include k in
theorem add:Pulse μ c (p+q) (fun x t s=>f x t s+g x t s):=by
  obtain ⟨p₀,r,r₀,m,i,d,e⟩:=h
  obtain ⟨q₀,w,w₀,n,j,a,u⟩:=k
  refine ⟨add_nonneg p₀ q₀,fun x=>r x+w x,fun _=>add_nonneg (r₀ _) (w₀ _),m.add n,i.add j,?_,?_⟩
  · rw [integral_add i j];exact add_le_add d a
  filter_upwards [e,u] with x l v
  intro t
  rw [mul_add]
  exact (l t).add (v t)

include k in
theorem mul:Pulse μ c (4*(p*q)) (fun x t s=>f x t s*g x t s):=by
  obtain ⟨p₀,r,r₀,m,i,d,e⟩:=h
  obtain ⟨q₀,w,w₀,n,j,a,u⟩:=k
  refine ⟨by positivity,fun x=>2*(r x*q+p*w x),fun x=>by have :=r₀ x;have :=w₀ x;positivity,
    measurable_const.mul ((m.mul_const _).add (measurable_const.mul n)),
    ((i.mul_const q).add (j.const_mul p)).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_add (i.mul_const q) (j.const_mul p),integral_const_mul,integral_mul_const]
    linarith only [mul_le_mul_of_nonneg_right d q₀,mul_le_mul_of_nonneg_left a p₀]
  filter_upwards [e,u] with x l v
  intro t
  rw [show c*(2*(r x*q+p*w x))=2*(c*r x*q+p*(c*w x)) by ring]
  exact (l t).mul (v t)
end Pulse

end Fluctuation
end UV.HeatBulk
