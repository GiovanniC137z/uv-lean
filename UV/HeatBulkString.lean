import UV.HeatBulkSeries
import UV.ZeroKuboPhaseSum

/-! One first-order cost suffices for both signs. Cauchy–Schwarz is applied to the complete winding sum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}


structure Charged (μ:Measure Ω) (c p q:ℝ) (f g h:Path Ω):Prop where
  base:Pulse μ c p f
  plus:Pulse μ c p g
  minus:Pulse μ c p h
  contact:Pulse μ c q ((g-f)+(h-f))
  pair:∃ l:ℝ,Pulse μ c l (g-f) ∧ Pulse μ c l (h-f) ∧ l^2≤p*q

theorem Charged.scale {f g h:Path Ω} (m:Charged μ c p q f g h)
    {u v:ℝ} (hu:0≤u) (t:u*p≤v):
    Charged μ c v (u*q) (fun x r s=>(u:ℂ)*f x r s)
      (fun x r s=>(u:ℂ)*g x r s) (fun x r s=>(u:ℂ)*h x r s):=by
  have n (a:Radius):‖(u:ℂ)‖≤u:=by rw [Complex.norm_real,Real.norm_of_nonneg hu]
  obtain ⟨l,m₁,m₂,d⟩:=m.pair
  refine ⟨(m.base.scale n).grow t,(m.plus.scale n).grow t,(m.minus.scale n).grow t,?_,
    u*l,?_,?_,?_⟩
  · simpa only [Pi.add_def,Pi.sub_def,mul_sub,mul_add] using m.contact.scale n
  · simpa only [Pi.sub_def,mul_sub] using m₁.scale n
  · simpa only [Pi.sub_def,mul_sub] using m₂.scale n
  rw [mul_pow]
  exact ((mul_le_mul_of_nonneg_left d (sq_nonneg _)).trans_eq
    (show u^2*(p*q)=(u*p)*(u*q) by ring)).trans
      (mul_le_mul_of_nonneg_right t (mul_nonneg hu m.contact.1))

variable {W:Type} {k J:W→ℝ}

theorem first (hn:∀ w,0≤k w) (hk:HasSum k p) (hj:HasSum (fun w=>k w*J w^2) q):
    ∃ l:ℝ,HasSum (fun w=>|J w| *k w) l ∧ l^2≤p*q:=by
  have s:Summable (fun w=>|J w| *k w):=by
    apply (hk.summable.add hj.summable).of_nonneg_of_le fun w=>mul_nonneg (abs_nonneg _) (hn w)
    intro w
    have a:|J w|≤1+J w^2:=by nlinarith [sq_abs (J w),sq_nonneg (|J w|-1)]
    exact (mul_le_mul_of_nonneg_right a (hn w)).trans_eq (by ring)
  refine ⟨_,s.hasSum,le_of_tendsto_of_tendsto' (Tendsto.pow s.hasSum 2) (Tendsto.mul hk hj) ?_⟩
  exact fun t=>Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul t (fun w _=>hn w)
    (fun w _=>mul_nonneg (hn w) (sq_nonneg _))
    (fun w _=>by rw [mul_pow,sq_abs];ring)

end Fluctuation
end UV.HeatBulk
