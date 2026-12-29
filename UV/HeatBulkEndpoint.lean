import UV.HeatBulkGap
import UV.ZeroKuboAnchored

/-! Integrate the mixed radial derivative on a single quadrature, allowing a different gauge at every root. Only the dominating function needs a measurable representative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}
variable [Fintype I] {P K L U:Table I}
variable [DecidableEq I]


abbrev Family (Ω I:Type):=Ω→Sign→Mat I
def keep (A:Family Ω I):ArrayField Ω I:=fun x _=>A x
def mixed (f:Sign→ℝ):ℝ:=(f up-f none)+(f down-f none)
def trial (A B C:Family Ω I) (x:Ω) (s:Sign):=difference (A x s) (B x s) (C x s) 1

theorem radial_control (A B C:Sign→Mat I) (ha:∀ s,Skew (A s))
    (hb:∀ s,Skew (B s)) (hd:∀ s,Skew (C s)) (w:I→ℝ)
    (h:∀ i,∀ t:Radius,let f:=fun s=>gap (A s) (B s) (C s) t.val i i; ‖(f up-f none)+(f down-f none)‖≤w i):
    |mixed (fun s=>difference (A s) (B s) (C s) 1)|≤∑ i,w i:=by
  let g (t:ℝ) (s:Sign):=gap (A s) (B s) (C s) t
  let F (t:ℝ) (s:Sign):=difference (A s) (B s) (C s) t
  let G (t:ℝ):=(g t up-g t none)+(g t down-g t none)
  have d (t:ℝ):HasDerivAt (fun r=>mixed (F r)) (G t).trace.re t:=by
    have j (s:Sign):HasDerivAt (fun r=>F r s) (g t s).trace.re t:=
      diff_deriv (ha s) (hb s) (hd s) t
    simpa only [G,trace_add,trace_sub,Complex.add_re,Complex.sub_re] using
      ((j up).sub (j none)).fun_add ((j down).sub (j none))
  have hh:‖mixed (F 1)-mixed (F 0)‖≤∑ i,w i:=by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f:=fun t=>mixed (F t)) (f':=fun t=>(G t).trace.re)
      (fun t _=>(d t).hasDerivWithinAt)
    intro t ht
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _=>h i ⟨t,Ico_subset_Icc_self ht⟩))
  have z:mixed (F 0)=0:=by simp [mixed,F,difference,radial,compressedPencil]
  rw [z,sub_zero,Real.norm_eq_abs] at hh
  exact hh

theorem mixed_bound {A B C:Family Ω I} (hc:0≤c)
    (ha:∀ x s,Skew (A x s)) (hb:∀ x s,Skew (B x s)) (hd:∀ x s,Skew (C x s))
    {M:I→ℝ} (h:∀ i,Pulse μ c (M i)
      (fun x t s=>gap (A x s) (B x s) (C x s) t.val i i)):
    ∃ w:Ω→ℝ,Integrable w μ ∧ (∫ x,w x ∂μ)≤c*(∑ i,M i) ∧
      ∀ᵐ x ∂μ, |mixed (trial A B C x)|≤w x:=by
  choose w a b d using fun i=>(h i).delta hc
  refine ⟨fun x=>∑ i,w i x,integrable_finset_sum _ (fun i _=>a i),?_,?_⟩
  · rw [integral_finset_sum _ (fun i _=>a i),Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>b i
  filter_upwards [ae_all_iff.mpr d] with x hx
  exact radial_control (A x) (B x) (C x) (ha x) (hb x) (hd x) (fun i=>w i x) hx

end Fluctuation
end UV.HeatBulk
