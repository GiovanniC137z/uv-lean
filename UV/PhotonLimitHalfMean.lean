import UV.PhotonLimitPositiveMean
import UV.PhotonLimitAbel

/-! The diagonal of two independent exponential times is null. Folding the two orders reduces a positive double average to the positive half. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


variable {a:ℝ} (p:0<a) {F:ℝ→ℝ} (h:Station F)
def half (F:ℝ→ℝ) (x:ℝ×ℝ):=(Ioi x.1).indicator (fun t=>F (t-x.1)) x.2

include p
theorem off:∀ᵐ x ∂(law a).prod (law a),x.1≠x.2:=by
  haveI:=prob p
  have u (x:ℝ):law a {x}=0:=(withDensity_absolutelyContinuous _ _) (measure_singleton _)
  rw [ae_iff]
  change (law a).prod (law a) {x|¬x.1≠x.2}=0
  simp only [not_not]
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have v (x:ℝ):Prod.mk x ⁻¹' {y:ℝ×ℝ|y.1=y.2}={x}:=by ext; simp [eq_comm]
  simp only [v,u,lintegral_zero]

include h
theorem half_int:Integrable (half F) ((law a).prod (law a)):=by
  haveI:=prob p
  obtain ⟨M,b⟩:=h.bounded
  have c:Continuous (fun x:ℝ×ℝ=>F (x.2-x.1)):=h.con.comp (continuous_snd.sub continuous_fst)
  have i:Integrable (fun x:ℝ×ℝ=>F (x.2-x.1)) ((law a).prod (law a)):=
    (integrable_const M).mono' c.aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact b _)
  exact i.indicator (measurableSet_lt measurable_fst measurable_snd)

theorem half_nn:0≤∫ x,half F x ∂(law a).prod (law a):=by
  haveI:=prob p
  have h₁:=half_int p h
  have t:=h.mean (law a)
  have v:(fun x:ℝ×ℝ=>F (x.2-x.1))=ᵐ[(law a).prod (law a)]
      (fun x=>half F x+half F x.swap):=by
    filter_upwards [off p] with x b
    rcases b.lt_or_gt with u|u
    · simp [half,u,not_lt_of_ge u.le]
    simpa [half,u,not_lt_of_ge u.le,neg_sub] using (h.even (x.1-x.2))
  rw [integral_congr_ae v,integral_add (g:=fun x:ℝ×ℝ=>half F x.swap) h₁ h₁.swap,integral_prod_swap] at t
  linarith

end Spectral
end UV.PhotonLimit
