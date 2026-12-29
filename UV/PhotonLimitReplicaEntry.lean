import UV.PhotonLimitAverage

/-! Exact expectation of a pair selected from the same finite sample. The diagonal and off-diagonal laws are kept separate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment Magnetic
variable {I:Type} [Fintype I]
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]
namespace Replicas

variable (f:X × X→ℂ)

def main:=∫ p,f p ∂μ.prod μ
def diag:=∫ x,f (x,x) ∂μ
def mean (n:ℕ):=main μ f+(((n:ℝ):ℂ))⁻¹*(diag μ f-main μ f)
def term (n:ℕ) (a b:Fin n):=∫ x,f (x a,x b) ∂law μ n

theorem term_eq (h:Measurable f) (n:ℕ) (a b:Fin n):
    term μ f n a b=main μ f+if a=b then diag μ f-main μ f else 0:=by
  by_cases l:a=b
  · subst b
    rw [if_pos rfl,add_sub_cancel,term,diag]
    have z:=measurePreserving_eval (fun _:Fin n=>μ) a
    exact (integral_map z.measurable.aemeasurable
      (h.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable).symm.trans
        (by rw [z.map_eq];rfl)
  rw [if_neg l,add_zero,term,main]
  have z:=pair μ l
  exact (integral_map z.measurable.aemeasurable h.aestronglyMeasurable).symm.trans
    (by rw [z.map_eq])

theorem grid_eq (h:Measurable f) (n:ℕ) (u:0<n):
    (∑ a,∑ b,term μ f n a b)=(((n:ℝ)^2:ℝ):ℂ)*mean μ f n:=by
  simp only [term_eq μ f h,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mean]
  push_cast
  have c:(n:ℂ)≠0:=by exact_mod_cast u.ne'
  field_simp

omit [IsProbabilityMeasure μ] in
theorem mean_limit:Tendsto (mean μ f) atTop (𝓝 (main μ f)):=by
  have h:Tendsto (fun n:ℕ=>((n:ℝ):ℂ)⁻¹) atTop (𝓝 0):=by
    have b:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp b
  simpa only [zero_mul,add_zero] using
    (h.mul_const (diag μ f-main μ f)).const_add (main μ f)

end Replicas
end UV.PhotonLimit
