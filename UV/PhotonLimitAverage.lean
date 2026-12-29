import UV.PhotonLimitCutPositive
import Mathlib.Probability.Independence.Basic

/-! Averaging a reflected matrix in a shared boundary variable preserves positivity. Distinct replicas in the subsequent double average have the product law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment Magnetic
variable {I:Type} [Fintype I]
variable {X:Type} [MeasurableSpace X] (μ:Measure X)

theorem positive_int (g:X→ℂ) (a:Integrable g μ) (h:∀ x,positive (g x)):
    positive (∫ x,g x ∂μ):=by
  have x:(∫ y,(g y).re ∂μ)=(∫ y,g y ∂μ).re:=integral_re a
  have y:(∫ z,(g z).im ∂μ)=(∫ z,g z ∂μ).im:=integral_im a
  rw [positive,←x,←y]
  simp only [fun x=>(h x).2,integral_zero,and_true]
  exact integral_nonneg fun x=>(h x).1

theorem good_int (K:X→I→I→ℂ) (a:∀ i j,Integrable (fun x=>K x i j) μ)
    (h:∀ x,Good (K x)):Good (fun i j=>∫ x,K x i j ∂μ):=by
  intro z
  have m (i j:I):Integrable (fun x=>z i*conj (z j)*K x i j) μ:=
    (a i j).const_mul _
  have b (i:I):Integrable (fun x=>∑ j,z i*conj (z j)*K x i j) μ:=
    integrable_finset_sum _ fun j _=>m i j
  have e:=positive_int μ _ (integrable_finset_sum _ fun i _=>b i) (fun x=>h x z)
  rw [integral_finset_sum _ (fun i _=>b i)] at e
  convert e using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _=>m i j)]
  simp only [integral_const_mul]

namespace Replicas
variable [IsProbabilityMeasure μ]

abbrev law (n:ℕ):=Measure.pi (fun _:Fin n=>μ)
theorem pair {n:ℕ} {i j:Fin n} (h:i≠j):
    MeasurePreserving (fun x:Fin n→X=>(x i,x j)) (law μ n) (μ.prod μ):=by
  let v:=fun _:Fin n=>μ
  have a:=measurePreserving_eval v i
  have b:=measurePreserving_eval v j
  have e:=iIndepFun_pi (μ:=v) (X:=fun _=>id) (fun _=>aemeasurable_id)
  refine ⟨a.measurable.prodMk b.measurable,?_⟩
  exact ((indepFun_iff_map_prod_eq_prod_map_map a.measurable.aemeasurable
    b.measurable.aemeasurable).mp (e.indepFun h)).trans (congrArg₂ Measure.prod a.map_eq b.map_eq)

end Replicas
end UV.PhotonLimit
