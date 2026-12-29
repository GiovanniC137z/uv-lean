import UV.PhotonLimitReplicaEntry
import UV.PhotonLimitReplicaGrid

/-! From pointwise reflected matrices to independent half samples. The contribution of the diagonal is of order one over the number of replicas. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment Magnetic
variable {I:Type} [Fintype I]
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]
open Replicas

variable (K:I→I→X × X→ℂ) (m:∀ i j,Measurable (K i j))
  (b:∀ i j,∃ C:ℝ,∀ x,‖K i j x‖≤C)
  (h:∀ n (x:Fin n→X),Good (fun i j:I × Fin n=>K i.1 j.1 (x i.2,x j.2)))

include m b h
theorem replicas_good:Good (fun i j=>main μ (K i j)):=by
  have t (n:ℕ):Good (fun i j=>mean μ (K i j) (n+1)):=by
    let F:=fun (x:Fin (n+1)→X) (i j:I × Fin (n+1))=>K i.1 j.1 (x i.2,x j.2)
    have a (i j:I × Fin (n+1)):Integrable (fun x=>F x i j) (law μ (n+1)):=by
      obtain ⟨C,l⟩:=b i.1 j.1
      exact (integrable_const C).mono' ((m _ _).comp
        ((measurable_pi_apply i.2).prodMk (measurable_pi_apply j.2))).aestronglyMeasurable
        (ae_of_all _ fun _=>l _)
    have e:= (good_int (law μ (n+1)) F a (h _)).blocks
    change Good (fun i j=>∑ a,∑ d,term μ (K i j) (n+1) a d) at e
    simp_rw [fun i j=>grid_eq μ (K i j) (m i j) (n+1) (Nat.succ_pos _)] at e
    exact Good.cancel (by positivity) e
  exact Good.limit t fun i j=>(mean_limit μ (K i j)).comp (tendsto_add_atTop_nat 1)


end UV.PhotonLimit
