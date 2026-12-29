import UV.OpticalEndpointBundlePositive

/-! Positive Hermitian matrices of reflected observables. Complex coefficients are arbitrary. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment Magnetic
variable {I:Type} [Fintype I]

def Good (K:I→I→ℂ):Prop:=∀ z:I→ℂ,positive (∑ i,∑ j,z i*conj (z j)*K i j)

theorem Good.limit {J:Type} {l:Filter J} [l.NeBot] {K:J→I→I→ℂ} {F:I→I→ℂ}
    (u:∀ j,Good (K j)) (a:∀ i j,Tendsto (fun r=>K r i j) l (𝓝 (F i j))):Good F:=by
  intro z
  exact positive_closure (fun r=>u r z)
    (tendsto_finset_sum _ fun i _=>tendsto_finset_sum _ fun j _=>
      tendsto_const_nhds.mul (a i j))

theorem Good.mul {K:I→I→ℂ} (h:Good K) (a:I→ℂ):
    Good (fun i j=>a i*conj (a j)*K i j):=by
  intro z
  convert h (fun i=>z i*a i) using 1
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  rw [map_mul]
  ring

theorem good_sum {J:Type} (s:Finset J) (K:J→I→I→ℂ)
    (h:∀ r,Good (K r)):Good (fun i j=>∑ r∈s,K r i j):=by
  intro z
  convert positive_sum s _ (fun r _=>h r z) using 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=s)]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_comm

theorem good_one:Good (fun _ _:I=>(1:ℂ)):=by
  intro z
  simp only [mul_one,←Finset.mul_sum,←Finset.sum_mul,←map_sum,Complex.mul_conj]
  simp [positive,Complex.normSq_nonneg]


end UV.PhotonLimit
