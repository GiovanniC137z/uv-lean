import UV.PhotonLimitSideLimit
import UV.PhotonLimitDetector

/-! All translated smoothened point samples belong to the respective closed subspaces, by convergence of their actual signed Fourier sums. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

theorem both_sum (V:Submodule ℝ (Input×Input)) (t s:ℝ) (x y v:Spatial)
    (h:∀ k,(S.spot k x v t,S.spot k y v s)∈V):
    (S.sensor x v t,S.sensor y v s)∈V.topologicalClosure:=by
  have z:= (S.signal_sum x v t).hasSum.prodMk_nhds (S.signal_sum y v s).hasSum
  refine mem_closure_of_tendsto z (Eventually.of_forall fun d=>?_ )
  have b:(∑ k ∈ d,S.factor k • (S.spot k x v t,S.spot k y v s))∈V:=V.sum_mem
    (fun i _=>V.smul_mem _ (h i))
  rw [show (∑ k ∈ d,S.signal x v t k,∑ k ∈ d,S.signal y v s k)=
      ∑ k ∈ d,S.factor k • (S.spot k x v t,S.spot k y v s) from by
    apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Cell.signal] <;> rfl]
  exact b

theorem move_sensor (h:Event) (t:ℝ) (x v:Spatial):
    (S.sensor x v t,S.sensor (h.2+x) v (h.1+t))∈S.moved h:=by
  apply S.both_sum
  intro k
  exact ⟨_,S.spot_local k x v t,by rw [zero_add],S.spot_add ..⟩

theorem reflect_sensor (t:ℝ) (p:0≤t) (x v:Spatial):
    (S.sensor x v (-t),S.sensor x v t)∈S.reflected:=by
  apply S.both_sum
  exact fun k=>S.spot_paired k x v p


end Cell
end UV.PhotonLimit
