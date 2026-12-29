import UV.PhotonLimitDenseProbes
import UV.PhotonLimitFamily

/-! Actual stationary-state extraction in the prescribed order. A single increasing sequence works for all real points, times, and polarizations. -/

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


open Parameters Mesh TopologicalSpace
theorem choose_family {P:Parameters} {C q:ℝ} (h:P.Budget C) (e:δ C q<1):
    Nonempty (Family P C q):=by
  let S:=fun n=>P.boxAt q (side_seq n) (side_seq_ge n)
  obtain ⟨a,d⟩:=exists_dense_seq Probe
  choose D b t using fun n=>(S n).prepare h.1 (h.2 _ (S n).hr) e
    (fun i=>(S n).sample (a i))
  let u (n:ℕ) (z:Probe):=(D n).A ((S n).sample z)
  let B (i:ℕ):=allowance (δ C q) ((∫ x,wall x)*(‖(a i).2.2‖*‖(a i).2.2‖))
  have f (n i:ℕ):Tail (D n).P (u n (a i)) (B i):=
    tail_le (t n i) (allowance_le e ((S n).uniform_sq _))
  have r:Tendsto (fun n=>(S n).R) atTop atTop:=side_seq_large
  have g (z:Probe) (ε:ℝ) (p:0<ε):∃ i,∀ n,dist (u n z) (u n (a i))≤ε:=by
    have y:=slope_pos e
    obtain ⟨i,w⟩:=dense_probes S r d z (ε/slope (δ C q)) (by positivity)
    refine ⟨i,fun n=>?_⟩
    exact ((b n).dist (f:=(D n).A.toLinearMap) e ((S n).sample z) ((S n).sample (a i))).trans
      (by rw [mul_comm];exact (le_div_iff₀ y).mp (w n))
  obtain ⟨s,v,Y,K,X,l,_⟩:=extract (fun n=>(D n).P) u a B f g
  exact ⟨⟨h,e,S ∘ s,fun _=>rfl,r.comp v.tendsto_atTop,fun n=>D (s n),
    fun n=>b (s n),Y,K,X,l⟩⟩


end Cell
end UV.PhotonLimit
