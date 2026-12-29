import UV.PhotonLimitNullAxes
import UV.PhotonLimitCovariant

/-! Exact periodization of vector probes. Each component uses its unweighted Fourier coefficient, and the transverse projection kills gradients for every box. -/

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
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000


variable (S:Cell)
def packed (f:Tests):Input:=∑ i,S.periodize (f i) (axis i).val

theorem wire_packed (n:ℕ) (f:Tests):G.wire f plain n=packed (G.S n) f:=by
  rw [wire_sum]
  exact Finset.sum_congr rfl fun i _=>G.beam_at (restore (f i)) (axis i).val plain n

theorem packed_sum (f:Tests):
    HasSum (fun k=>∑ i,S.coefficient (f i) (axis i).val k) (packed S f):=
  hasSum_sum (f:=fun i=>S.coefficient (f i) (axis i).val)
    (a:=fun i=>S.periodize (f i) (axis i).val)
    (fun _ _=>S.periodize_sum _ _)

theorem null_mode (k:Mode) (f:Profile):
    ∑ i,S.modeRead k (axis i).val (d i f)=0:=by
  apply ext_inner_left ℝ
  intro w
  have u (t:ℝ):∑ i,p S.R k i*(S.cosineData k (axis i).val w).k t=0:=by
    simpa only [cosineData,inner_sum,real_inner_smul_right,inner_zero_right] using
      congrArg (fun x=>⟪w,x⟫) (pair_zero S k t)
  have v (t:ℝ):∑ i,p S.R k i*(S.sineData k (axis i).val w).k t=0:=by
    simpa only [sineData,inner_sum,real_inner_smul_right,inner_zero_right] using
      congrArg (fun x=>⟪w,x⟫) (odd_zero S k t)
  simp only [inner_sum,mode_pair,Envelope.first,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,inner_zero_right]
  rw [listen_zero S k (fun i=>S.cosineData k (axis i).val w) _ _ u,
    listen_zero S k (fun i=>S.sineData k (axis i).val w) _ _ v,neg_zero,zero_add]

theorem packed_grad (f:Profile):packed S (grad f)=0:=by
  have s:=packed_sum S (grad f)
  simp only [coefficient,grad,←Finset.smul_sum,null_mode,smul_zero] at s
  exact s.unique hasSum_zero

theorem packed_zero:packed S 0=0:=by
  have z:grad 0=0:=funext fun i=>map_zero (d i)
  rw [←z,packed_grad]

end Family
end Cell
end UV.PhotonLimit
