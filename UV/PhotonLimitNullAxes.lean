import UV.PhotonLimitTestSeries
import UV.PhotonLimitAxes

/-! Longitudinal cancellation takes place mode by mode, already in the free Hilbert space. It is independent of the averaging law. -/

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


variable (S:Cell) (k:Mode)
theorem proj_zero:projection S.R k (p S.R k)=0:=by
  let u:=p S.R k
  change trans u u=0
  by_cases a:u=0
  · rw [a,map_zero]
  rw [trans_formula,real_inner_self_eq_norm_sq,div_self (by positivity),one_smul,sub_self]

theorem row_zero (l:Mode) (b:Bool) (t:ℝ):
    ∑ i,p S.R k i • S.row l b t (projection S.R k (axis i).val)=0:=by
  have r:S.row l b t (projection S.R k (∑ i,p S.R k i • (axis i).val))=0:=by
    rw [←expand_axis,proj_zero,map_zero]
  simpa only [map_smul,map_sum] using r

theorem pair_zero (t:ℝ):∑ i,p S.R k i • S.pair k t (axis i).val=0:=by
  simp only [pair_def,smul_add,Finset.sum_add_distrib,row_zero,add_zero]
theorem odd_zero (t:ℝ):∑ i,p S.R k i • S.oddPart k (axis i).val t=0:=by
  simp only [oddPart,smul_sub,Finset.sum_sub_distrib,row_zero,sub_zero]

theorem listen_zero (a:Fin 3→Envelope) (φ:ℝ) (f:Profile)
    (e:∀ t,∑ i,p S.R k i*(a i).k t=0):
    ∑ i,p S.R k i*(a i).listen (p S.R k) φ f=0:=by
  simp only [Envelope.listen,←integral_const_mul]
  rw [←integral_finset_sum _ (fun i _=>((a i).tone_int (p S.R k) φ f).const_mul (p S.R k i))]
  simp only [Envelope.tone,←mul_assoc,←Finset.sum_mul,e,zero_mul,integral_zero]

end Family
end Cell
end UV.PhotonLimit
