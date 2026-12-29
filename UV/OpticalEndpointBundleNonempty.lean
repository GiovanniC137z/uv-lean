import UV.OpticalEndpointBundleGramStep

/-! The nonempty Gram minors have an exponential product bound in the squared column sums. The empty minor has unit coefficient even for a zero-dimensional spatial space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic

open UV.ExpandedFredholm SlabKernel
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J:Type} [DecidableEq J] (d:HilbertBasis J ℂ H) (A B:H→L[ℂ]H) 

def gramPrice := exp (∑' j,‖A (d j)‖^2)

theorem gram_expenditure (t:Finset J) :
    ‖gramMinor d A B t‖≤∏ i∈t,(‖A (d i)‖^2+‖B (d i)‖^2) := by
  apply (gram_cap d A B t).trans
  rw [expense,expense,←Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _=>by positivity) fun i _=>?_
  nlinarith [sq_nonneg (‖A (d i)‖-‖B (d i)‖)]

def nonemptySum (f:Finset (Finset J)) := ∑ t∈f.erase ∅,gramMinor d A B t

variable (h:Summable (fun i=>‖A (d i)‖^2)) (k:Summable (fun i=>‖B (d i)‖^2))
include h k

theorem nonempty_bound (f:Finset (Finset J)) :
    ‖nonemptySum d A B f‖≤gramPrice d A*gramPrice d B := by
  rw [gramPrice,gramPrice,←exp_add,←h.tsum_add k]
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum (fun i _=>gram_expenditure d A B i)).trans
    (schur_partial_product_bound _ (fun _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) (h.add k) _)

theorem nonempty_limit : Tendsto (nonemptySum d A B) atTop (𝓝 (mixed d A B-1)) := by
  have a:Summable (gramMinor d A B):=
    (schur_finset_product_summable _ (fun _=>add_nonneg (sq_nonneg _) (sq_nonneg _))
      (h.add k)).of_norm_bounded (gram_expenditure d A B)
  apply (a.hasSum.sub_const (1:ℂ)).congr'
  filter_upwards [eventually_ge_atTop ({∅}:Finset (Finset J))] with f hf
  have j:∅∈f:=Finset.singleton_subset_iff.mp hf
  have y:gramMinor d A B ∅=1:=Matrix.det_isEmpty
  rw [nonemptySum,←Finset.sum_erase_add _ _ j,y,add_sub_cancel_right]


end Magnetic

end UV.OpticalMoment
