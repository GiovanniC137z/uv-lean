import UV.PhotonLimitCutPositive
import UV.OpticalEndpointBundleGramStep

/-! Cauchy–Binet positivity for an arbitrary family of complex relays, followed by both Hilbert-space limits. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment Magnetic
variable {I:Type} [Fintype I]
open scoped ComplexInnerProductSpace
open UV.SectorPlane UV.ExpandedFredholm SlabKernel
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J:Type} [DecidableEq J] (d:HilbertBasis J ℂ H) (A:I→H→L[ℂ]H)

omit [CompleteSpace H] in
theorem finite_gram (s t:Finset J):Good (fun i j=>gramStep d (A i) (A j) s t):=by
  simp only [gram_matrix,gram_rows]
  apply good_sum
  intro r
  let a:I→ℂ:=fun i=>((schurBetween d d t s (A i)).submatrix
    (fun j=>(routingRowEnum r j).1) id).det
  simpa only [mul_one] using good_one.mul a

omit [CompleteSpace H] in
theorem good_minor (s:Finset J):Good (fun i j=>gramMinor d (A i) (A j) s):=
  Good.limit (finite_gram d A s) (fun _ _=>gram_step_limit ..)

omit [Fintype I] [CompleteSpace H] in
theorem sum_minor (a:∀ i,Summable (fun j=>‖A i (d j)‖^2)) (i k:I):
    Summable (gramMinor d (A i) (A k)):=by
  apply Summable.of_norm
  apply schur_nuclear_minor_summable (fun j=>A k (d j)) (fun j=>A i (d j))
  exact ((a k).add (a i)).of_nonneg_of_le (fun j=>by positivity)
    (fun j=>by nlinarith only [sq_nonneg ‖A k (d j)‖, sq_nonneg ‖A i (d j)‖, sq_nonneg (‖A k (d j)‖-‖A i (d j)‖)])

omit [CompleteSpace H] in
theorem good_mixed (a:∀ i,Summable (fun j=>‖A i (d j)‖^2)):
    Good (fun i j=>mixed d (A i) (A j)):=
  Good.limit (fun t=>good_sum t _ (good_minor d A))
    (fun i j=>(sum_minor d A a i j).hasSum)


end UV.PhotonLimit
