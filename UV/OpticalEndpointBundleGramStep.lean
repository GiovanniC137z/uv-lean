import UV.OpticalEndpointBundleBinet

/-! A projected mixed minor is a Gram determinant of finite rectangular columns, bounded by the original column norms. The projection is removed on each finite minor. -/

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
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J:Type} [DecidableEq J] (d:HilbertBasis J ℂ H) (A B:H→L[ℂ]H) (s t:Finset J)

open scoped Matrix

def gramStep := Matrix.det (fun i j:s=>⟪B (d i),schurProject d t (A (d j))⟫)
def expense := ∏ i∈s,‖A (d i)‖

omit [CompleteSpace H] in
theorem gram_matrix : gramStep d A B s t=
    ((schurBetween d d t s B)ᴴ*schurBetween d d t s A).det := by
  apply congrArg Matrix.det
  funext i j
  change ⟪B (d i),∑ k:t,⟪d k,A (d j)⟫ • d k⟫=
    ∑ k:t,conj ⟪d k,B (d i)⟫*⟪d k,A (d j)⟫
  simp only [inner_sum,inner_smul_right,inner_conj_symm]
  exact Finset.sum_congr rfl fun k _=>mul_comm _ _

omit [CompleteSpace H] in
theorem gram_step_bound : ‖gramStep d A B s t‖≤expense d A s*expense d B s := by
  apply (schur_mixed_gram_bound (fun i:s=>B (d i)) (fun i:s=>schurProject d t (A (d i)))).trans
  apply le_trans (b:=∏ i:s,‖B (d i)‖*‖A (d i)‖)
  · exact Finset.prod_le_prod (fun _ _=>by positivity) fun i _=>
      mul_le_mul_of_nonneg_left (schur_project_le d t _) (norm_nonneg _)
  rw [Finset.prod_mul_distrib,mul_comm,expense,expense,Finset.prod_coe_sort s (fun i=>‖A (d i)‖),
    Finset.prod_coe_sort s (fun i=>‖B (d i)‖)]

omit [CompleteSpace H] in
theorem gram_step_limit : Tendsto (gramStep d A B s) atTop (𝓝 (gramMinor d A B s)) := by
  have m:Tendsto (fun t=>Matrix.of (fun i j:s=>⟪B (d i),schurProject d t (A (d j))⟫)) atTop
      (𝓝 (Matrix.of (fun i j:s=>⟪B (d i),A (d j)⟫))) :=
    tendsto_pi_nhds.mpr fun i=>tendsto_pi_nhds.mpr fun j=>
      tendsto_const_nhds.inner (𝕜:=ℂ) (schur_project_tendsto d (A (d j)))
  exact continuous_id.matrix_det.continuousAt.tendsto.comp m

omit [CompleteSpace H] in
theorem gram_cap : ‖gramMinor d A B s‖≤expense d A s*expense d B s :=
  le_of_tendsto' (gram_step_limit d A B s).norm (gram_step_bound d A B s)


end Magnetic

end UV.OpticalMoment
