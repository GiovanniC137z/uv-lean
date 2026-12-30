import UV.CriticalWilsonLogTrace

/-! Exhaust the matrix slots in both indices. The cutoff of the intermediate product has precisely the finite matrix trace. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


def clip (s : Finset I) (b : HSKernel I) :=
  ∑ p ∈ s ×ˢ s, b p • modeBasis (I × I) p

theorem clip_tendsto (b : HSKernel I) :
    Tendsto (fun s => clip s b) atTop (𝓝 b) :=
  ((modeBasis (I × I)).hasSum_repr b).comp
    (tendsto_finset_prod_atTop.comp (tendsto_atTop_diagonal (α:=Finset I)))

theorem clip_entry (s : Finset I) (b : HSKernel I) (p : I × I) :
    clip s b p = if p ∈ s ×ˢ s then b p else 0 := by
  let z := modeBasis (I × I)
  have h := z.repr_apply_apply (clip s b) p
  change clip s b p = ⟪z p,clip s b⟫ at h
  rw [h]
  unfold clip
  simp only [inner_sum,inner_smul_right,show modeBasis (I×I)=z from rfl,
    orthonormal_iff_ite.mp z.orthonormal,mul_ite,mul_one,mul_zero]
  simp

theorem finite_trace (s : Finset I) (a b : HSKernel I) :
    (hsSection s a * hsSection s b).trace =
      ∑ p ∈ s ×ˢ s, a p * b p.swap := by
  rw [Finset.sum_product]
  change (∑ i : s, (hsSection s a * hsSection s b) i i) = ∑ i ∈ s, ∑ j ∈ s, a (i,j)*b (j,i)
  rw [← Finset.sum_coe_sort s (fun i => ∑ j ∈ s, a (i,j)*b (j,i))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_apply,← Finset.sum_coe_sort s (fun j => a (i,j)*b (j,i))]
  rfl

theorem trace_limit (a b : HSKernel I) :
    Tendsto (fun s => (hsSection s a * hsSection s b).trace) atTop (𝓝 (tr a b)) := by
  simp_rw [finite_trace]
  exact (tr_entries a b).comp
    (tendsto_finset_prod_atTop.comp (tendsto_atTop_diagonal (α:=Finset I)))


end UV.CriticalWilson.LogDeficit
