import UV.PauliFierzPolarization

/-! Summing the two physical polarizations gives the transverse projector. Reflection and coordinate exchange yield the off-diagonal and diagonal Gram entries. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
variable (d:Frame) {r s:ℝ} (a:0<r) (h:0≤s)

def beamBody (r s:ℝ) (i j:Fin 3) (k:Spatial) :=
  filterF r s ‖k‖^2*((if i=j then 1 else 0)-k i*k j/‖k‖^2)/‖k‖

include a h
theorem gram_body (i j:Fin 3) :
    gram (vector d r s i) (vector d r s j) = δ*∫ k,beamBody r s i j k := by
  rw [gram,photon,integral_prod _
    ((physical_smear d a h i).pair (physical_smear d a h j)),light_int]
  refine congrArg (δ*·) (integral_congr_ae ?_)
  filter_upwards [show ∀ᵐ k:Spatial ∂volume,k≠0 from by simp [ae_iff]] with k hk
  rw [integral_fintype _ (by exact Integrable.of_finite)]
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,vector,freq,beamBody,←d.completeness hk,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _=>by ring

theorem gram_orthogonal (i j:Fin 3) (n:i≠j) :
    gram (vector d r s i) (vector d r s j)=0 := by
  have t:=(coneSpatialFlip_measurePreserving i).integral_comp
    (coneSpatialFlip i).toHomeomorph.measurableEmbedding (beamBody r s i j)
  have e (k:Spatial) : beamBody r s i j (coneSpatialFlip i k)= -beamBody r s i j k:=by
    simp [beamBody,n,n.symm]
    ring
  simp_rw [e] at t
  rw [integral_neg] at t
  rw [gram_body d a h,(neg_eq_self ℝ ℝ).mp t,mul_zero]

theorem gram_equal (i j:Fin 3) :
    gram (vector d r s i) (vector d r s i)=gram (vector d r s j) (vector d r s j) := by
  rw [gram_body d a h,gram_body d a h]
  have t:=(coneSpatialSwap_measurePreserving i j).integral_comp
    (coneSpatialSwap i j).toHomeomorph.measurableEmbedding (beamBody r s i i)
  have e (k:Spatial) : beamBody r s i i (coneSpatialSwap i j k)=beamBody r s j j k:=by
    rw [beamBody,beamBody,coneSpatialSwap_norm,coneSpatialSwap_apply,Equiv.swap_apply_left]
    simp
  simp_rw [e] at t
  rw [t]

end UV.PauliFierz
