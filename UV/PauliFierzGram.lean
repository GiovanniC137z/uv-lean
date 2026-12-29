import UV.PauliFierzIsotropy
import UV.PauliFierzDensity

/-! Trace of the transverse Gram matrix and its exact isotropic normalization, with the two independent photon marks retained. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
variable (d:Frame) {r s:ℝ} (a:0<r) (h:0≤s)
include a h

theorem gram_trace :
    (∑ i,gram (vector d r s i) (vector d r s i))=3*gamma r s := by
  unfold gram
  rw [←integral_finset_sum (f:=fun i k=> vector d r s i k * vector d r s i k) _ fun i _=>(physical_smear d a h i).pair (physical_smear d a h i),
    ←photon_mass]
  refine integral_congr_ae (.of_forall fun k=>?_ )
  simp only [vector,←sq,mul_pow,←Finset.mul_sum]
  have q:=EuclideanSpace.norm_sq_eq (d.ε k).val
  simp only [(d.ε k).property,Real.norm_eq_abs,sq_abs,one_pow] at q
  rw [←q,mul_one]

theorem gram_vector (i j:Fin 3) :
    gram (vector d r s i) (vector d r s j) = if i=j then gamma r s else 0 := by
  split
  · rename_i ne
    subst j
    have t:=gram_trace d a h
    rw [Fin.sum_univ_three,gram_equal d a h 0 i,gram_equal d a h 1 i,gram_equal d a h 2 i] at t
    linarith
  · exact gram_orthogonal d a h _ _ ‹_›

end UV.PauliFierz
