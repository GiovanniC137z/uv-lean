import UV.PauliFierzContractions
import UV.ContinueCarrierConeIsotropy

/-! A measurable moving orthonormal frame on the chosen spatial slice. Its first vector is the normalized momentum off zero. Only the other two unit directions are photon modes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane

structure Frame where
  basis:Spatial→OrthonormalBasis (Fin 3) ℝ Spatial
  m:∀ i,Measurable (fun k=>basis k i)
  axis:∀ k:Spatial,k≠0→basis k 0=‖k‖⁻¹ • k

namespace Frame
variable (d:Frame)

def ε (k:Mode) : UnitVector Spatial :=
  ⟨d.basis k.1 k.2.succ,(d.basis _).orthonormal.norm_eq_one _⟩

theorem eps_m : Measurable (fun k:Mode=>(d.ε k).val) := by
  apply measurable_from_prod_countable_left
  intro i
  exact d.m i.succ

theorem eps_le (k:Mode) (i:Fin 3) : |(d.ε k).val i|≤1 :=
  (PiLp.norm_apply_le _ _).trans_eq (d.ε k).property

theorem transverse (k:Mode) : inner ℝ k.1 (d.ε k).val=0 := by
  by_cases h:k.1=0
  · rw [h,inner_zero_left]
  have a:inner ℝ (d.basis k.1 0) (d.ε k).val=0:=
    (d.basis k.1).orthonormal.2 (show 0≠k.2.succ from (Fin.succ_ne_zero _).symm)
  rw [d.axis k.1 h,real_inner_smul_left] at a
  exact (mul_eq_zero.mp a).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr h))

theorem completeness {k:Spatial} (hk:k≠0) (i j:Fin 3) :
    (∑ l:Fin 2,(d.ε (k,l)).val i*(d.ε (k,l)).val j)=
      (if i=j then 1 else 0)-k i*k j/‖k‖^2 := by
  have a:=(d.basis k).sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    map_one,one_mul,EuclideanSpace.single_apply,conj_trivial] at a
  rw [Fin.sum_univ_succ,d.axis k hk] at a
  simp only [PiLp.smul_apply,smul_eq_mul] at a
  simp only [ε]
  rw [show (if i=j then (1:ℝ) else 0)=(if j=i then 1 else 0) from if_congr eq_comm rfl rfl,←a]
  ring
end Frame

def filterF (r s t:ℝ) := exp (-s*t^2-r*t)
def vector (d:Frame) (r s:ℝ) (i:Fin 3) (k:Mode) :=
  filterF r s (freq k)*(d.ε k).val i

theorem filterF_pos (r s t:ℝ) : 0<filterF r s t := exp_pos _
theorem filterF_le (r:ℝ) {s:ℝ} (h:0≤s) (t:ℝ) :
    filterF r s t≤exp (-r*t) := exp_le_exp.mpr (by nlinarith [mul_nonneg h (sq_nonneg t)])

theorem vector_m (d:Frame) (r s:ℝ) (i:Fin 3) : Measurable (vector d r s i) := by
  have a:Measurable (filterF r s):=by unfold filterF;fun_prop
  exact (a.comp freq_m).mul ((PiLp.continuous_apply 2 _ i).measurable.comp d.eps_m)

theorem vector_le (d:Frame) (r:ℝ) {s:ℝ} (h:0≤s) (i:Fin 3) (k:Mode) :
    |vector d r s i k|≤exp (-r*freq k) := by
  rw [vector,abs_mul,abs_of_pos (filterF_pos ..)]
  exact (mul_le_of_le_one_right (filterF_pos ..).le (d.eps_le _ _)).trans (filterF_le _ h _)

theorem physical_smear (d:Frame) {r s:ℝ} (a:0<r) (h:0≤s) (i:Fin 3) :
    Smear (vector d r s i) :=
  ⟨vector_m ..,r,1,a,zero_le_one,fun k=>(vector_le d r h i k).trans_eq (one_mul _).symm⟩

end UV.PauliFierz
