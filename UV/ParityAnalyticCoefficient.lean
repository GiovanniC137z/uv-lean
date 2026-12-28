import UV.ParityAnalyticGaussian

/-! Cyclic trace, direct contact and integration by parts in the
relative insertion time give the factor of h. The normalization
includes the full Fourier measure and the parity factor one half. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open UV.SectorPlane
open scoped RealInnerProductSpace
variable (Q : ScalarMomentum) (u : UnitVector ScalarMomentum)
  (hQ : ⟪u.val,Q⟫=0) {t : ℝ} (ht : 0<t)
include ht hQ

theorem separated_trace :
    Integrable (fun k => ∫ s in (0:ℝ)..1,separated Q u t k s) ∧
    (∫ k,∫ s in (0:ℝ)..1,separated Q u t k s)=
      4*(2/t+‖Q‖^2)*(Real.pi^2/t^2)*portalSpinMark (t*‖Q‖^2) := by
  have he := separated_joint Q u hQ ht
  simp only [intervalIntegral.integral_of_le zero_le_one,portalSpinMark]
  refine ⟨he.integral_prod_left,?_⟩
  rw [integral_integral_swap (f:=separated Q u t) he]
  simp_rw [fun s => (separated_value Q u hQ ht s).2,integral_const_mul]

theorem pair_trace (hq : Q≠0) :
    Integrable (pairHeat Q u t) ∧
    (∫ k,pairHeat Q u t k)=16*Real.pi^2*‖Q‖^2*portalMark (t*‖Q‖^2) := by
  obtain ⟨hi,he⟩ := separated_trace Q u hQ ht
  obtain ⟨hj,hf⟩ := contact_trace Q ht
  refine ⟨(hj.const_mul (-t)).add (hi.const_mul (t^2)),?_⟩
  unfold pairHeat
  rw [integral_add (hj.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,he,hf]
  have hX : 0<‖Q‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have h := portal_mark_contact (mul_ne_zero ht.ne' hX.ne')
  calc
    _ = 4*Real.pi^2*‖Q‖^2*(portalSpinMark (t*‖Q‖^2)+
      2*(portalSpinMark (t*‖Q‖^2)-1)/(t*‖Q‖^2)) := by
        field_simp
        <;> ring
    _ = _ := by rw [h];ring

def polarizationHeat (t : ℝ) :=
  (∫ k,pairHeat Q u t k)/(2*(2*Real.pi)^4*‖Q‖^2)

theorem polarization_value (hq : Q≠0) :
    polarizationHeat Q u t=portalMark (t*‖Q‖^2)/(2*Real.pi^2) := by
  rw [polarizationHeat,(pair_trace Q u hQ ht hq).2]
  have hx := norm_pos_iff.mpr hq
  field_simp
  <;> ring

end UV.ParityFinish
