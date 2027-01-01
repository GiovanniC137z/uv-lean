import UV.EditionAngularResponse
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Basic

/-! One Euclidean probe from p to the zero slot on a fixed sector plane.
Input and output planes in the direct sum of modes are distinguished by
the injections. No division at p' = 0, continuation or boundary shift. -/
noncomputable section
namespace UV.EditionWard
open ContinuousLinearMap

variable {S H : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- HJ=hJ on the range of the zero-slot injection and the inverse
identity on that domain. Only the bounded resolvent is differentiated. -/
theorem zero_slot (J : S →L[ℂ] H) (R : H →L[ℂ] H) (h : ℝ) (hh : 0<h)
    (heig : ∀ s, R.adjoint ((h:ℂ) • J s) = J s) :
    J.adjoint.comp R = (h:ℂ)⁻¹ • J.adjoint := by
  have eq : (R.adjoint.comp J) = (h:ℂ)⁻¹ • J := by
    ext s
    rw [comp_apply,smul_apply,eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr hh.ne'),
      ←map_smul,heig]
  have h' := congrArg adjoint eq
  rw [adjoint_comp,adjoint_adjoint,map_smulₛₗ] at h'
  simpa using h'

set_option maxHeartbeats 650000 in

/-- Differentiate the complete numerator, including the Dirac insertion
from moving the variation of the left factor to the right. Here R is
the free block resolvent, with Jp and J₀ the two copies of J. -/
theorem numerator (Jp J₀ : S →L[ℂ] H) (R v : H →L[ℂ] H)
    (γ S₀ I₀ : S →L[ℂ] S) (e h A₀ : ℝ) (hh : 0<h)
    (heig : ∀ s, R.adjoint ((h:ℂ) • J₀ s) = J₀ s) :
    let q := Complex.I * (e:ℂ)
    let F := fun t : ℝ => J₀.adjoint.comp
      ((AngularWilson.perturbed R (t • (q • v))).comp Jp)
    HasDerivAt (fun t : ℝ =>
      (A₀:ℂ)⁻¹ • (F t - (A₀:ℂ) • I₀) + t • (q • (γ * S₀)))
      (q • (γ * S₀ - (1/((h:ℂ)*A₀)) • (J₀.adjoint.comp (v.comp (R.comp Jp))))) 0 := by
  intro q F
  let W := ((compL ℂ S H S) J₀.adjoint).comp ((compL ℂ S H H).flip Jp)
  have hd : HasDerivAt (fun t : ℝ => t • (q • v)) (q • v) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (q • v)
  have hr := AngularWilson.perturbed_derivative R hd (by simp)
  simp only [zero_smul,AngularWilson.perturbed_zero] at hr
  have hf : HasDerivAt F (W (-(R * (q • v) * R))) 0 :=
    by
      have hl : HasFDerivAt W (W.restrictScalars ℝ) (AngularWilson.perturbed R ((0:ℝ) • (q • v))) := W.hasFDerivAt.restrictScalars ℝ
      exact hl.comp_hasDerivAt 0 hr
  have hp : HasDerivAt (fun t : ℝ => t • (q • (γ * S₀))) (q • (γ * S₀)) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (q • (γ * S₀))
  apply (((hf.sub_const ((A₀:ℂ) • I₀)).const_smul (A₀:ℂ)⁻¹).add hp).congr_deriv
  have hw : W (R * v * R) = (h:ℂ)⁻¹ • (J₀.adjoint.comp (v.comp (R.comp Jp))) := by
    change J₀.adjoint.comp (((R.comp v).comp R).comp Jp) = _
    rw [comp_assoc,comp_assoc,←comp_assoc,zero_slot J₀ R h hh heig,smul_comp]
  rw [mul_smul_comm,smul_mul_assoc,map_neg,map_smul,hw,smul_neg,smul_sub,sub_eq_add_neg,
    add_comm,one_div,mul_inv_rev,smul_smul,smul_smul,smul_smul]
  congr 3
  ring

end UV.EditionWard
