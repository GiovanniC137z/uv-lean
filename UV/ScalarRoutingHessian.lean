import UV.ScalarRoutingRotation

/-! Route both cyclic orders from the massless leg. In a spectral
slot the diagonal contact uses one common unshifted momentum. The
linear insertions are off diagonal and visit two different momenta. -/
noncomputable section
namespace UV.ScalarRouting
open Matrix Real MeasureTheory Set

def legs (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a⁻¹,0;0,b⁻¹]
def mark (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,√s;√s,0]
def direct : Matrix (Fin 2) (Fin 2) ℝ := !![2,0;0,-2]

/-- First vary the logarithm, then include the half log and Taylor factors. -/
def routed (s : ℝ) (p q : Q) :=
  let D := legs (‖q‖^2) (‖q+p‖^2+s)
  ((legs (‖q‖^2) (‖q‖^2+s)*direct).trace-(D*mark s*D*mark s).trace)/4

theorem traced {s : ℝ} (hs : 0<s) (p q : Q) (hq : q≠0) :
    routed s p q = s/2 * delta 0 s p q := by
  have he := norm_pos_iff.mpr hq
  simp [routed,legs,mark,direct,Matrix.trace,Fin.sum_univ_two,delta]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hs.le]
  ring

theorem response (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hs : ∀ᵐ s ∂ρ,0<s) (p : Q) :
    let L := fun s => s*(∫ x in Ioo (0:ℝ) 1,log (1+x*‖p‖^2/s))
    Integrable L ρ ∧ (∀ᵐ s ∂ρ, Integrable (routed s p)) ∧
      (∫ s,(∫ q,routed s p q)/(2*π)^4 ∂ρ) = 1/(32*π^2)*(∫ s,L s ∂ρ) := by
  intro L
  have e (s : ℝ) (h : 0<s) :
      routed s p =ᵐ[volume] (fun q => s/2*delta 0 s p q) := by
    filter_upwards [show ∀ᵐ q : Q,q≠0 by simp [ae_iff]] with q hq
    exact traced h p q hq
  refine ⟨(half_log ρ hs p).1,?_,?_⟩
  · filter_upwards [hs] with s h
    exact ((tail le_rfl h p).const_mul _).congr (e s h).symm
  · apply Eq.trans _ (half_log ρ hs p).2
    apply integral_congr_ae
    filter_upwards [hs] with s h
    rw [integral_congr_ae (e s h),integral_const_mul]
    ring

end UV.ScalarRouting
