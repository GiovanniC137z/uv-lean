import UV.PhotonLimitHalfMean

/-! The exponentially damped cosine transform of any bounded stationary covariance is nonnegative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


variable {a:ℝ} (p:0<a) {F:ℝ→ℝ} (h:Station F)
include p h

theorem abel_nn:0≤abel a F:=by
  haveI:=prob p
  have u:=half_nn p h
  rw [integral_prod _ (half_int p h)] at u
  have v:(fun x=>∫ y,half F (x,y) ∂law a)=ᵐ[law a]
      fun x=>exp (-a*x)*(a*abel a F):=by
    have e:∀ᵐ x ∂law a,0<x:=(withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [e] with x r
    exact after p F r
  have t:(∫ x,exp (-a*x) ∂law a)=1/2:=by
    rw [abel_law p,abel]
    simp_rw [←Real.exp_add,←add_mul]
    rw [integral_exp_mul_Ioi (by linarith : -a + -a<0),mul_zero,Real.exp_zero]
    field_simp
    ring
  rw [integral_congr_ae v,integral_mul_const,t] at u
  exact (mul_nonneg_iff_of_pos_left p).mp (by linarith)

theorem abel_cosine (ω:ℝ):0≤abel a (modulate F ω):=abel_nn p (h.modulated ω)

end Spectral
end UV.PhotonLimit
