import UV.ContinueRigidSphereRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Spinless rest contact on the selected three-dimensional space.
A real transverse unit polarization is resolved before summing the
two outgoing photon states. -/
noncomputable section
open MeasureTheory Set Real UV.SectorPlane
open scoped RealInnerProductSpace
namespace UV.RestContact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def emitted (U : H ≃ₗᵢ[ℂ] H) (ε : Spatial) (ψ : H) (i : Fin 3) :=
  (ε i : ℂ) • U ψ

theorem linear_zero (U : H ≃ₗᵢ[ℂ] H) {k ε : Spatial} (ht : ⟪k,ε⟫ = 0) (ψ : H) :
    (∑ i, (-(k i : ℂ)) • emitted U ε ψ i) = 0 := by
  have h : ∑ i, k i*ε i = 0 := by
    simpa [PiLp.inner_apply,mul_comm] using ht
  simp only [emitted,smul_smul,←Finset.sum_smul,neg_mul,Finset.sum_neg_distrib,
    ←Complex.ofReal_mul,←Complex.ofReal_sum,h,Complex.ofReal_zero,neg_zero,zero_smul]

theorem quadratic (U : H ≃ₗᵢ[ℂ] H) {ε : Spatial} (hu : ‖ε‖=1) {ψ : H} (hp : ‖ψ‖=1) :
    (∑ i, ‖emitted U ε ψ i‖^2) = ‖U ψ‖^2 ∧ ‖U ψ‖^2 = 1 := by
  have e : ∑ i, ε i ^ 2 = 1 := by
    simpa [PiLp.inner_apply,←sq,hu] using
      (real_inner_self_eq_norm_sq ε)
  simp [emitted,norm_smul,Real.norm_eq_abs,hp,e]

def mode (U : ℝ → H ≃ₗᵢ[ℂ] H) (ε : Spatial → Fin 2 → Spatial) (ψ : H) (k : Spatial) :=
  (∑ a : Fin 2, ∑ i, ‖emitted (U ‖k‖) (ε k a) ψ i‖^2) / (2*‖k‖)

theorem mode_eq (U : ℝ → H ≃ₗᵢ[ℂ] H) (ε : Spatial → Fin 2 → Spatial)
    (hu : ∀ k ≠ 0, ∀ a, ‖ε k a‖=1) {ψ : H} (hp : ‖ψ‖=1) (k : Spatial) :
    mode U ε ψ k = 1/‖k‖ := by
  by_cases hk : k=0
  · simp [mode,hk]
  have he (a) := quadratic (U ‖k‖) (hu k hk a) hp
  simp only [mode,(he _).1,(he 0).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem contact (U : ℝ → H ≃ₗᵢ[ℂ] H) (ε : Spatial → Fin 2 → Spatial)
    (hu : ∀ k ≠ 0, ∀ a, ‖ε k a‖=1) {ψ : H} (hp : ‖ψ‖=1)
    {R M : ℝ} (hr : 0≤R) (hm : 0<M) :
    (1/(2*M))*((∫ k in {k : Spatial | ‖k‖ ≤ R}, mode U ε ψ k)/(2*π)^3) =
      R^2/(8*π^2*M) := by
  let f := (Iic R).indicator (fun r : ℝ => 1/r)
  have h := integral_fun_norm_addHaar (volume : Measure Spatial) f
  have hv : (volume : Measure Spatial).real (Metric.ball 0 1) = 4*π/3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
    ring
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, hv, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul] at h
  have he : (∫ k in {k : Spatial | ‖k‖ ≤ R}, mode U ε ψ k) = ∫ k : Spatial, f ‖k‖ := by
    rw [←integral_indicator (measurableSet_le measurable_norm measurable_const)]
    congr 1
    ext k
    simp [f,Set.indicator,mode_eq U ε hu hp]
  have hr' : (∫ r in Ioi (0:ℝ),r^2*f r) = ∫ r in Ioc (0:ℝ) R, r := by
    rw [←Ioi_inter_Iic,inter_comm,←Measure.restrict_restrict measurableSet_Iic,
      ←integral_indicator measurableSet_Iic]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r h'
    have hp' : 0<r := h'
    by_cases hu' : r ≤ R
    · simp [f,hu'];field_simp
    · simp [f,hu']
  rw [he,h,hr',←intervalIntegral.integral_of_le hr,integral_id]
  field_simp
  ring

end UV.RestContact
