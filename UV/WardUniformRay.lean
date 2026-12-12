import UV.FixedTransfer
import UV.ContinuationSectorPlane
import Mathlib.Analysis.Calculus.MeanValue

/-! The uniform remainder in the fixed-transfer Ward obstruction.
Compactify the radius by t = 1/r and retain x = ⟪n,P⟫ for a unit n.
The outgoing root stays away from zero even when M = 0. -/
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace UV.SectorPlane.WardRay

private def out (p : ℝ) (z : ℝ × ℝ) :=
  1 + 2*z.2*z.1 + (z.1*p)^2

private def delta (M p : ℝ) (z : ℝ × ℝ) :=
  (2*z.2 + p^2*z.1) /
    (sqrt (out p z + (M*z.1)^2) + sqrt (1+(M*z.1)^2))

private def trace (a M m e p : ℝ) (z : ℝ × ℝ) :=
  -4*e^2*((1+z.2*z.1+(m*z.1)^2) *
    (exp (a*delta M p z)/(1+(m*z.1)^2) +
     exp (-a*delta M p z)/(out p z + (m*z.1)^2)) - 2)

private theorem smooth (a M m e p : ℝ) (z : ℝ × ℝ) (ho : 0 < out p z) :
    ContDiffAt ℝ 1 (trace a M m e p) z := by
  have h : ContDiffAt ℝ 1 (out p) z := by unfold out; fun_prop
  have h₁ : ContDiffAt ℝ 1 (delta M p) z := by
    unfold delta
    refine ContDiffAt.div (by fun_prop) (ContDiffAt.add
      (ContDiffAt.sqrt (by fun_prop) (by dsimp; positivity))
      (ContDiffAt.sqrt (by fun_prop) (by dsimp; positivity))) (by dsimp; positivity)
  unfold trace
  refine ContDiffAt.mul (by fun_prop) (ContDiffAt.sub (ContDiffAt.mul (by fun_prop)
    (ContDiffAt.add ?_ ?_)) (by fun_prop))
  · exact ContDiffAt.div (by fun_prop) (by fun_prop) (by dsimp; positivity)
  · exact ContDiffAt.div (by fun_prop) (by fun_prop) (by dsimp; positivity)

private theorem trace_zero (a M m e p x : ℝ) :
    trace a M m e p (0,x) = -8*e^2*(cosh (a*x)-1) := by
  simp [trace,delta,out,Real.cosh_eq]
  ring_nf

private theorem trace_ray (a M m e : ℝ) (P : DiracMomentum) (r : ℝ)
    (n : UnitVector DiracMomentum) :
    trace a M m e ‖P‖ (r⁻¹,⟪n.val,P⟫) = scaledFixedTransferScalar a M m e P r n.val := by
  have h : ‖n.val + r⁻¹ • P‖^2 = out ‖P‖ (r⁻¹,⟪n.val,P⟫) := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul,n.property, mul_pow,
      Real.norm_eq_abs, sq_abs]
    unfold out
    dsimp
    ring
  simp only [trace,delta,scaledFixedTransferScalar,transferScaledB,transferScaledDelta,
    transferScaledOutgoingRoot,transferScaledIncomingRoot,h,n.property,one_pow]

/-- A single constant and a single starting radius work for all unit
directions and every vertex satisfying the stated Ward identity. -/
theorem uniform_remainder (a M e : ℝ) {m : ℝ} (hm : 0 < m)
    {P : DiracMomentum} (hP : P ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4*‖P‖ ≤ r → ∀ n : UnitVector DiracMomentum,
      ∀ G, DressedWardCompatible a M m G →
      |(doubleWardBubble G a M m e P (r • n.val)).re -
        (-8 * e^2 * (cosh (a*⟪n.val,P⟫)-1))| ≤ C/r := by
  have hp := norm_pos_iff.mpr hP
  let K := Icc (0:ℝ) (4*‖P‖)⁻¹ ×ˢ Icc (-‖P‖) ‖P‖
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  let f := trace a M m e ‖P‖
  have hs : ∀ z ∈ K, ContDiffAt ℝ 1 f z := by
    rintro ⟨t,x⟩ ⟨⟨ht,ht'⟩,hx,_⟩
    apply smooth
    have hb := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 4*‖P‖)
    rw [inv_mul_cancel₀ (by positivity)] at hb
    unfold out
    dsimp at *
    nlinarith [mul_le_mul_of_nonneg_right hx ht, sq_nonneg (t*‖P‖)]
  have hd : ContinuousOn (fderiv ℝ f) K := fun z hz =>
    ((hs z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hd
  refine ⟨|C|,abs_nonneg _,fun r hr n G hw => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hx : ⟪n.val,P⟫ ∈ Icc (-‖P‖) ‖P‖ := by
    simpa [n.property] using abs_le.mp (abs_real_inner_le_norm n.val P)
  have h₀ : (0,⟪n.val,P⟫) ∈ K := ⟨⟨le_rfl, by positivity⟩,hx⟩
  have ht : (r⁻¹,⟪n.val,P⟫) ∈ K :=
    ⟨⟨by positivity,inv_anti₀ (by positivity) hr⟩,hx⟩
  have h := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hs z hz).differentiableAt le_rfl)
    (fun z hz => (hC z hz).trans (le_abs_self _)) h₀ ht
  rw [doubleWardBubble_scalar G a M e hm hw, Complex.ofReal_re,
    fixedTransferScalar_scale a M e hm hP hr0, ←trace_ray a M m e P r n,
    ←trace_zero a M m e ‖P‖]
  simpa [f,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hr0,div_eq_mul_inv,max_eq_left (inv_nonneg.mpr hr0.le)] using h

end UV.SectorPlane.WardRay
