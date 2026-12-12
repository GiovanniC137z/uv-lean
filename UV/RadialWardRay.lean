import UV.RadialWardRescaled

/-! Identify the rescaled expression with the original trace for positive radius. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

namespace Compact

variable {P : DiracMomentum} {r : ℝ}

theorem out_ray (P : DiracMomentum) (r : ℝ) (n : UnitVector DiracMomentum) :
    out ‖P‖ (r⁻¹,⟪n.val,P⟫) = ‖n.val + r⁻¹ • P‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,n.property,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold out
  dsimp
  ring

theorem shift_ray (M : ℝ) (hp : P ≠ 0) (hr : 0 < r) (n : UnitVector DiracMomentum) :
    shift M ‖P‖ (r⁻¹,⟪n.val,P⟫) = delta M P (r • n.val) := by
  rw [shift,out_ray,delta,energy,energy,momentumRoot_difference_scaled M hp hr]
  simp only [transferScaledDelta,transferScaledOutgoingRoot,transferScaledIncomingRoot,
    n.property,one_pow]

theorem drift_ray (m : ℝ) (P Q : DiracMomentum) (hr : 0 < r) (n : UnitVector DiracMomentum) :
    (⟪n.val,P⟫+⟪Q,P⟫*r⁻¹)/(‖n.val+r⁻¹ • Q‖^2+(m*r⁻¹)^2) =
      r * drift m P (r • n.val + Q) := by
  rw [drift,energy_sq,inner_add_left,real_inner_smul_left,←scaled_shift_identity hr,
    norm_sq_mass_scale hr,←mul_div_assoc,div_mul_eq_div_div]
  congr 1
  field_simp

theorem trace_ray (a M e : ℝ) {m : ℝ} (hm : 0 < m)
    {G : Vertex} (hw : DressedWardCompatible a M m G) (hp : P ≠ 0)
    (hr : 0 < r) (n : UnitVector DiracMomentum) :
    trace a M m e ‖P‖ (r⁻¹,⟪n.val,P⟫) = r * (combined G a M m e P (r • n.val)).re := by
  have hb : back M ‖P‖ (r⁻¹,⟪n.val,P⟫) = delta M (-P) (r • n.val) := by
    simpa only [back,norm_neg,inner_neg_right] using shift_ray M (neg_ne_zero.mpr hp) hr n
  have hc : bend M ‖P‖ (r⁻¹,⟪n.val,P⟫) =
      r * (delta M (-P) (r • n.val) + delta M P (r • n.val)) := by
    have hj : energy M (r • n.val) = r * sqrt (1+(M*r⁻¹)^2) := by
      rw [energy,momentumRoot_scale hr,transferScaledIncomingRoot,n.property,one_pow]
    rw [bend,hb,shift_ray M hp hr,←second_difference,hj]
    dsimp
    field_simp
  have h₁ := drift_ray m P 0 hr n
  have h₂ := drift_ray m P P hr n
  simp only [inner_zero_left,zero_mul,smul_zero,add_zero,n.property,one_pow] at h₁
  rw [real_inner_self_eq_norm_sq] at h₂
  rw [trace,hc,hb,shift_ray M hp hr,out_ray,h₁,h₂,combined_real hm hw]
  rw [exp_difference]
  ring

end Compact
end UV.SectorPlane.RadialWard
