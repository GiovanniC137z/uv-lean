import UV.RadialWardIntegral

/-! The same strictly positive cubic coefficient governs both the signed
real integral and the norm integral on the prescribed common balls. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

open Metric

variable {G : Vertex} {a M m e : ℝ} {P : DiracMomentum}

theorem leading_nonneg (ha : 0 < a) (e : ℝ) (P : DiracMomentum) :
    0 ≤ model (leading a e P) := by
  intro k
  by_cases hk : k = 0
  · simp [model,hk]
  have hi := abs_real_inner_le_norm (‖k‖⁻¹ • k) P
  rw [show ‖‖k‖⁻¹ • k‖ = 1 from norm_smul_inv_norm hk,one_mul] at hi
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hs
  have hv := sub_nonneg.mpr hs
  change 0 ≤ model _ _
  unfold model leading
  positivity

theorem leading_pos (ha : 0 < a) (he : e ≠ 0) (hp : P ≠ 0)
    (hi : IntegrableOn (model (leading a e P)) (ball 0 1)) :
    0 < ∫ k in ball (0:DiracMomentum) 1, model (leading a e P) k := by
  obtain ⟨n,hn⟩ := normal_unit P
  let x := (1/2:ℝ) • n.val
  have hx : ‖x‖ = 1/2 := by norm_num [x,norm_smul,n.property]
  have hn' : ‖x‖⁻¹ • x = n.val := by
    rw [hx]
    exact inv_smul_smul₀ (by norm_num : (1/2:ℝ) ≠ 0) n.val
  have hl : 0 < model (leading a e P) x := by
    rw [model,hn',hx,leading,hn]
    simp only [mul_zero,exp_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    positivity
  have hc : ContinuousAt (model (leading a e P)) x := by
    have hnz : ‖x‖ ≠ 0 := by rw [hx]; norm_num
    unfold model leading
    fun_prop (disch := exact hnz)
  rw [integral_pos_iff_support_of_nonneg (leading_nonneg ha e P) hi,
    Measure.restrict_apply' measurableSet_ball]
  apply Measure.measure_pos_of_mem_nhds volume (x := x)
  exact inter_mem (hc.eventually_ne hl.ne') (isOpen_ball.mem_nhds (by
    rw [mem_ball,dist_zero_right,hx]; norm_num))

theorem combined_norm (hm : 0 < m) (hw : DressedWardCompatible a M m G)
    (e : ℝ) (P k : DiracMomentum) :
    ‖combined G a M m e P k‖ = |(combined G a M m e P k).re| := by
  rw [combined_identity hm hw,Matrix.trace_sub,dressedDirac_mixed_trace,
    dressedDirac_mixed_trace,←Complex.ofReal_sub,←Complex.ofReal_pow,←Complex.ofReal_mul,
    Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]

theorem signed_and_absolute (hm : 0 < m) (hw : DressedWardCompatible a M m G)
    (ha : 0 < a) (he : e ≠ 0) (hp : P ≠ 0) :
    let c := ∫ k in ball (0:DiracMomentum) 1, model (leading a e P) k
    0 < c ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 0 < R →
      |(∫ k in ball (0:DiracMomentum) R, (combined G a M m e P k).re) - R^3*c| ≤ D*R^2 ∧
      |(∫ k in ball (0:DiracMomentum) R, ‖combined G a M m e P k‖) - R^3*c| ≤ D*R^2 := by
  intro c
  let f := fun k => (combined G a M m e P k).re
  have hf : Continuous f := by
    simp only [f,combined_real hm hw,drift,delta,energy]
    fun_prop (disch := intros; positivity)
  have hl : Continuous (leading a e P) := by unfold leading; fun_prop
  obtain ⟨C,_,hC⟩ := Compact.uniform_remainder a M e hm hp
  obtain ⟨B,hB,hb⟩ := all_radii hf hl (R := 4*‖P‖) (C := C) (fun r hr n => hC r hr n G hw)
  have hnorm : Continuous (fun k => ‖combined G a M m e P k‖) := by
    simp_rw [combined_norm hm hw]
    exact hf.abs
  have hb' (k : DiracMomentum) (hk : k ≠ 0) :
      |‖combined G a M m e P k‖ - model (leading a e P) k| ≤ B * (‖k‖^2)⁻¹ := by
    have h := (abs_abs_sub_abs_le_abs_sub _ _).trans (hb k hk)
    rw [abs_of_nonneg (leading_nonneg ha e P k)] at h
    rw [combined_norm hm hw]
    exact h
  have hd : 0 ≤ ∫ k in ball (0:DiracMomentum) 1, (‖k‖^2)⁻¹ :=
    integral_nonneg fun _ => by positivity
  exact ⟨leading_pos ha he hp (integrated_error hf hl hb zero_lt_one).1,_,
    mul_nonneg hB hd,fun _ hR =>
      ⟨(integrated_error hf hl hb hR).2,(integrated_error hnorm hl hb' hR).2⟩⟩

end UV.SectorPlane.RadialWard
