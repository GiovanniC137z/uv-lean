import UV.CarrierSoft

/-! An actual transverse spatial polarization in a locked sector plane. Shared carrier motion leaves the spatial momentum unchanged at both marks. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.CarrierResponse
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {g a Q : ℝ}



variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def transverse (p v : H) := v - (⟪p,v⟫_ℝ / ‖p‖^2) • p

theorem Above.placement (h : Above ν g) (ha : 0<a) (hq : 0<Q)
    (e n v : H) (he : ‖e‖=1) (hn : ‖n‖=1) (hv : ‖v‖=1)
    (hen : ⟪e,n⟫_ℝ=0) (hev : ⟪e,v⟫_ℝ=0) (hnv : ⟪n,v⟫_ℝ=0) :
    let q := Q • e
    let p := fun ω : ℝ => q+ω • n
    let F := fun ω => damp a ‖p ω‖ * ‖transverse (p ω) v‖^2 * response ν ω / ‖p ω‖^2
    Integrable F ∧ damp a ‖q‖ * (∫ ω,F ω)/(2*π) = bridge a ν Q := by
  let p := fun ω : ℝ => Q • e+ω • n
  have hp (ω : ℝ) : ‖p ω‖^2 = Q^2+ω^2 := by
    simp [p,norm_add_sq_real,norm_smul,Real.norm_eq_abs,he,hn,real_inner_smul_left,
      real_inner_smul_right,hen,sq_abs]
  have ht (ω : ℝ) : transverse (p ω) v = v := by
    simp [p,transverse,inner_add_left,real_inner_smul_left,hev,hnv]
  have hw (ω : ℝ) : ‖p ω‖ = sqrt (Q^2+ω^2) := by rw [←hp,sqrt_sq (norm_nonneg _)]
  have hb : ‖Q • e‖ = Q := by simp [norm_smul,he,abs_of_pos hq]
  have Hf : (fun ω => damp a ‖p ω‖ * ‖transverse (p ω) v‖^2 * response ν ω / ‖p ω‖^2) =
      fun ω => damp a (sqrt (Q^2+ω^2)) * response ν ω/(Q^2+ω^2) := by
    funext ω
    rw [ht,hv,one_pow,mul_one,hp,hw]
  change Integrable (fun ω => damp a ‖p ω‖ * ‖transverse (p ω) v‖^2 * response ν ω / ‖p ω‖^2) ∧
    damp a ‖Q • e‖ * (∫ ω,damp a ‖p ω‖ * ‖transverse (p ω) v‖^2 * response ν ω / ‖p ω‖^2)/(2*π)
      = bridge a ν Q
  rw [Hf,hb]
  exact ⟨h.bridge_integrable ha hq,rfl⟩

theorem Above.residue_pos (h : Above ν g) (hn : ν≠0) : 0 < ∫ x, x⁻¹ ∂ν := by
  have := h.chi_positive 0 hn
  rw [chi_zero] at this
  linarith

end UV.CarrierResponse
