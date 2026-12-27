import UV.ZeroLaplaceContact

/-! The signed Laplace density changes sign once, at t = 7.
The mass calculation includes the unit translation of b. -/

noncomputable section
open Filter MeasureTheory Real Set UV.SectorPlane
open scoped Topology
namespace UV.OutsideNormalization

set_option maxHeartbeats 1300000

def primitiveA (t : ℝ) := -12 * (1+t)⁻¹^2 + 8 * (1+t)⁻¹^3
def primitiveB (t : ℝ) := -24 * (2+t)⁻¹^2 + 88 * (2+t)⁻¹^3 - 96 * (2+t)⁻¹^4

theorem primitive_a (t : ℝ) (ht : 0 ≤ t) : HasDerivAt primitiveA (a t) t := by
  have h := ((hasDerivAt_id' t).const_add 1).inv (by positivity)
  convert ((h.pow 2).const_mul (-12)).add ((h.pow 3).const_mul 8) using 1
  norm_num [a]
  field_simp
  ring

theorem primitive_b (t : ℝ) (ht : 0 ≤ t) : HasDerivAt primitiveB (b t) t := by
  have h := ((hasDerivAt_id' t).const_add 2).inv (by positivity)
  convert (((h.pow 2).const_mul (-24)).add ((h.pow 3).const_mul 88)).sub
    ((h.pow 4).const_mul 96) using 1
  norm_num [b]
  field_simp
  ring

theorem reciprocal_limit (c : ℝ) : Tendsto (fun t => (c + t)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop c tendsto_id)

theorem mass_a : Integrable a positive ∧ (∫ t, a t ∂positive) = 4 := by
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt primitiveA (a t) t := primitive_a
  have hp : ∀ t ∈ Ioi (0:ℝ), 0 ≤ a t := by
    intro t ht
    change 0 < t at ht
    unfold a
    positivity
  have h := reciprocal_limit 1
  have hl : Tendsto primitiveA atTop (𝓝 0) := by
    unfold primitiveA
    simpa using (((h.pow 2).const_mul (-12)).add ((h.pow 3).const_mul 8))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl,?_⟩
  exact (integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl).trans (by norm_num [primitiveA])

theorem mass_b : Integrable b positive ∧ (∫ t, b t ∂positive) = 1 := by
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt primitiveB (b t) t := primitive_b
  have hp : ∀ t ∈ Ioi (0:ℝ), 0 ≤ b t := by
    intro t ht
    change 0 < t at ht
    have h := density_pos t
    unfold b
    positivity
  have h := reciprocal_limit 2
  have hl : Tendsto primitiveB atTop (𝓝 0) := by
    unfold primitiveB
    simpa using ((((h.pow 2).const_mul (-24)).add ((h.pow 3).const_mul 88)).sub
      ((h.pow 4).const_mul 96))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl,?_⟩
  exact (integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl).trans (by norm_num [primitiveB])

def translated (f : ℝ → ℝ) (t : ℝ) := (Ioi 0).indicator f (t + -1)

theorem shift {f : ℝ → ℝ} (h : Integrable f positive) :
    Integrable (translated f) positive ∧
      (∫ t, translated f t ∂positive) = ∫ t, f t ∂positive := by
  have hh : Integrable ((Ioi 0).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h
  have hi : Integrable (translated f) volume :=
    (measurePreserving_add_right volume (-1 : ℝ)).integrable_comp_of_integrable hh
  have he : (Ioi 0).indicator (translated f) = translated f := by
    funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht)]
    · rw [indicator_of_notMem (mt mem_Ioi.mp ht), translated,
        indicator_of_notMem (show t + -1 ∉ Ioi (0:ℝ) by rw [mem_Ioi]; linarith)]
  refine ⟨hi.integrableOn,?_⟩
  unfold positive
  rw [← integral_indicator measurableSet_Ioi,he,← integral_indicator measurableSet_Ioi]
  exact integral_add_right_eq_self ((Ioi 0).indicator f) (-1)

theorem tail_difference (t : ℝ) (ht : 1 < t) :
    a t - translated b t = 24*(t-1)*(7-t)/(1+t)^5 := by
  rw [translated,indicator_of_mem (show t + -1 ∈ Ioi (0:ℝ) by rw [mem_Ioi]; linarith)]
  unfold a b
  rw [show 2 + (t + -1) = 1+t by ring]
  have h : 0 < t := by linarith
  field_simp
  ring

theorem signed_mass :
    Integrable (fun t => a t - translated b t) positive ∧
    (∫ t, a t - translated b t ∂positive) = 3 := by
  obtain ⟨h,H⟩ := shift mass_b.1
  exact ⟨mass_a.1.sub h,by rw [integral_sub mass_a.1 h,mass_a.2,H,mass_b.2]; norm_num⟩

end UV.OutsideNormalization