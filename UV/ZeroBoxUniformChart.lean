import UV.ZeroBoxUniformAxes

/-! A measurable transverse polarization defined even on the exceptional axis. For a surjective linear spatial momentum map the discontinuities lie in a null hyperplane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

variable (b : Pol)

theorem project_measurable : Measurable (fun p => project p b) := by
  simp only [project,Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton]
  fun_prop

theorem steer_measurable : Measurable (steer b) := by
  apply Measurable.subtype_mk
  have k : (fun p => (steer b p).val) = fun p => if project p b ≠ 0
      then ‖project p b‖⁻¹ • project p b else (unit_perp b.val).choose.val := by
    ext p
    by_cases h : project p b ≠ 0 <;> simp [steer,h,polar]
  change Measurable (fun p => (steer b p).val)
  rw [k]
  have hm := project_measurable b
  exact Measurable.ite ((hm (measurableSet_singleton 0)).compl)
    (hm.norm.inv.smul hm) measurable_const

def shadow : Spatial →ₗ[ℝ] Spatial where
  toFun p := ⟪p,(unit_perp b.val).choose.val⟫ • (unit_perp b.val).choose.val
  map_add' p q := by rw [inner_add_left,add_smul]
  map_smul' c p := by rw [real_inner_smul_left,mul_smul,RingHom.id_apply]

theorem shadow_nonzero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X →ₗ[ℝ] Spatial} (ha : Function.Surjective A) : (shadow b).comp A ≠ 0 := by
  let u := (unit_perp b.val).choose
  obtain ⟨x,hx⟩ := ha u.val
  have h : ((shadow b).comp A) x = u.val := by
    rw [LinearMap.comp_apply,hx]
    change ⟪u.val,u.val⟫ • u.val = u.val
    rw [real_inner_self_eq_norm_sq,u.property,one_pow,one_smul]
  intro he
  have r := u.property
  rw [←h,he,LinearMap.zero_apply,norm_zero] at r
  exact zero_ne_one r

theorem chart_ae {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [(volume : Measure X).IsAddHaarMeasure] {A : X →ₗ[ℝ] Spatial}
    (ha : Function.Surjective A) :
    ∀ᵐ x : X, A x ≠ 0 ∧ ContinuousAt (fun z => steer b (A z)) x := by
  filter_upwards [affine_null ((shadow b).comp A) 0 (.inl (shadow_nonzero b ha))] with x hx
  have h : A x ≠ 0 := by
    intro he
    exact hx (by rw [LinearMap.comp_apply,he,map_zero])
  have k : project (A x) b ≠ 0 := by
    intro he
    apply hx
    rw [LinearMap.comp_apply]
    change ⟪A x,(unit_perp b.val).choose.val⟫ • (unit_perp b.val).choose.val = (0 : Spatial)
    rw [parallel_perp b he,zero_smul]
  exact ⟨h,(steer_cont h k).comp A.continuous_of_finiteDimensional.continuousAt⟩

end UV.BoxLimit.Uniform
