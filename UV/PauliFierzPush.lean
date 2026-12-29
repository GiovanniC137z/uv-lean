import UV.PauliFierzNoAtom

/-! The physical energy law of the vector A u. Weighting by t² before inverting the spectrum retains both unbounded moments. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)

def weight (t:↥(spectrum ℝ A)):NNReal:=⟨t.val^2,sq_nonneg _⟩
theorem weight_m : Measurable (weight (A:=A)) :=
  ((measurable_subtype_coe.pow_const (2:ℕ))).subtype_mk
def back (t:↥(spectrum ℝ A)) := t.val⁻¹
theorem back_m : Measurable (back (A:=A)):=measurable_subtype_coe.inv
def energyLaw : Measure ℝ := ((law a u).withDensity (fun t=>↑(weight t))).map back

theorem physical_integral (hd:DenseRange A) {f g:ℝ→ℝ} (m:Measurable f)
    (c:Continuous g) (h:∀ t:ℝ,t∈spectrum ℝ A→t≠0→t^2*f t⁻¹=g t):
    Integrable f (energyLaw a u) ∧
    (∫ E,f E ∂energyLaw a u)=⟪u,cfc g A u⟫.re:=by
  have q:(fun t=>weight t • (f ∘ back) t)=ᵐ[law a u] (fun t=>g t.val):=by
    filter_upwards [law_away a u hd] with t n
    exact h _ t.property n
  have k:Integrable (fun t=>g t.val) (law a u):=
    (c.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [energyLaw,integral_map back_m.aemeasurable m.aestronglyMeasurable,
    integrable_map_measure m.aestronglyMeasurable back_m.aemeasurable,
    integrable_withDensity_iff_integrable_smul weight_m,
    integral_withDensity_eq_integral_smul weight_m]
  exact ⟨k.congr q.symm,(integral_congr_ae q).trans (int_law a u c.continuousOn)⟩

theorem above [Nontrivial X] {b:ℝ} (hb:0<b) (p:A.IsPositive) (h:‖A‖≤b⁻¹):
    ∀ᵐ E ∂energyLaw a u,b≤E:=by
  rw [energyLaw,ae_map_iff back_m.aemeasurable measurableSet_Ici,
    ae_withDensity_iff weight_m.coe_nnreal_ennreal]
  refine .of_forall fun t n=>?_ 
  have z:t.val≠0:=by
    intro e
    exact n (by rw [ENNReal.coe_eq_zero];ext;simp [weight,e])
  have r:0<t.val:=lt_of_le_of_ne (spectrum_nonneg_of_nonneg
    ((nonneg_iff_isPositive _).mpr p) t.property) z.symm
  exact (le_inv_comm₀ hb r).mpr ((le_abs_self t.val).trans ((spectrum.norm_le_norm_of_mem t.property).trans h))

end UV.PauliFierz.Spectral
