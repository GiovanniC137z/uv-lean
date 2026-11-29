import UV.ContinueTwoBandGradedFourier
import UV.ContinueTwoBandFourierLink

/-! Actual polarized Wilson exponential variations of an inverse
Schwartz hopping kernel. All affine shifts and straight path fractions
are retained, and the exchange is justified by absolute integration
on the spatial displacement times the parameter cube. -/

noncomputable section
open MeasureTheory Set Complex
open scoped RealInnerProductSpace SchwartzMap

namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [SecondCountableTopology E]

def gradedFourierWilsonKernel (f : 𝓢(Spatial,E)) {d : ℕ} (u : Fin d → UnitVector Spatial)
    (b : Spatial) (q : Fin d → Spatial) (k z : Spatial) : E :=
  (twoBandDisplacementWave (k+b) z *
    twoBandLinkVariations (List.ofFn (fun j => twoBandLineMode (u j) (q j) z)) 0) • gradedDisplacementKernel f z

private def gradedMarkedFraction (f : 𝓢(Spatial,E)) {d : ℕ} (u : Fin d → UnitVector Spatial)
    (b : Spatial) (q : Fin d → Spatial) (k z : Spatial) (s : Fin d → ℝ) :=
  (twoBandDisplacementWave (k+(b+∑ j, s j • q j)) z*(∏ j, I*(⟪z,(u j).val⟫:ℂ))) • gradedDisplacementKernel f z

private theorem graded_wave_add (k l z : Spatial) : twoBandDisplacementWave (k+l) z =
    twoBandDisplacementWave k z * twoBandDisplacementWave l z := by
  simp [twoBandDisplacementWave,inner_add_right,add_mul,Complex.exp_add]

private theorem graded_wave_sum {κ : Type*} (S : Finset κ) (q : κ → Spatial) (z : Spatial) :
    twoBandDisplacementWave (∑ j ∈ S,q j) z = ∏ j ∈ S,twoBandDisplacementWave (q j) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [twoBandDisplacementWave]
  | insert i S hi ih => simp [hi,graded_wave_add,ih]

omit [SecondCountableTopology E] in
private theorem graded_fourier_mark_fractions (f : 𝓢(Spatial,E)) {d : ℕ} (u : Fin d → UnitVector Spatial)
    (b : Spatial) (q : Fin d → Spatial) (k z : Spatial) :
    gradedFourierWilsonKernel f u b q k z = ∫ s, gradedMarkedFraction f u b q k z s ∂twoBandPathFractions d := by
  let A := fun (j : Fin d) (s : ℝ) => I*(⟪z,(u j).val⟫:ℂ)*twoBandDisplacementWave (q j) (s • z)
  have hA (j : Fin d) : twoBandLineMode (u j) (q j) z = ∫ s in Icc 0 1,A j s := rfl
  rw [gradedFourierWilsonKernel,twoBand_link_variations_eval,Complex.exp_zero,mul_one,List.prod_ofFn]
  simp_rw [hA]
  rw [←integral_fintype_prod_eq_prod,←integral_const_mul,←integral_smul_const]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  dsimp only [gradedMarkedFraction]
  rw [←add_assoc,graded_wave_add (k+b),graded_wave_sum]
  have hsym (j : Fin d) : twoBandDisplacementWave (q j) (s j • z) = twoBandDisplacementWave (s j • q j) z := by
    simp [twoBandDisplacementWave,real_inner_smul_left,real_inner_smul_right]
  simp only [A,Finset.prod_mul_distrib,hsym]
  congr 1
  ring

private theorem graded_mark_fraction_integrable (f : 𝓢(Spatial,E)) {d : ℕ} (u : Fin d → UnitVector Spatial)
    (b : Spatial) (q : Fin d → Spatial) (k : Spatial) :
    Integrable (fun p : Spatial × (Fin d → ℝ) => gradedMarkedFraction f u b q k p.1 p.2) (volume.prod (twoBandPathFractions d)) := by
  let K := gradedDisplacementKernel f
  have hc : Continuous K := K.continuous
  have h := (K.integrable_pow_mul volume d).comp_fst (twoBandPathFractions d)
  apply h.mono'
  · apply Continuous.aestronglyMeasurable
    unfold gradedMarkedFraction twoBandDisplacementWave
    fun_prop
  apply ae_of_all
  intro p
  dsimp only [gradedMarkedFraction]
  rw [norm_smul,norm_mul,twoBand_displacement_wave_norm,one_mul,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ : Fin d, ‖p.1‖ := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_)
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      simpa only [(u j).property,mul_one] using abs_real_inner_le_norm p.1 (u j).val
    _ = _ := by simp

/-- For every Schwartz symbol, the actual finite mixed variation of its
straight Wilson link has an integrable Fourier kernel. Its exact integral
is the averaged polarized derivative used in the torus trace estimates. -/
theorem graded_fourier_wilson_contact (f : 𝓢(Spatial,E)) {d : ℕ} (u : Fin d → UnitVector Spatial)
    (b : Spatial) (q : Fin d → Spatial) (k : Spatial) :
    Integrable (gradedFourierWilsonKernel f u b q k) ∧
      (∫ z, gradedFourierWilsonKernel f u b q k z)=gradedWilsonMark f u b q k := by
  let F := gradedMarkedFraction f u b q k
  have h := graded_mark_fraction_integrable f u b q k
  refine ⟨h.integral_prod_left.congr (ae_of_all _ (fun z => (graded_fourier_mark_fractions f u b q k z).symm)),?_⟩
  simp_rw [graded_fourier_mark_fractions f u b q k]
  rw [integral_integral_swap (f := F) h]
  unfold F gradedMarkedFraction gradedWilsonMark
  simp_rw [graded_displacement_moments f u]

end UV.SectorPlane
