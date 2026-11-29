import UV.ContinueOrderedHopJointFourier
import UV.ContinueFourierHoppingOpen
import Mathlib.MeasureTheory.Integral.Pi

/-! Fourier transformation of open charged paths. One Fourier phase tests
the total free endpoint displacement. There is no charged-loop closure,
including for a single marked onsite interval with zero spatial hops. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace UV.SectorPlane

def HoppingFourierOpen.positionWord {n : ℕ} (L : HoppingFourierOpen n) (g σ : ℝ)
    (p : (Fin (n+1) → ℝ) × (Fin n → Spatial)) : ℂ :=
  (g:ℂ)^n * ((orderedHopWave L.entering.1 (∑ j, p.1 j) * ∏ j, (L.time j).positionDensity (p.1 j)) *
    (orderedHopWave L.entering.2 (∑ j, p.2 j) * ∏ j, (L.space j).positionDensity σ (p.2 j)))

private theorem open_wave_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (k : V) (v : Fin n → V) : orderedHopWave k (∑ j, v j) = ∏ j, orderedHopWave k (v j) := by
  simp [orderedHopWave,sum_inner,Finset.sum_mul,Complex.exp_sum]

/-- Each position-space term containing arbitrary straight-link or scalar
marks transforms to the routed open-line multiplier used in the mixed
graph estimate. All unbounded displacements are absolutely integrated. -/
theorem HoppingFourierOpen.position_transform {n : ℕ} (L : HoppingFourierOpen n) {σ : ℝ} (hσ : 0 < σ)
    (g : ℝ) (hm : ∀ j, (L.time j).signedMass ≠ 0) :
    Integrable (L.positionWord g σ) ∧ (∫ p, L.positionWord g σ p) = L.word g σ := by
  let T (j : Fin (n+1)) (s : ℝ) := orderedHopWave L.entering.1 s * (L.time j).positionDensity s
  let S (j : Fin n) (z : Spatial) := orderedHopWave L.entering.2 z * (L.space j).positionDensity σ z
  have waveI {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasureSpace V] [BorelSpace V]
      (k : V) {f : V → ℂ} (hI : Integrable f) : Integrable (fun z => orderedHopWave k z * f z) := by
    apply hI.bdd_mul' (by unfold orderedHopWave; fun_prop)
    exact ae_of_all _ fun z => (orderedHop_wave_norm k z).le
  have hiT (j) : Integrable (T j) := waveI _ ((L.time j).position_integrable (hm j))
  have hiS (j) : Integrable (S j) := waveI _ (twoBand_fourier_link_kernel_integrable 1 hσ _ _ _ 0)
  have hF (p : (Fin (n+1) → ℝ) × (Fin n → Spatial)) : L.positionWord g σ p =
      (g:ℂ)^n*((∏ j, T j (p.1 j))*(∏ j, S j (p.2 j))) := by
    simp [HoppingFourierOpen.positionWord,open_wave_sum,T,S,Finset.prod_mul_distrib]
  have hT (j) : (∫ s, T j s) = (L.time j).value L.entering.1 := (L.time j).position_transform (hm j) _
  have hS (j) : (∫ z, S j z) = ((L.space j).value σ L.entering.2:ℂ) :=
    orderedHop_spatial_symbol 1 hσ _ _ _ _
  refine ⟨?_,?_⟩
  · simp_rw [show L.positionWord g σ = _ from funext hF]
    exact ((Integrable.fintype_prod hiT).mul_prod (Integrable.fintype_prod hiS)).const_mul _
  · simp_rw [hF]
    rw [integral_const_mul,Measure.volume_eq_prod,
      integral_prod_mul (fun v : Fin (n+1) → ℝ => ∏ j, T j (v j)) (fun v : Fin n → Spatial => ∏ j, S j (v j)),
      integral_fintype_prod_volume_eq_prod,integral_fintype_prod_volume_eq_prod]
    simp only [hT,hS,HoppingFourierOpen.word,Complex.ofReal_prod]

end UV.SectorPlane
