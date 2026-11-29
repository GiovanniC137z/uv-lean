import UV.ContinueTwoBandFourierCellMass
import UV.ContinueTwoBandGradedLattice
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Uniform lattice bounds for all Schwartz hopping symbols and their actual
spatial derivatives. The shifts range over the continuous spatial plane, and
the rectangular reciprocal lattice runs over all integer triples. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped SchwartzMap ENNReal

namespace UV.SectorPlane

private theorem graded_cell_volume {L₁ L₂ L₃ : ℝ} (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃) :
    0 < volume.real (twoBandTorusCell L₁ L₂ L₃) ∧ volume (twoBandTorusCell L₁ L₂ L₃) ≠ ⊤ := by
  let C := twoBandTorusCell L₁ L₂ L₃
  have hsub : C ⊆ Metric.closedBall (0:Spatial) (L₁+L₂+L₃) := fun x hx => by
    simpa using twoBand_torus_cell_norm hx
  have hfin : (volume : Measure Spatial) C < ⊤ := (measure_mono hsub).trans_lt (isCompact_closedBall (0:Spatial) _).measure_lt_top
  let U := {x : Spatial | x 0 ∈ Ioo 0 L₁ ∧ x 1 ∈ Ioo 0 L₂ ∧ x 2 ∈ Ioo 0 L₃}
  have hO (i : Fin 3) (L : ℝ) : IsOpen {x : Spatial | x i ∈ Ioo 0 L} :=
    isOpen_Ioo.preimage ((EuclideanSpace.projₗ i (𝕜 := ℝ)).continuous_of_finiteDimensional)
  have hu : IsOpen U := (hO 0 L₁).inter ((hO 1 L₂).inter (hO 2 L₃))
  have hmem : U.Nonempty := by
    refine ⟨WithLp.toLp 2 ![L₁/2,L₂/2,L₃/2],?_⟩
    exact ⟨⟨half_pos h₁,half_lt_self h₁⟩,⟨half_pos h₂,half_lt_self h₂⟩,⟨half_pos h₃,half_lt_self h₃⟩⟩
  have ht : U ⊆ C := fun x h => ⟨⟨h.1.1.le,h.1.2⟩,⟨h.2.1.1.le,h.2.1.2⟩,⟨h.2.2.1.le,h.2.2.2⟩⟩
  exact ⟨ENNReal.toReal_pos (hu.measure_pos volume hmem |>.trans_le (measure_mono ht)).ne' hfin.ne,hfin.ne⟩

def gradedSamplingWeight (p : Spatial) : ℝ := ((1+‖p‖)^5)⁻¹

private theorem sample_integrable : Integrable gradedSamplingWeight := by
  have hd : (Module.finrank ℝ Spatial : ℝ) < 5 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  apply (integrable_one_add_norm (μ := volume) hd).congr
  filter_upwards with x
  rw [gradedSamplingWeight,Real.rpow_neg (by positivity),Real.rpow_ofNat]

theorem graded_lattice_weights {L₁ L₂ L₃ : ℝ} (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : Spatial,
      Summable (fun k => gradedSamplingWeight (repairTorusMomentum L₁ L₂ L₃ k+s)) ∧
      (∑' k, gradedSamplingWeight (repairTorusMomentum L₁ L₂ L₃ k+s)) ≤ B := by
  let C := twoBandTorusCell L₁ L₂ L₃
  let P := repairTorusMomentum L₁ L₂ L₃
  let A := (1+(L₁+L₂+L₃))^5
  have hA : 0 ≤ A := by unfold A; positivity
  have hC := graded_cell_volume h₁ h₂ h₃
  have hn (x : Spatial) : 0 ≤ gradedSamplingWeight x := by unfold gradedSamplingWeight; positivity
  let K := A/(volume.real C)
  have hK : 0 ≤ K := div_nonneg hA hC.1.le
  refine ⟨K*(∫ x, gradedSamplingWeight x),mul_nonneg hK (integral_nonneg hn),fun s => ?_⟩
  let F := fun x => gradedSamplingWeight (x+s)
  have hi : Integrable F := (measurePreserving_add_right (volume : Measure Spatial) s).integrable_comp_of_integrable sample_integrable
  have ht := (twoBand_torus_cell_integrals_hasSum h₁ h₂ h₃ hi).mul_left K
  have hle (k : ℤ × ℤ × ℤ) : F (P k) ≤ K * ∫ x in C, F (x+P k) := by
    have hc (x : Spatial) (hx : x ∈ C) : F (P k) ≤ A*F (x+P k) := by
      have hdist : 1+‖x+P k+s‖ ≤ (1+(L₁+L₂+L₃))*(1+‖P k+s‖) := by
        rw [add_assoc]
        nlinarith [norm_add_le x (P k+s),twoBand_torus_cell_norm hx,
          mul_nonneg (by positivity : 0 ≤ L₁+L₂+L₃) (norm_nonneg (P k+s))]
      unfold F A gradedSamplingWeight
      rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_eq_div,div_le_iff₀ (by positivity),←mul_pow]
      exact pow_le_pow_left₀ (by positivity) hdist 5
    have hInt := setIntegral_mono_on (integrableOn_const hC.2) (((measurePreserving_add_right
      (volume : Measure Spatial) (P k)).integrable_comp_of_integrable hi).const_mul A).integrableOn
      (twoBand_torus_cell_measurable L₁ L₂ L₃) hc
    rw [setIntegral_const,smul_eq_mul,integral_const_mul] at hInt
    change F (P k) ≤ A/(volume.real C) * ∫ x in C, F (x+P k)
    rw [div_mul_eq_mul_div,le_div_iff₀ hC.1,mul_comm (F (P k))]
    exact hInt
  have hs := ht.summable.of_nonneg_of_le (fun k => hn (P k+s)) hle
  refine ⟨hs,(hs.tsum_le_tsum hle ht.summable).trans_eq ?_⟩
  rw [ht.tsum_eq]
  exact congrArg (K*·) (integral_add_right_eq_self gradedSamplingWeight s)

/-- Uniform absolute lattice sum of derivatives, at arbitrary affine shifts,
for any fixed Schwartz symbol, including finite matrices with the operator norm. -/
theorem graded_schwartz_lattice_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ L₃ : ℝ} (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃) (f : 𝓢(Spatial,E)) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : Spatial, let G := fun k => ‖iteratedFDeriv ℝ d f (repairTorusMomentum L₁ L₂ L₃ k+s)‖
      Summable G ∧ (∑' k, G k) ≤ B := by
  let K : ℝ := 2^5*(Finset.Iic (5,d)).sup (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hD (x : Spatial) : (1+‖x‖)^5*‖iteratedFDeriv ℝ d f x‖ ≤ K :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5,d)) (le_refl 5) (le_refl d) f x
  have hK : 0 ≤ K := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hD 0)
  have hle (x : Spatial) : ‖iteratedFDeriv ℝ d f x‖ ≤ K*gradedSamplingWeight x := by
    unfold gradedSamplingWeight
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact hD x
  obtain ⟨B,hB,hbound⟩ := graded_lattice_weights h₁ h₂ h₃
  refine ⟨K*B,mul_nonneg hK hB,fun s => ?_⟩
  have hh := (hbound s).1.mul_left K
  have hs := hh.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hle (repairTorusMomentum L₁ L₂ L₃ k+s))
  refine ⟨hs,(hs.tsum_le_tsum (fun k => hle _) hh).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hbound s).2 hK

end UV.SectorPlane
