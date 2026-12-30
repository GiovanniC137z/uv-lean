import UV.AxialGreenGram

/-! Trace in every complete real radial basis, by Parseval and positive integration. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

theorem parseval {ι : Type*} (B : HilbertBasis ι ℝ RealRadialL2) (f : RealRadialL2) :
    (∑' i, ENNReal.ofReal (⟪f,B i⟫_ℝ * ⟪f,B i⟫_ℝ)) = ENNReal.ofReal (‖f‖^2) := by
  have h := B.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  simp only [real_inner_comm f _] at h
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_self_nonneg _) h.summable,h.tsum_eq]

theorem norm_int (d v : ℝ) :
    ENNReal.ofReal (‖column d v‖^2)=∫⁻ r, ENNReal.ofReal (phi d v r * phi d v r) ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,
    ofReal_integral_eq_lintegral_ofReal (L2.integrable_inner (𝕜:=ℝ) _ _)]
  · apply lintegral_congr_ae
    filter_upwards [column_coe d v] with r hr
    rw [hr]
    rfl
  exact .of_forall fun _ => inner_self_nonneg

def bill (d : ℝ) := ∫⁻ r,ENNReal.ofReal (K d r r) ∂μ

theorem bill_eq (d : ℝ) :
    (∫⁻ v, ENNReal.ofReal (‖column d v‖^2)) = bill d := by
  simp_rw [norm_int]
  have h : Measurable (Function.uncurry (fun v r => ENNReal.ofReal (phi d v r*phi d v r))) :=
    ((phi_meas d measurable_fst measurable_snd).mul (phi_meas d measurable_fst measurable_snd)).ennreal_ofReal
  rw [lintegral_lintegral_swap h.aemeasurable,bill]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [←gram d hr hr, ofReal_integral_eq_lintegral_ofReal (gram_int d r r)
    (.of_forall fun v => mul_self_nonneg _)]

theorem bill_basis (d : ℝ) {ι : Type*} [Countable ι] (B : HilbertBasis ι ℝ RealRadialL2) :
    (∑' i,ENNReal.ofReal ⟪B i,shiftedGreen d (B i)⟫_ℝ) = bill d := by
  have hi (i) := pair_integrable d (B i) (B i)
  have he (i) : ENNReal.ofReal ⟪B i,shiftedGreen d (B i)⟫_ℝ =
      ∫⁻ v,ENNReal.ofReal (⟪column d v,B i⟫_ℝ * ⟪column d v,B i⟫_ℝ) := by
    rw [green_pair]
    exact ofReal_integral_eq_lintegral_ofReal (hi i) (.of_forall fun _ => mul_self_nonneg _)
  simp_rw [he]
  rw [←lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal)]
  simp_rw [parseval B]
  exact bill_eq d

end UV.AxialGreen
