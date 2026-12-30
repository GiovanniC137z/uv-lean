import UV.AngularMarkedPath

/-! Integrate out every radial position except one insertion, including
the singleton path and arbitrary positive, unequal durations. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {ι : Type*} (d : RadialHeatData ι) {n : ℕ}

def cycle (u z : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  ∏ i, heat d (u i) (z i) (z (i+1))

theorem cycle_meas (u : Fin (n+1) → ℝ) : Measurable (cycle d u) :=
  Finset.measurable_prod _ fun i _ =>
    heat_meas₂ _ _ (measurable_pi_apply i) (measurable_pi_apply (i+1))

theorem cycle_prepend (u : Fin (n+1) → ℝ) (x : ℝ) (z : Fin n → ℝ) :
    cycle d u (prepend x z) = path d u x x z := by
  unfold cycle path
  apply Finset.prod_congr rfl
  intro i _
  rw [(loop_step x z i).1,(loop_step x z i).2]

theorem close_pair {v w : ℝ} (hv : 0<v) (hw : 0<w)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ z,f z*(heat d v x z*heat d w z x) ∂μ ∂μ) =
      ∫⁻ z,f z*heat d (v+w) z z ∂μ := by
  have h : Measurable (Function.uncurry (fun x z => f z*(heat d v x z*heat d w z x))) :=
    pair_meas d v w f hf measurable_fst measurable_fst measurable_snd
  rw [lintegral_lintegral_swap h.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_interval] with z hz
  simp_rw [mul_comm (heat d v _ z)]
  have H : Measurable (fun x => heat d w z x*heat d v x z) :=
    (heat_meas₂ d w measurable_const measurable_id).mul
      (heat_meas₂ d v measurable_id measurable_const)
  rw [lintegral_const_mul _ H,convolution d hw hv hz hz,add_comm w v]

theorem cycle_integral (u : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (i : Fin (n+1)) :
    (∫⁻ z, f (z i)*cycle d u z ∂cube (n+1)) = ∫⁻ z,f z*heat d (∑ a,u a) z z ∂μ := by
  rw [prepend_integral (fun z => f (z i)*cycle d u z)
      ((hf.comp (measurable_pi_apply i)).mul (cycle_meas d u))]
  simp_rw [cycle_prepend]
  refine Fin.cases ?_ (fun j => ?_) i
  · apply lintegral_congr_ae
    filter_upwards [ae_interval] with a ha
    have h0 (z : Fin n → ℝ) : prepend a z 0 = a := Fin.cons_zero _ _
    simp only [h0]
    rw [lintegral_const_mul _ (path_meas d u a a),path_integral d u hu ha ha]
  obtain ⟨v,w,hv,hw,hvw,H⟩ := interior_cut d u hu j
  rw [←hvw,←close_pair d hv hw f hf]
  apply lintegral_congr_ae
  filter_upwards [ae_interval] with a ha
  have h1 (z : Fin n → ℝ) : prepend a z j.succ = z j := Fin.cons_succ _ _ _
  simp only [h1]
  exact H f hf a ha a ha

end UV.AngularWord
