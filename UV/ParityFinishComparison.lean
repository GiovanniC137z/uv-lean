import UV.ParityFinishDirac

/-! The common exterior shell weight may vanish on a null set of
physical energies. Compare the dispersion integrals first and transfer
the estimate to the original proper-time endpoint with a uniform error. -/
noncomputable section
open Set Real Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace UV.ParityFinish
variable {b : ℝ → ℝ} {m S N X ε R : ℝ} {r : ℕ}

theorem dispersion_int (hb : Measurable b) (hN : ∀ v, |b v| ≤ N)
    (he : 0 < ε) (hX : 0 < X) :
    IntegrableOn (fun S => parityPhaseCut b S * parityCutWeight ε X S) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr he) 0).const_mul (N*X⁻¹)
  have hw : Measurable (parityCutWeight ε X) := by unfold parityCutWeight; fun_prop
  apply hi.mono' ((parity_phase_cut_measurable hb).mul hw).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with S hS
  obtain ⟨h₁,h₂⟩ := parity_cut_weight_le_exp he.le hX hS.le
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg h₁]
  exact (mul_le_mul (parity_phase_cut_bound hN S) h₂ h₁
    ((abs_nonneg _).trans (hN 0))).trans_eq (by ring)

theorem step_abs (m v : ℝ) : |step m v| ≤ 1 := by
  rw [abs_of_nonneg (step_bounds m v).1]
  exact (step_bounds m v).2

def Includes (b : ℝ → ℝ) (m : ℝ) (r : ℕ) : Prop :=
  ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)), (r:ℝ)*parityPhaseCut (step m) S ≤ parityPhaseCut b S

theorem dispersion_comparison (hb : Measurable b) (hN : ∀ v, |b v| ≤ N)
    (he : 0 < ε) (hX : 0 < X) (h : Includes b m r) :
    (r:ℝ)*parityDispersionCutoff (step m) ε X ≤ parityDispersionCutoff b ε X := by
  unfold parityDispersionCutoff
  rw [← integral_const_mul]
  apply integral_mono_ae ((dispersion_int (step_measurable m) (step_abs m) he hX).const_mul _)
    (dispersion_int hb hN he hX)
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with S hs hS
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (parity_cut_weight_le_exp he.le hX hS.le).1

theorem log_lower (hb : Measurable b) (hN : ∀ v, |b v| ≤ N)
    (hm : 0 < m) (hX : 0 < X) (h : Includes b m r) (hR : 4*m^2 ≤ R) :
    (r:ℝ)/(12*π^2) * log (R/(4*m^2)) -
      ((r:ℝ)/(12*π^2) * ((4*m^2+X)/(4*m^2)+1) + N/(2*π^2)) ≤
    (∫ t in Ioi R⁻¹, parityHeatPolarization b X t)/(2*π^2) := by
  have ha : 0 < 4*m^2 := by positivity
  have he := inv_pos.mpr (ha.trans_le hR)
  have hh := parity_dispersion_log (step_measurable m) (step_abs m) ha hX
    (show (0:ℝ) ≤ 1/6 by norm_num) hR
    (fun S hS => by rw [step_cut _ hS]; exact div_nonneg (openingWeight_nonneg _) (by norm_num))
    (fun S hS => by rw [step_cut _ (ha.trans_le hS)]; exact le_of_eq (by ring))
  have h₁ := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r)).trans
    (dispersion_comparison hb hN he hX h)
  have h₂ := (abs_le.mp (parity_phase_cutoff_comparison hb hN he hX)).1
  rw [(heat_cutoff hb hN hX he).2]
  have hp : 0 < 2*π^2 := by positivity
  calc
    _ = ((r:ℝ)*(1/6*(log (R/(4*m^2))-((4*m^2+X)/(4*m^2)+1)))-N)/(2*π^2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [h₁,h₂]) hp.le

theorem diverges (hb : Measurable b) (hN : ∀ v, |b v| ≤ N)
    (hm : 0 < m) (hX : 0 < X) (hr : 1 ≤ r) (h : Includes b m r) :
    Tendsto (fun ε => (∫ t in Ioi ε, parityHeatPolarization b X t)/(2*π^2)) (𝓝[>] 0) atTop := by
  have ha : 0 < 4*m^2 := by positivity
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog : Tendsto (fun R : ℝ => log (R/(4*m^2))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const ha)
  let C := (r:ℝ)/(12*π^2) * ((4*m^2+X)/(4*m^2)+1) + N/(2*π^2)
  have hlow := tendsto_atTop_add_const_right atTop (-C)
    (hlog.const_mul_atTop (by positivity : 0 < (r:ℝ)/(12*π^2)))
  have hR : Tendsto (fun R : ℝ => (∫ t in Ioi R⁻¹, parityHeatPolarization b X t)/(2*π^2))
      atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hlow
    filter_upwards [eventually_ge_atTop (4*m^2)] with R hR
    simpa only [sub_eq_add_neg] using log_lower hb hN hm hX h hR
  simpa only [Function.comp_def,inv_inv] using hR.comp tendsto_inv_nhdsGT_zero

end UV.ParityFinish
