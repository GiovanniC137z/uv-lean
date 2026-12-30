import UV.DurationBoxMass

/-! A uniform floor in every sufficiently small cube below or at the
critical exponent. Finiteness would force these masses to zero. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace UV.DurationCorner

variable {n : ℕ}

theorem mass_floor {β : Fin (n+1) → ℝ} (hβ : ∀ i,0<β i)
    {b d : ℝ} (hb : ∑ i,β i ≤ b) (hd : d∈Ioc (0:ℝ) 1) :
    ENNReal.ofReal (((n:ℝ)+1)^(-b)/(∏ i,β i)) ≤ ∫⁻ u in box n d,model β b u := by
  have hp := Finset.sum_pos (fun i _ => hβ i) Finset.univ_nonempty
  have hb' := hp.trans_le hb
  have hd0 := hd.1
  have hprod := Finset.prod_pos (s:=Finset.univ) fun i _ => hβ i
  calc
    _ ≤ ENNReal.ofReal ((((n:ℝ)+1)*d)^(-b)) * ∫⁻ u in box n d,power β u := by
      rw [power_mass hd0 hβ,←ENNReal.ofReal_mul (by positivity),
        mul_rpow (by positivity : 0≤(n:ℝ)+1) hd0.le, ←mul_div_assoc,
        mul_assoc,←rpow_add hd0]
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd.2 (by linarith))) hprod.le
    _ ≤ _ := by
      rw [←lintegral_const_mul _ (power_meas β)]
      apply setLIntegral_mono' (box_meas _ _)
      intro u hu
      have hx := Finset.sum_pos (fun i _ => (mem_box.mp hu i).1) Finset.univ_nonempty
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos hx
        (duration_bound hu) (neg_nonpos.mpr hb'.le))) le_rfl

theorem shrink_to_zero {d : ℝ} (hd : 0<d) {g : (Fin (n+1) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) (hf : (∫⁻ u in box n d,g u) < ⊤) :
    Tendsto (fun k : ℕ => ∫⁻ u in box n (1/((k:ℝ)+1)),g u) atTop (𝓝 0) := by
  let B (k : ℕ) := box n (1/((k:ℝ)+1))
  let F (k : ℕ) := (B k).indicator g
  have he : ∀ u, Tendsto (fun k => F k u) atTop (𝓝 0) := by
    intro u
    apply tendsto_const_nhds.congr'
    by_cases h : 0<u 0
    · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const h] with k hk
      exact (indicator_of_notMem (show u∉B k from fun huu =>
        hk.not_ge (mem_box.mp huu 0).2.le) g).symm
    exact .of_forall fun k => (indicator_of_notMem
      (show u∉B k from fun huu => h (mem_box.mp huu 0).1) g).symm
  have h := tendsto_lintegral_of_dominated_convergence (μ:=volume.restrict (box n d))
    (F:=F) (f:=fun _ => 0) g (fun _ => hg.indicator (box_meas _ _))
    (fun _ => .of_forall fun _ => indicator_le_self _ _ _) hf.ne (.of_forall he)
  rw [lintegral_zero] at h
  apply h.congr'
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd] with k hk
  dsimp [F,B]
  rw [lintegral_indicator (box_meas _ _),Measure.restrict_restrict_of_subset (box_mono hk.le)]

theorem model_necessary {β : Fin (n+1) → ℝ} (hβ : ∀ i,0<β i)
    {b d : ℝ} (hd : 0<d) (hf : (∫⁻ u in box n d,model β b u)<⊤) :
    b < ∑ i,β i := by
  by_contra! hu
  have he := shrink_to_zero hd (model_meas β b) hf
  have h : 0 < ENNReal.ofReal (((n:ℝ)+1)^(-b)/(∏ i,β i)) :=
    ENNReal.ofReal_pos.mpr (div_pos (by positivity) (Finset.prod_pos fun i _ => hβ i))
  obtain ⟨k,hk⟩ := (he.eventually_lt_const h).exists
  exact hk.not_ge (mass_floor hβ hu ⟨by positivity,one_div_le_one_div_of_le
    (by norm_num : (0:ℝ)<1) (by simp) |>.trans (by norm_num)⟩)

end UV.DurationCorner
