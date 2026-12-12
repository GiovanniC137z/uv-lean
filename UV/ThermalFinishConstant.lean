import UV.ThermalFinishElectric

/-! Identification of the constant vacuum coefficient. At zero charge
every field disappears from the determinant, including the auxiliary
primitive. The remaining determinant is still averaged over the same
depth probability law. -/
noncomputable section
open MeasureTheory

namespace UV.SectorPlane.Instantaneous

private theorem unchanged (o : Bool)
    (A B : TwoBandPoint → Spatial →L[ℝ] ℝ) (P Q : TwoBandPoint → ℝ)
    (m g σ L₁ L₂ L₃ : ℝ) (x y : TwoBandPoint) :
    edge o A P m 0 g σ L₁ L₂ L₃ x y = edge o B Q m 0 g σ L₁ L₂ L₃ x y := by
  simp [edge,phase,twoBandSlabHopKernel,twoBandDirectedSlabHop,twoBandPeriodizedHop,
    twoBandWindingHop,twoBandSpatialWilson]

private theorem zero_cycle (T : ℝ)
    {A B : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable A) (hB : Measurable B)
    {P Q : TwoBandPoint → ℝ} (hP : Measurable P) (hQ : Measurable Q)
    {m : ℝ} (hm : 0 ≤ m) (g : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (h : ℝ → ℝ) (hh : Measurable h) (hs : ∀ t, |h t| ≤ 1) (n : ℕ) :
    switchedSlabCycle T hA hP hm 0 g hσ h₁ h₂ h₃ h hh hs n =
      switchedSlabCycle T hB hQ hm 0 g hσ h₁ h₂ h₃ h hh hs n := by
  unfold switchedSlabCycle
  rw [SlabKernel.closed_cycle_vertex_integral,SlabKernel.closed_cycle_vertex_integral]
  apply integral_congr_ae (ae_of_all _ fun v => ?_)
  apply Finset.prod_congr rfl
  intro i _
  unfold SlabKernel.cycleSlot
  split_ifs <;> simp only [switchSlabInput,block] <;>
    exact congrArg _ (unchanged _ A B P Q _ _ _ _ _ _ _ _)

namespace ElectricLaw

variable {δ : Fin 3 → ℝ} {d κ m g c : ℝ} {hd : 0 < d} {hδ : ∀ i, d ≤ δ i}
    (W : ElectricLaw hd hδ (density_pos hd hδ).le)
    (T : ℝ) (hκ : 0 < κ) (hg : |g| < m) (P : Profile)

theorem det_zero_background (r : Depth) (z z' : Sample) :
    W.det T hκ hg 0 P.time P.time_meas P.time_bound (r,z) =
      W.det T hκ hg 0 P.time P.time_meas P.time_bound (r,z') := by
  unfold det switchedSlabLog
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  apply tsum_congr
  intro n
  exact congrArg (fun a : ℂ => a/(n+1)) (zero_cycle T (W.A_at (r,z)) (W.A_at (r,z'))
    (W.P_at (r,z)) (W.P_at (r,z')) _ _ _ _ _ _ _ _ _ n)

theorem normalization_complex (μ : Measure Depth) (q : ℝ) :
    (∫ u, W.det T hκ hg q P.time P.time_meas P.time_bound u ∂μ.prod W.ν) =
      (W.normalization T hκ hg P μ q:ℂ) := by
  unfold normalization
  rw [←integral_complex_ofReal]
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  have he := (switched_slab_positive T (W.A_at u) (W.P_at u) hg q
    (Real.sqrt_pos.mpr (mul_pos hκ u.1.2.1)) (periods_pos hd hδ 0) (periods_pos hd hδ 1)
    (periods_pos hd hδ 2) P.time P.time_meas P.time_bound (W.A_periodic u)).1
  unfold det
  rw [he,Complex.ofReal_re]

theorem normalization_zero (μ : Measure Depth) [IsProbabilityMeasure μ] (hc : 0<c)
    (hmom : Integrable (fun r : Depth => Real.exp (c/(r:ℝ)^3)) μ) (z : Sample) :
    W.normalization T hκ hg P μ 0 =
      ∫ r, (W.det T hκ hg 0 P.time P.time_meas P.time_bound (r,z)).re ∂μ := by
  have hi : Integrable (fun u => (W.det T hκ hg 0 P.time P.time_meas P.time_bound u).re) (μ.prod W.ν) :=
    (W.depth_average T hκ hg 0 P.time P.time_meas P.time_bound μ hc hmom 0).2.1.re
  unfold normalization
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with r
  simp only [W.det_zero_background T hκ hg P r _ z,integral_const,Measure.real,
    measure_univ,ENNReal.toReal_one,one_smul]

end ElectricLaw
end UV.SectorPlane.Instantaneous
