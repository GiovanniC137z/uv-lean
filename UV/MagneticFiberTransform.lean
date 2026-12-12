import UV.MagneticFiberSpeed

/-! Exact spectral identification of the series defining both measured
annihilation amplitudes. We expand *before* assigning the outgoing
momenta. This uses one countable set of normal wavefunctions and avoids
evaluating an L² equivalence class on a momentum-dependent diagonal. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real UV.SectorPlane
open scoped Topology NNReal

namespace UV.MagneticFiber
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def readout {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :=
  ∑' n, weight n s • normalMode hg n

theorem readout_sum {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun n => weight n s • normalMode hg n) (readout hg s) := by
  have hb : 0 ≤ budget := by unfold budget; positivity
  have hn (n : ℕ) : ‖normalMode hg n‖ ≤ budget := by
    refine (mode_norm hg n).trans (div_le_self hb (one_le_pow₀ ?_))
    simp
  have hw : Summable (fun n => weight n s) :=
    ((NormedSpace.expSeries_div_hasSum_exp ℝ s).mul_left (exp (-s))).summable
  refine Summable.hasSum ((hw.mul_right budget).of_norm_bounded fun n => ?_)
  rw [norm_smul,Real.norm_of_nonneg (weighted_decay n hs).1]
  exact mul_le_mul_of_nonneg_left (hn n) (weighted_decay n hs).1

theorem readout_ae {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂law, readout hg s x = exp (-s*(1+x^2)^(-γ)) := by
  let f := fun n => weight n s • normalMode hg n
  have hsum (n : ℕ) : ∀ᵐ x ∂law, (∑ j ∈ Finset.range n, f j) x =
      ∑ j ∈ Finset.range n, weight j s * mode γ j x := by
    induction n with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty] using
        (Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=law))
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      filter_upwards [ih,Lp.coeFn_add (∑ j ∈ Finset.range n, f j) (f n),
        Lp.coeFn_smul (weight n s) (normalMode hg n),(mode_mem hg n).coeFn_toLp] with x hx ha hb hc
      rw [ha,Pi.add_apply,hx]
      simp only [f,hb,Pi.smul_apply,smul_eq_mul,normalMode,hc]
  obtain ⟨k,hk,h⟩ := (tendstoInMeasure_of_tendsto_Lp (readout_sum hg hs).tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr hsum] with x hx ha
  apply tendsto_nhds_unique hx
  exact (((measured_series γ x s).tendsto_sum_nat).comp hk.tendsto_atTop).congr
    (fun n => (ha (k n)).symm)

namespace Preparation
variable (A : Preparation μ)

theorem spectral_series {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun n => weight n s • A.U (normalMode hg n)) (A.U (readout hg s)) := by
  simpa using (readout_sum hg hs).mapL A.U.toContinuousLinearMap

theorem bare_width (p : ℝ) (hp : 0 ≤ p) :
    (∫ x, readout A.gamma (A.L*p) x ∂law) = magneticWidthLaplace A.widths p := by
  rw [magneticWidthLaplace,widths,integral_map A.width_measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [readout_ae A.gamma (mul_nonneg A.positive.le hp)] with x hx
  exact hx.trans ((measured_series _ x _).unique (A.magnetic_series x p))

theorem heat_width (k k' : Spatial) :
    ∀ᵐ x ∂law, readout A.gamma2 (A.L^2*(‖k‖^2+‖k'‖^2)) x =
      exp (-(A.width x : ℝ)^2 * ‖k‖^2) * exp (-(A.width x : ℝ)^2 * ‖k'‖^2) := by
  filter_upwards [readout_ae A.gamma2 (by positivity : 0 ≤ A.L^2*(‖k‖^2+‖k'‖^2))] with x hx
  exact hx.trans ((measured_series _ x _).unique (A.pair_series x k k'))

private theorem of_components {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1) (f : ℕ → Y → F)
    {C W : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ W)
    (hf : ∀ n, Integrable (f n) ν ∧
      (∫ y, ‖f n y‖ ∂ν) ≤ C*((n:ℝ)+1)*‖A.U (normalMode hg n)‖ * W) :
    HasSum (fun n => ∫ y, f n y ∂ν) (∫ y, ∑' n, f n y ∂ν) := by
  apply hasSum_integral_of_summable_integral_norm (fun n => (hf n).1)
  have h := (mode_sum hg A.U (fun n => ∫ y, ‖f n y‖ ∂ν) hc hw (by
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hf n).2)).1
  exact h.of_norm

theorem photon_fibre_integral (P : Spatial) (w : Lp F 2 μ) :
    ∑' n, A.photo P w n =
    ∫ x, ∑' n, photonFactor A.L (fun z => ‖P-A.q z‖) n (A.U (normalMode A.gamma n)) x • w x ∂μ := by
  have hl := A.positive
  exact (A.of_components A.gamma _ (C:=photoCap A.L) (by unfold photoCap; positivity) (norm_nonneg w)
    (fun n => photon_component hl _ (measurable_const.sub A.meas |>.norm) (fun _ => norm_nonneg _) _ _ _)).tsum_eq

theorem pair_fibre_integral [SFinite μ] (P : Spatial) (w : Lp F 2 (pairLaw μ)) :
    ∑' n, A.heat P w n =
      ∫ y, ∑' n, pairFactor (A.L^2) (fun z => ‖z.2‖^2+‖P-A.q z.1-z.2‖^2) n
        (A.U (normalMode A.gamma2 n)) y • w y ∂pairLaw μ := by
  have hl := A.positive
  have hm := A.meas
  exact (A.of_components A.gamma2 _ (C:=pairCap (A.L^2)) (by unfold pairCap; positivity) (norm_nonneg w)
    (fun n => pair_component (pow_pos hl 2) (fun z => ‖z.2‖^2+‖P-A.q z.1-z.2‖^2)
      (by fun_prop) (by intro; exact le_add_of_nonneg_right (sq_nonneg _)) _ _ _)).tsum_eq

end Preparation
end UV.MagneticFiber
