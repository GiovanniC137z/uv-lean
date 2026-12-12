import UV.SpinGapOrder

/-! Pauli form on compactly supported normal modes.
Here ν = n + η⊥ - q a₀ and β = q B / 5. The two real forms are
the real and imaginary parts of the complex mode energies. The
Friedrichs construction uses the smooth interior core and a scalar
shift m of the form, removed by the exact scalar factor in the heat. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open UV.FurtherBoundaryCollar

def chirality (s : Fin 2) : ℝ := if s = 0 then 1 else -1

def shiftedPotential (ν β m : ℝ) (s : Fin 2) (r : ℝ) :=
  spinMultiplier ν β r ^ 2 + chirality s * (-4 * ν / r^5 - β) + m

theorem spinMultiplier_smooth (ν β : ℝ) :
    ContDiffOn ℝ ∞ (spinMultiplier ν β) (Ioo 0 1) := by
  unfold spinMultiplier
  exact (contDiffOn_const.div (contDiffOn_id.pow _) (fun r hr => pow_ne_zero _ hr.1.ne')).sub
    (contDiffOn_const.mul contDiffOn_id)

theorem shiftedPotential_smooth (ν β m : ℝ) (s : Fin 2) :
    ContDiffOn ℝ ∞ (shiftedPotential ν β m s) (Ioo 0 1) :=
  (((spinMultiplier_smooth ν β).pow 2).add (contDiffOn_const.mul
    ((contDiffOn_const.div (contDiffOn_id.pow _) (fun _ hr => pow_ne_zero _ hr.1.ne')).sub
      contDiffOn_const))).add contDiffOn_const

def pauliAction (ν β m : ℝ) (s : Fin 2) (t : ℝ) (f : ℝ → ℝ) (u : radialTests) :=
  ∫ r, (u.val r - f r)^2 +
    t * ((deriv u.val r - chirality s * spinMultiplier ν β r * u.val r)^2 + m * u.val r^2)
    ∂radialMeasure

theorem pauliAction_eq (ν β m : ℝ) (s : Fin 2) (t : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (u : radialTests) :
    pauliAction ν β m s t f u = action (shiftedPotential ν β m s) t f u := by
  let l := fun r => u.val r * spinMultiplier ν β r * u.val r
  have hl : ContDiff ℝ ∞ l :=
    (cutoff_mul_smooth u.property.1 u.property.2 (spinMultiplier_smooth ν β)).mul u.property.1
  have hflat (r : ℝ) (hx : r ∉ Ioo 0 1) : l r = 0 := by
    have hz := image_eq_zero_of_notMem_tsupport (fun ht => hx (u.property.2 ht))
    simp [l,hz]
  have hd := (contDiff_infty_iff_deriv.mp hl).2.continuous
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun r _ => (hl.differentiable (by simp) r).hasDerivAt) (hd.intervalIntegrable ..)
  simp only [intervalIntegral.integral_of_le zero_le_one,hflat 0 (by simp),hflat 1 (by simp),sub_zero] at hi
  change ∫ r, deriv l r ∂radialMeasure = 0 at hi
  have hj : (∫ r, t*chirality s*deriv l r ∂radialMeasure) = 0 :=
    by rw [integral_const_mul,hi,mul_zero]
  have hi' : Integrable (fun r => t*chirality s*deriv l r) radialMeasure :=
    (continuous_const.mul hd).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hC := cost_integrable (shiftedPotential_smooth ν β m s) t hf u
  unfold pauliAction action
  rw [← sub_zero (∫ r, cost _ _ _ _ r ∂radialMeasure),←hj,←integral_sub hC hi']
  apply integral_congr_ae
  rw [radial_measure_eq_open]
  filter_upwards [ae_restrict_mem (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with r hr
  have du := (u.property.1.differentiable (by simp) r).hasDerivAt
  have dl : HasDerivAt l _ r := (du.mul (spinMultiplier_hasDerivAt ν β hr.1.ne')).mul du
  simp only [dl.deriv,cost,shiftedPotential,chirality,Pi.mul_apply]
  split <;> ring

/-- Variational Euler convention for the *unshifted* heat. At each step
minimize the squared first-order Pauli form with its scalar shift m.
The Euler limit is e^(-mt) times the requested heat map. -/
def PauliHeat (ν β m : ℝ) (s : Fin 2) (H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2) : Prop :=
  ∃ R : ℝ → RealRadialL2 →L[ℝ] RealRadialL2,
    (∀ t, 0 < t → ∀ (f : ℝ → ℝ) (hf : Continuous f), ∃ u : ℕ → radialTests,
      Tendsto (fun n => radialTestEmbedding (u n)) atTop (𝓝 (R t (regularRadial f hf))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w,
        pauliAction ν β m s t f (u n) ≤ pauliAction ν β m s t f w + ε) ∧
    ∀ t, 0 < t → ∀ f : RealRadialL2, Tendsto (fun n : ℕ => (R (t/n))^[n] f)
      atTop (𝓝 (exp (-(m*t)) • H t f))

theorem pauliHeat_shift {ν β m : ℝ} {s : Fin 2} {H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2}
    (hH : PauliHeat ν β m s H) :
    FriedrichsHeat (shiftedPotential ν β m s) (fun t => exp (-(m*t)) • H t) := by
  obtain ⟨R,hR,hlim⟩ := hH
  refine ⟨R,?_,hlim⟩
  intro t ht f hf
  simpa only [pauliAction_eq ν β m s t f hf] using hR t ht f hf

theorem spin_shift_dominates {δ : ℝ} (hδ : 0 < δ) (β : ℝ) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ ν, δ ≤ |ν| → ∀ s r, r ∈ Ioo (0:ℝ) 1 →
      potential (3*c) r ≤ shiftedPotential ν β (M-ν^2/8) s r := by
  obtain ⟨C,hC,hbound⟩ := spin_gap_potential_bound hδ β
  let R := δ/8
  have hR : 0 < R := by unfold R; positivity
  refine ⟨δ/12,C+2/R^2,by positivity,by positivity,?_⟩
  intro ν hν s r hr
  have hs : |chirality s| ≤ 1 := by unfold chirality; split <;> norm_num
  have h1 := hbound ν (chirality s) r hν hs ⟨hr.1,hr.2.le⟩
  have h2 : δ^2 ≤ ν^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hν 2
  have h3 : δ^2 / r^8 ≤ ν^2 / r^8 :=
    div_le_div_of_nonneg_right h2 (pow_nonneg hr.1.le _)
  have h4 : 2/r^2 ≤ 2/R^2 + δ^2/(16*r^8) := by
    rcases le_or_gt R r with h|h
    · exact (div_le_div_of_nonneg_left (by norm_num) (pow_pos hR 2)
        (pow_le_pow_left₀ hR.le h 2)).trans (le_add_of_nonneg_right (by positivity))
    have h6 : r^6 ≤ R^2 := by
      calc
        _ = r^2 * r^4 := by ring
        _ ≤ r^2 := mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
        _ ≤ R^2 := pow_le_pow_left₀ hr.1.le h.le 2
    have h7 : 32 * r^6 ≤ δ^2 := by unfold R at h6; nlinarith [sq_nonneg δ]
    apply le_add_of_nonneg_of_le (by positivity)
    have hr0 := hr.1
    field_simp
    linarith
  unfold potential shiftedPotential
  have hr0 := hr.1
  field_simp at h1 h3 h4 ⊢
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg R),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg R),h4]

end UV.SpinGap
