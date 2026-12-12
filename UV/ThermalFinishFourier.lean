import UV.ThermalFinishPrimitive
import UV.ThermalFinishHilbert
import UV.ContinueTwoBandSpectralPulse

/-! Mean-zero Maxwell and Coulomb forms on the carrier frequency axis
times the full reciprocal lattice. The scalar pulse is a signed interval
integral, so it does not impose a cutoff on instantaneous exchange. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace UV.SectorPlane.Instantaneous

abbrev Depth := Ioc (0:ℝ) 1
abbrev Site := Depth × TwoBandPoint

def kind : Port → OrderedPhotonKind
  | none => .coulomb
  | some _ => .transverse

def portFactor (i j : Port) (t : ℝ) (p : Spatial) (ν : ℝ) : ℂ :=
  match i,j with
  | none,none => ((1+|ν|:ℝ):ℂ)*hoppingPulse ν t
  | some a,some b => (orderedSpatialProjector b a p:ℂ)*openingFourierWave ν t
  | _,_ => 0

theorem factor_bound (i j : Port) (t : ℝ) (p : Spatial) (ν : ℝ) :
    ‖portFactor i j t p ν‖ ≤ 2 + |t| := by
  cases i <;> cases j <;> simp only [portFactor,norm_zero,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,opening_fourier_wave_norm,mul_one]
  · rw [abs_of_nonneg (by positivity),add_mul,one_mul,add_comm]
    apply add_le_add _ (hopping_pulse_norm ν t)
    by_cases hν : ν = 0
    · simp [hν]
    rw [hopping_pulse_formula hν,norm_div,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,mul_div_cancel₀ _ (abs_ne_zero.mpr hν)]
    exact (norm_sub_le _ _).trans_eq (by rw [opening_fourier_wave_norm,norm_one]; norm_num)
  · positivity
  · positivity
  · exact (ordered_spatial_projector_bound _ _ _).trans (by linarith [abs_nonneg t])

def raw (δ : Fin 3 → ℝ) (b : ℝ) (i j : Port) (s : Site) (w : OrderedTorusTransfer) : ℂ :=
  let p := orderedTorusMomentum δ w.1
  (Real.sqrt (b * (kind i).torusLine δ s.1 w):ℂ) * OrderedTwoBandPath.spatialWave p s.2.2 *
    portFactor i j s.2.1 p w.2

/-- The frequency envelope cancels exactly. No auxiliary temporal
regularization is present in the scalar Gaussian test function. -/
theorem scalar_readout (δ : Fin 3 → ℝ) {b : ℝ} (hb : 0 ≤ b) (s : Site) (w : OrderedTorusTransfer) :
    let p := orderedTorusMomentum δ w.1
    raw δ b none none s w = (Real.sqrt (b * (if w.1 = 0 then 0 else
      Real.exp (-(2*(s.1:ℝ)*‖p‖))/‖p‖^2)):ℂ) * OrderedTwoBandPath.spatialWave p s.2.2 *
        hoppingPulse w.2 s.2.1 := by
  intro p
  simp only [raw,kind,OrderedPhotonKind.torusLine,orderedTorusCoulomb,portFactor]
  by_cases h : w.1 = 0
  · simp [h]
  simp only [if_neg h]
  have h1 : 0 < 1+|w.2| := by positivity
  have he : Real.sqrt (b*(Real.exp (-(2*(s.1:ℝ)*‖p‖))/(‖p‖^2*(1+|w.2|)^2))) * (1+|w.2|) =
      Real.sqrt (b*(Real.exp (-(2*(s.1:ℝ)*‖p‖))/‖p‖^2)) := by
    rw [div_mul_eq_div_div,←mul_div_assoc,Real.sqrt_div (by positivity),
      Real.sqrt_sq h1.le,div_mul_cancel₀ _ h1.ne']
  rw [←he,Complex.ofReal_mul]
  unfold p
  ring

private theorem pulse_measurable :
    Measurable (fun z : ℝ × ℝ => hoppingPulse z.1 z.2) := by
  have he (z : ℝ × ℝ) : hoppingPulse z.1 z.2 = if z.1=0 then (z.2:ℂ)
      else (openingFourierWave z.1 z.2 - 1)/(Complex.I*z.1) := by
    split_ifs with h
    · simp [h,hopping_pulse_zero]
    · exact hopping_pulse_formula h _
  simp_rw [he]
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
  · fun_prop
  · unfold openingFourierWave; fun_prop

set_option maxHeartbeats 280000 in
theorem raw_measurable (δ : Fin 3 → ℝ) (b : ℝ) (i j : Port) :
    Measurable (Function.uncurry (raw δ b i j)) := by
  let k := fun z : Site × OrderedTorusTransfer => z.2.1
  let ν := fun z : Site × OrderedTorusTransfer => z.2.2
  let p := fun z => orderedTorusMomentum δ (k z)
  let t := fun z : Site × OrderedTorusTransfer => z.1.2.1
  have hk : Measurable k := measurable_snd.fst
  have hν : Measurable ν := measurable_snd.snd
  have hp : Measurable p := (measurable_of_countable (orderedTorusMomentum δ)).comp hk
  have ht : Measurable t := measurable_fst.snd.fst
  have hs := measurableSet_eq_fun hk (measurable_const (a:=0))
  have hl : Measurable (fun z : Site × OrderedTorusTransfer =>
      (kind i).torusLine δ z.1.1 z.2) := by
    cases kind i <;> unfold OrderedPhotonKind.torusLine
    · unfold orderedTorusTransverse
      apply Measurable.ite hs measurable_const
      change Measurable (fun z : Site × OrderedTorusTransfer => Real.exp (-(2*(z.1.1:ℝ)*‖p z‖))/(ν z^2+‖p z‖^2))
      fun_prop
    · unfold orderedTorusCoulomb
      apply Measurable.ite hs measurable_const
      change Measurable (fun z : Site × OrderedTorusTransfer => Real.exp (-(2*(z.1.1:ℝ)*‖p z‖))/(‖p z‖^2*(1+|ν z|)^2))
      fun_prop
  have hw : Measurable (fun z : Site × OrderedTorusTransfer =>
      OrderedTwoBandPath.spatialWave (p z) z.1.2.2) := by
    unfold OrderedTwoBandPath.spatialWave
    fun_prop
  have hf : Measurable (fun z => portFactor i j (t z) (p z) (ν z)) := by
    cases i <;> cases j <;> simp only [portFactor]
    · have hpu := pulse_measurable.comp (hν.prodMk ht)
      simp only [Function.comp_def] at hpu
      apply Measurable.mul _ hpu
      fun_prop
    · exact measurable_const
    · exact measurable_const
    · rename_i a c
      have hpr := (measurable_orderedSpatialProjector c a).comp hp
      simp only [Function.comp_def] at hpr
      apply (Complex.continuous_ofReal.measurable.comp hpr).mul
      unfold openingFourierWave
      fun_prop
  change Measurable (fun z : Site × OrderedTorusTransfer =>
    (Real.sqrt (b * (kind i).torusLine δ z.1.1 z.2):ℂ) * OrderedTwoBandPath.spatialWave (p z) z.1.2.2 *
    portFactor i j (t z) (p z) (ν z))
  apply Measurable.mul _ hf
  apply Measurable.mul _ hw
  fun_prop

variable {δ : Fin 3 → ℝ} {d b : ℝ} (hd : 0 < d) (hδ : ∀ i, d ≤ δ i) (hb : 0 ≤ b)

set_option maxHeartbeats 280000 in
include hd hδ hb in
theorem raw_mem (i j : Port) (s : Site) : MemLp (raw δ b i j s) 2 orderedTorusTransferMeasure := by
  have hm := (raw_measurable δ b i j).comp
    (show Measurable (fun w : OrderedTorusTransfer => (s,w)) from measurable_const.prodMk measurable_id)
  simp only [Function.comp_def,Function.uncurry] at hm
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply ((((kind i).torusLine_integrable hd hδ s.1.2.1).const_mul b).mul_const ((2+|s.2.1|)^2)).mono'
    (hm.norm.pow_const (2:ℕ)).aestronglyMeasurable
  apply ae_of_all
  intro w
  have hw (p x) : ‖OrderedTwoBandPath.spatialWave p x‖ = 1 := by
    simp [OrderedTwoBandPath.spatialWave,Complex.norm_exp,Complex.mul_re]
  have h := mul_nonneg hb ((kind i).torusLine_nonneg δ s.1 w)
  simp only [Real.norm_of_nonneg (sq_nonneg _),raw,norm_mul,hw,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt h,Real.norm_of_nonneg hb,
    Real.norm_of_nonneg ((kind i).torusLine_nonneg δ s.1 w)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (factor_bound i j _ _ _) 2) h

def feature (i : Port) (s : Site) : Forms :=
  WithLp.toLp 2 fun j => (raw_mem hd hδ hb i j s).toLp (raw δ b i j s)

theorem feature_measurable (i : Port) : StronglyMeasurable (feature hd hδ hb i) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Port => ModeSpace)).comp_stronglyMeasurable
  letI : MeasurableSpace ModeSpace := borel _
  letI : BorelSpace ModeSpace := ⟨rfl⟩
  letI := mode_space_separable
  apply Measurable.stronglyMeasurable
  exact measurable_pi_lambda _ fun j => (to_modes_measurable _ (raw_measurable δ b i j) (raw_mem hd hδ hb i j)).measurable

end UV.SectorPlane.Instantaneous
