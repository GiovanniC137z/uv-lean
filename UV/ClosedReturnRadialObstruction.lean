import UV.NeutralTipMaxwellCharge
import UV.NeutralTipGroundCharge
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The separated-time closed return on a fixed cubic torus. We use
the actual early transverse Maxwell variance and allow a correlated late
chord. The radial conclusions below are for each selected displacement. -/
noncomputable section
open Real Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology RealInnerProductSpace
open UV.SectorPlane UV.NeutralTipCharge UV.NeutralTipMaxwell
namespace UV.ClosedReturn

/-- A nonzero spatial Fourier mode and a transverse unit polarization. -/
structure TransverseMode (d : ℝ) where
  winding : OrderedHopWinding
  nonzero : winding ≠ 0
  polarization : UnitVector Spatial
  transverse : ⟪orderedTorusMomentum (fun _ => d) winding,(polarization : Spatial)⟫ = 0

/-- Winding along the first axis and polarization along the second. -/
def axisMode (d : ℝ) : TransverseMode d where
  winding := Pi.single 0 1
  nonzero := by intro h; have eq := congrFun h 0; simp at eq
  polarization := ⟨EuclideanSpace.single (1 : Fin 3) (1 : ℝ),by simp⟩
  transverse := by simp [orderedTorusMomentum,EuclideanSpace.inner_single_right,Pi.single_apply]

private def chordSlope {d : ℝ} (b : TransverseMode d) (x y : Spatial) (r : ℝ) : ℝ :=
  let p := orderedTorusMomentum (fun _ => d) b.winding
  exp (-r*‖p‖) * ⟪(b.polarization : Spatial),y⟫ *
    ∫ t in (0:ℝ)..1, cos (⟪p,x⟫+t*sqrt r*⟪p,y⟫)

/-- Lifted early spatial chord, including its harmonic readout. The time
cutoff equals one on this hop and vanishes on the separated late hop. -/
def measuredChord {d : ℝ} (b : TransverseMode d) (x y : Spatial) (r : ℝ) : ℝ :=
  sqrt r * chordSlope b x y r

theorem measured_chord_continuous {d : ℝ} (b : TransverseMode d) :
    Continuous (fun z : (Spatial × Spatial) × ℝ => measuredChord b z.1.1 z.1.2 z.2) := by
  unfold measuredChord chordSlope
  apply Continuous.mul (by fun_prop)
  apply Continuous.mul (by fun_prop)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp [Function.uncurry]; fun_prop

private theorem slope_limit {d : ℝ} (b : TransverseMode d) (x y : Spatial) :
    Tendsto (chordSlope b x y) (𝓝[>] 0)
      (𝓝 (⟪(b.polarization : Spatial),y⟫ * cos ⟪orderedTorusMomentum (fun _ => d) b.winding,x⟫)) := by
  let p := orderedTorusMomentum (fun _ => d) b.winding
  have m : Continuous (fun r : ℝ => ∫ t in (0:ℝ)..1, cos (⟪p,x⟫+t*sqrt r*⟪p,y⟫)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry]; fun_prop
  have c : Continuous (chordSlope b x y) := (by fun_prop : Continuous (fun r : ℝ => exp (-r*‖p‖) * ⟪(b.polarization : Spatial),y⟫)).mul m
  simpa [chordSlope] using (c.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

theorem early_limit {d : ℝ} (hd : 0 < d) (y : Spatial) :
    Tendsto (fun r => sqrt r * heatChord d ((2*π/d)^3) r y) (𝓝[>] 0) (𝓝 (‖y‖/(16*π))) := by
  obtain ⟨_,_,_,_,_,h⟩ := heat_chord_bounds hd
  obtain ⟨C,err⟩ := h y
  exact chord_tip_with_log_error (norm_nonneg _) _ C err

def reverseCoefficient (d u₀ : ℝ) (y : Spatial) : ℝ :=
  ((26/d)*(exp (2*d)/(2*d)^2)/(2*(2*π/d)^3))*u₀⁻¹^2*‖y‖^2

/-- On any late-depth interval [u₀,1] the variance of the reverse
lift has an O(r) bound uniform in the late depth. -/
theorem reverse_chord_estimate {d u₀ : ℝ} (hd : 0<d) (hu : 0<u₀) (y : Spatial) :
    ∀ r ≥ 0, ∀ u ∈ Icc u₀ 1,
      variance (fun _ => d) ((2*π/d)^3) u (-(sqrt r • y)) ≤ reverseCoefficient d u₀ y*r := by
  let V := (2*π/d)^3
  let B := ((26/d)*(exp (2*d)/(2*d)^2)/(2*V))
  have hV : 0<V := by dsimp [V]; positivity
  have b0 : 0≤B := by dsimp [B]; positivity
  intro r hr u h
  change _ ≤ B*u₀⁻¹^2*‖y‖^2*r
  have est := (long_chord_bound hd (fun _ => le_rfl) hV (hu.trans_le h.1) h.2 (-(sqrt r • y))).2
  change _ ≤ B*u⁻¹^2*‖-(sqrt r • y)‖^2 at est
  simp only [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hr] at est
  have inv := pow_le_pow_left₀ (inv_nonneg.mpr (hu.trans_le h.1).le) (show u⁻¹ ≤ u₀⁻¹ by simpa only [one_div] using one_div_le_one_div_of_le hu h.1) 2
  exact est.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inv b0)
    (mul_nonneg hr (sq_nonneg ‖y‖))).trans_eq (by ring))

theorem reverse_chord_upper {d u₀ : ℝ} (hd : 0<d) (hu : 0<u₀) (y : Spatial) :
    ∃ C : ℝ, ∀ r ≥ 0, ∀ u ∈ Icc u₀ 1,
      variance (fun _ => d) ((2*π/d)^3) u (-(sqrt r • y)) ≤ C*r :=
  ⟨_,reverse_chord_estimate hd hu y⟩

/-- The exact Gaussian cross term can have either sign. A late chord
with variance O(r) cannot cancel the leading early variance. -/
theorem closed_variance_lower {V : Type*} [SeminormedAddCommGroup V] {d : ℝ}
    (hd : 0 < d) (y : Spatial) (hy : y ≠ 0) (a b : ℝ → V) (G : ℝ → ℝ) (C : ℝ)
    (early : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖a r‖^2 / 2 = heatChord d ((2*π/d)^3) r y)
    (late : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖b r‖^2 ≤ C*r)
    (gauss : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ G r) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ‖y‖/(128*π) ≤ sqrt r*(‖a r+b r‖^2/2+G r) := by
  let E := ‖y‖/(16*π)
  have hp : 0 < E := div_pos (norm_pos_iff.mpr hy) (by positivity)
  have earlyPos := (early_limit hd y).eventually_const_lt (show E/2 < E by linarith)
  have zero : Tendsto (fun r : ℝ => 4*(sqrt r*(C*r))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun r : ℝ => 4*(sqrt r*(C*r))) by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  filter_upwards [early,late,gauss,earlyPos,zero.eventually_lt_const hp,self_mem_nhdsWithin] with r he hl hg hpos hsmall hr
  change 0<r at hr
  have hs := sqrt_pos.2 hr
  rw [← he] at hpos
  have small : sqrt r*(4*‖b r‖^2) < sqrt r*‖a r‖^2 := by
    nlinarith only [hpos,hsmall,mul_le_mul_of_nonneg_left hl hs.le]
  have q := (mul_lt_mul_iff_right₀ hs).mp small
  have nb : 2*‖b r‖ ≤ ‖a r‖ := by nlinarith [norm_nonneg (a r),norm_nonneg (b r)]
  have triangle : ‖a r‖ ≤ ‖a r+b r‖+‖b r‖ := by simpa using norm_sub_le (a r+b r) (b r)
  have a2 := sq_le_sq' (by linarith [norm_nonneg (a r),norm_nonneg (a r+b r)] : -(2*‖a r+b r‖) ≤ ‖a r‖)
    (by linarith : ‖a r‖ ≤ 2*‖a r+b r‖)
  have low : E/8 ≤ sqrt r*(‖a r+b r‖^2/2+G r) := by
    nlinarith only [hpos,mul_le_mul_of_nonneg_left a2 hs.le,mul_nonneg hs.le hg]
  convert low using 1
  dsimp [E]
  ring

private theorem critical_slice {f : ℝ → ℝ} {a c : ℝ} (ha : 0<a) (hc : 0<c)
    (low : ∀ᶠ r in 𝓝[>] (0:ℝ), c ≤ r*f r) :
    ¬ IntegrableOn f (Ioo 0 a) := by
  intro hi
  obtain ⟨t,ht,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (low.and (Ioo_mem_nhdsGT ha))
  have sub : Ioo 0 t ⊆ Ioo 0 a := fun _ hr => (hh hr).2
  have bad : IntegrableOn (fun r : ℝ => r^(-1:ℝ)) (Ioo 0 t) := by
    apply ((hi.mono_set sub).const_mul c⁻¹).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [rpow_neg_one,Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
    have l := (hh hr).1
    change c ≤ r*f r at l
    rw [inv_mul_eq_div,le_div_iff₀ hc,inv_mul_eq_div,div_le_iff₀ hr.1]
    linarith
  exact lt_irrefl (-1:ℝ) ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp bad)

/-- Both borderline moments diverge on the actual neutral radial marginal.
The twelfth moment includes the squared, measured transverse chord; its two
external couplings raise the electric order from 24 to 26. -/
theorem separated_radial_moments {d a : ℝ} (ha : 0<a) (mode : TransverseMode d)
    (x y : Spatial) (visible : ⟪(mode.polarization : Spatial),y⟫ *
      cos ⟪orderedTorusMomentum (fun _ => d) mode.winding,x⟫ ≠ 0)
    (Y : ℝ → ℝ) {c : ℝ} (hc : 0<c) (low : ∀ᶠ r in 𝓝[>] (0:ℝ), c ≤ sqrt r*Y r) :
    ¬ IntegrableOn (fun r => r^4*neutralChargeDensity r*Y r^10) (Ioo 0 a) ∧
    ¬ IntegrableOn (fun r => r^4*neutralChargeDensity r*(measuredChord mode x y r)^2*Y r^12) (Ioo 0 a) := by
  let L := ⟪(mode.polarization : Spatial),y⟫ * cos ⟪orderedTorusMomentum (fun _ => d) mode.winding,x⟫
  let D := neutralTipValue^2/2
  have hD : 0<D := half_pos (pow_pos actual_neutral_tip.1 2)
  have rho := neutral_density_data.2.2.2.2.eventually_const_lt (show D<neutralTipValue^2 from (half_lt_self (pow_pos actual_neutral_tip.1 2)))
  have Lpos : 0<L^2 := sq_pos_of_ne_zero visible
  have slope := ((slope_limit mode x y).pow 2).eventually_const_lt (show L^2/2<L^2 by linarith)
  constructor
  · apply critical_slice ha (mul_pos hD (pow_pos hc 10))
    filter_upwards [rho,low,self_mem_nhdsWithin] with r hr hY hr0
    change 0<r at hr0
    have bound := mul_le_mul hr.le (pow_le_pow_left₀ hc.le hY 10) (pow_nonneg hc.le _) (hD.le.trans hr.le)
    calc _ ≤ _ := bound
         _ = _ := by rw [mul_pow,show (sqrt r)^10=r^5 by rw [show 10=2*5 by decide,pow_mul,sq_sqrt hr0.le]]; ring
  · apply critical_slice ha (mul_pos (mul_pos hD (half_pos Lpos)) (pow_pos hc 12))
    filter_upwards [rho,low,slope,self_mem_nhdsWithin] with r hr hY hL hr0
    change 0<r at hr0
    have pair := mul_le_mul hr.le hL.le (half_pos Lpos).le (hD.le.trans hr.le)
    have bound := mul_le_mul pair (pow_le_pow_left₀ hc.le hY 12) (pow_nonneg hc.le _)
      (mul_nonneg (hD.le.trans hr.le) (sq_nonneg _))
    calc _ ≤ _ := bound
         _ = _ := by
           rw [mul_pow,show (sqrt r)^12=r^6 by rw [show 12=2*6 by decide,pow_mul,sq_sqrt hr0.le]]
           simp only [measuredChord,mul_pow,sq_sqrt hr0.le]; ring

/-- Base points and lifted displacements with a visible real transverse
probe contain an open set of positive spatial volume. -/
def probeRegion {d : ℝ} (b : TransverseMode d) : Set (Spatial × Spatial) :=
  {q | ⟪(b.polarization : Spatial),q.2⟫ * cos ⟪orderedTorusMomentum (fun _ => d) b.winding,q.1⟫ ≠ 0}

theorem probe_region_positive {d : ℝ} (b : TransverseMode d) : 0 < volume (probeRegion b) := by
  have h : IsOpen (probeRegion b) := isOpen_ne_fun (by fun_prop) continuous_const
  apply h.measure_pos volume
  refine ⟨(0,b.polarization),?_⟩
  simp [probeRegion,real_inner_self_eq_norm_sq,b.polarization.property]

/-- Fubini converts the fiber obstruction into a joint one under product
spatial volume and the neutral radial weight. The window may be bounded and the spatial law may carry a density. -/
theorem separated_joint_moments {V : Type*} [SeminormedAddCommGroup V] {d t : ℝ}
    (hd : 0<d) (ht : 0<t) (mode : TransverseMode d)
    (early late : Spatial × Spatial → ℝ → V) (G : Spatial × Spatial → ℝ → ℝ)
    (window : Set (Spatial × Spatial)) (sub : window ⊆ probeRegion mode)
    (law : Measure (Spatial × Spatial)) [SFinite law] (mass : 0 < law window)
    (depth : Spatial × Spatial → ℝ → ℝ)
    (cost : ∀ q ∈ window, ∃ u₀ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ‖early q r‖^2/2 = heatChord d ((2*π/d)^3) r q.2 ∧ depth q r ∈ Icc u₀ 1 ∧
      ‖late q r‖^2 = variance (fun _ => d) ((2*π/d)^3) (depth q r) (-(sqrt r • q.2)) ∧ 0≤G q r) :
    let Y q r := ‖early q r+late q r‖^2/2 + G q r
    let μ := (law.restrict window).prod (volume.restrict (Ioo 0 t))
    ¬ Integrable (fun z => z.2^4*neutralChargeDensity z.2*(Y z.1 z.2)^10) μ ∧
    ¬ Integrable (fun z => z.2^4*neutralChargeDensity z.2*(measuredChord mode z.1.1 z.1.2 z.2)^2*(Y z.1 z.2)^12) μ := by
  intro Y μ
  have fiber (q) (hq : q ∈ window) :
      ¬ IntegrableOn (fun r => r^4*neutralChargeDensity r*Y q r^10) (Ioo 0 t) ∧
      ¬ IntegrableOn (fun r => r^4*neutralChargeDensity r*(measuredChord mode q.1 q.2 r)^2*Y q r^12) (Ioo 0 t) := by
    have seen := sub hq
    obtain ⟨u₀,hu,h⟩ := cost q hq
    obtain ⟨C,lateBound⟩ := reverse_chord_upper hd hu q.2
    have hy : q.2 ≠ 0 := by intro eq; simp [probeRegion,eq] at seen
    have low := closed_variance_lower hd q.2 hy (early q) (late q) (G q) C (h.mono fun _ => And.left)
      (by filter_upwards [h,self_mem_nhdsWithin] with r hr hr0; rw [hr.2.2.1]; exact lateBound r (le_of_lt hr0) _ hr.2.1) (h.mono fun _ v => v.2.2.2)
    exact separated_radial_moments ht mode q.1 q.2 seen (Y q) (div_pos (norm_pos_iff.mpr hy) (by positivity)) low
  constructor <;> intro hi
  · obtain ⟨q,hq,ok⟩ := exists_mem_of_measure_ne_zero_of_ae mass.ne' hi.prod_right_ae
    exact (fiber q hq).1 ok
  · obtain ⟨q,hq,ok⟩ := exists_mem_of_measure_ne_zero_of_ae mass.ne' hi.prod_right_ae
    exact (fiber q hq).2 ok

end UV.ClosedReturn
