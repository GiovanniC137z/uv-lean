import UV.ContinuePairBoostMass

/-! Free zero-transfer spectral readout of the spin-one pair current.
The spatial momentum, both independently heat-tested fermion ends, the
spin contraction and the continuum Fourier factor all enter the density. -/

noncomputable section
namespace UV.ThermalPair
open MeasureTheory Real Set Matrix UV.PairCurvature UV.FurtherOptical
open scoped ENNReal Matrix

/-- The current matrix (u · σ) iσ₂ in the chosen unit spatial direction. -/
def spinPair (u : SectorPlane.UnitVector ChargeSpatialMomentum) : Matrix (Fin 2) (Fin 2) ℂ :=
  let x : ℂ := u.val 0
  let y : ℂ := u.val 1
  let z : ℂ := u.val 2
  !![z,x-Complex.I*y; x+Complex.I*y,-z] * !![0,1;-1,0]

def spinPairWeight (u : SectorPlane.UnitVector ChargeSpatialMomentum) :=
  ∑ a : Fin 2, ∑ b : Fin 2, Complex.normSq (spinPair u a b)

theorem unit_spin_pair_weight (u : SectorPlane.UnitVector ChargeSpatialMomentum) : spinPairWeight u = 2 := by
  have hu : u.val 0^2+u.val 1^2+u.val 2^2=1 := by
    have h : ‖u.val‖^2=1 := by rw [u.property]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,add_assoc] using h
  simp [spinPairWeight,spinPair,Fin.sum_univ_two,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  nlinarith only [hu]

/-- Density with respect to squared pair frequency above the threshold. -/
def freeCurrentDensity (m σ s : ℝ) :=
  sqrt s*sqrt (s-4*m^2)/(8*π^2)*exp (-(σ^2*(s-4*m^2)))

theorem freeCurrentDensity_pos {m σ s : ℝ} (hs : 4*m^2 < s) : 0 < freeCurrentDensity m σ s := by
  have ht := sub_pos.mpr hs
  have hs₀ := lt_of_le_of_lt (by positivity : 0≤4*m^2) hs
  unfold freeCurrentDensity
  positivity

/-- Equality of positive spectral integrals on every nonnegative measurable
test, including indicators. This is the continuum vacuum readout with the
external magnetic curl already factored out. -/
theorem continuum_free_current (b : PairSpatialFrame) (u : SectorPlane.UnitVector ChargeSpatialMomentum)
    {m : ℝ} (hm : 0<m) (σ : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p : ChargeSpatialMomentum, let S := (energy m p+energy m (-p))^2
      let h := attenuation (σ^2)
      F S * ENNReal.ofReal (spinPairWeight u * (h p*h (-p))^2 *
        (2*(energy m p+energy m (-p)))/(2*π)^3)) =
      ∫⁻ s in Ioi (4*m^2), F s * ENNReal.ofReal (freeCurrentDensity m σ s) := by
  let t := fun s : ℝ => s*(4*sqrt s)*exp (-(σ^2*(s-4*m^2)))/(2*π)^3
  let G := fun s => F s * ENNReal.ofReal (t s)
  have hg : Measurable G := by dsimp [G,t]; fun_prop
  have dis := pair_invariant_mass_disintegration b hm 0 G hg
  simp only [zero_smul,zero_sub,zero_pow (by decide : (2:ℕ)≠0),zero_add] at dis
  calc
    _ = ∫⁻ p : ChargeSpatialMomentum, G (invariantMassSq m 0 p) *
          ENNReal.ofReal ((4*energy m p*energy m (-p))⁻¹) := by
      apply lintegral_congr
      intro p
      let E := energy m p
      have he : energy m (-p)=E := by simp [energy,E]
      have he0 := energy_pos hm p
      change 0<E at he0
      have hEs : E^2=m^2+‖p‖^2 := energy_sq m p
      have hS : invariantMassSq m 0 p=(E+E)^2 := by simp [invariantMassSq,relativeEnergy,he,E]
      have hs : sqrt ((E+E)^2)=E+E := sqrt_sq (by linarith)
      have hw : (attenuation (σ^2) p * attenuation (σ^2) (-p))^2 =
          exp (-(σ^2*((E+E)^2-4*m^2))) := by
        simp only [attenuation,norm_neg,←exp_add,pow_two,←exp_add]
        congr 1
        linear_combination 4*σ^2*hEs
      dsimp only [G]
      rw [he,hS,unit_spin_pair_weight,hw,mul_assoc (F _)]
      change F ((E+E)^2)*_ = F ((E+E)^2)*_
      congr 1
      rw [← ENNReal.ofReal_mul (show 0 ≤ t ((E+E)^2) by dsimp [t]; positivity)]
      congr 1
      dsimp [t]
      rw [hs]
      rw [show energy m p = E from rfl]
      field_simp [he0.ne',pi_ne_zero]
      ring
    _ = _ := dis
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have h := mem_Ioi.mp hs
      have hs₀ : 0<s := lt_of_le_of_lt (by positivity) h
      have hd := sub_pos.mpr h
      have root : sqrt (1-4*m^2/s) = sqrt (s-4*m^2)/sqrt s := by
        rw [←sqrt_div hd.le]
        congr 1
        field_simp
      dsimp only [G]
      rw [mul_assoc,← ENNReal.ofReal_mul (show 0≤t s by dsimp [t]; positivity)]
      congr 2
      rw [root]
      dsimp [t,freeCurrentDensity]
      field_simp [(sqrt_pos.mpr hs₀).ne',pi_ne_zero]
      nlinarith only [sq_sqrt hs₀.le]

/-- At a fixed positive width every power moment of the continuum current
spectrum exists; the threshold density has a strictly positive moment. -/
theorem free_current_moments {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (n : ℕ) :
    let f := fun s : ℝ => s^n * freeCurrentDensity m σ s
    IntegrableOn f (Ioi (4*m^2)) ∧ 0 < ∫ s in Ioi (4*m^2), f s := by
  intro f
  let a := σ^2
  let b := 4*m^2
  have ha : 0<a := sq_pos_of_pos hσ
  have hb : 0<b := by dsimp [b]; positivity
  let C := exp (a*b)/(8*π^2)
  have hc : 0 < C := by dsimp [C]; positivity
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((n+1 : ℕ) : ℝ)) (b := a)
    (by have hnat := Nat.cast_nonneg (α := ℝ) (n+1); linarith) le_rfl ha
  have hg : IntegrableOn (fun s : ℝ => s^(n+1)*exp (-a*s)) (Ioi b) := by
    have hg₀ : IntegrableOn (fun s : ℝ => s^(n+1)*exp (-a*s)) (Ioi 0) := by
      simpa only [rpow_one,rpow_natCast] using h
    exact hg₀.mono_set (Ioi_subset_Ioi hb.le)
  have hpos (s : ℝ) (hs : s∈Ioi b) : 0 < f s :=
    mul_pos (pow_pos (hb.trans hs) _) (freeCurrentDensity_pos hs)
  have hi : IntegrableOn f (Ioi b) := by
    apply (hg.const_mul C).mono' (by dsimp [f,freeCurrentDensity]; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ := hb.trans hs
    have hr : sqrt s*sqrt (s-b) ≤ s := by
      calc
        _ ≤ sqrt s * sqrt s := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_self _ hb.le)) (sqrt_nonneg _)
        _ = s := mul_self_sqrt hs₀.le
    rw [Real.norm_of_nonneg (hpos s hs).le]
    have hx : exp (-(a*(s-b))) = exp (a*b)*exp (-a*s) := by
      rw [←exp_add]; congr 1; ring
    change s^n*(sqrt s*sqrt (s-b)/(8*π^2)*exp (-(a*(s-b)))) ≤ C*(s^(n+1)*exp (-a*s))
    rw [hx]
    calc
      _ ≤ s^n*(s/(8*π^2)*(exp (a*b)*exp (-a*s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr (by positivity)) (by positivity)) (pow_nonneg hs₀.le n)
      _ = _ := by dsimp [C]; ring
  refine ⟨hi,(setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_⟩
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => (hpos s hs).le
  · have he : Function.support f ∩ Ioi b = Ioi b :=
      inter_eq_right.mpr fun s hs => (hpos s hs).ne'
    rw [he,Real.volume_Ioi]; exact ENNReal.zero_lt_top

end UV.ThermalPair
