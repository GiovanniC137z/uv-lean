import UV.ContinueWilsonVisitBudgetLaw

/-! A single straight Wilson visit with 2n+2 Fourier marks and n paired
internal photons. All samples share the same depth and the same segment
length. The hop orientation is independent of the pole prescription. -/

noncomputable section
open MeasureTheory Set Real Finset
open scoped ENNReal ComplexConjugate
open UV.SectorPlane
namespace UV

def wilsonSegmentMark (m : ℤ) (l : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..l, Complex.exp (Complex.I * (m:ℂ) * (t:ℂ))

theorem wilson_segment_zero (l : ℝ) : wilsonSegmentMark 0 l = l := by
  simp [wilsonSegmentMark]

theorem wilson_segment_formula {m : ℤ} (hm : m≠0) (l : ℝ) :
    wilsonSegmentMark m l = (Complex.exp (Complex.I*(m:ℂ)*(l:ℂ))-1)/(Complex.I*m) := by
  rw [wilsonSegmentMark,integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm))]
  simp

/-- Pairing opposite photon momenta on the same oriented hop yields a
nonnegative square even when both frequencies vanish. -/
theorem wilson_segment_opposite (m : ℤ) (l : ℝ) :
    wilsonSegmentMark m l * wilsonSegmentMark (-m) l = (‖wilsonSegmentMark m l‖^2 : ℝ) := by
  have he : wilsonSegmentMark (-m) l = conj (wilsonSegmentMark m l) := by
    by_cases hm : m=0
    · simp [hm,wilson_segment_zero]
    rw [wilson_segment_formula hm,wilson_segment_formula (neg_ne_zero.mpr hm)]
    simp [←Complex.exp_conj]
  rw [he,Complex.mul_conj,Complex.sq_norm]

theorem wilson_segment_window {l : ℝ} (hl : |l|≤2) (m : ℤ) :
    ‖wilsonSegmentMark m l‖^2 ≤ 8/(1+(m:ℝ)^2) := by
  by_cases hm : m=0
  · subst m; rw [wilson_segment_zero]; simpa using (show |l|^2 ≤ 8 by nlinarith [sq_nonneg (2-|l|),pow_le_pow_left₀ (abs_nonneg l) hl 2])
  have hmr : (m:ℝ)≠0 := Int.cast_ne_zero.mpr hm
  have h₁ : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hnm : ‖Complex.exp (Complex.I*(m:ℂ)*(l:ℂ))‖ = 1 := by simp [Complex.norm_exp,Complex.mul_re]
  have hseg : ‖wilsonSegmentMark m l‖ ≤ 2/|(m:ℝ)| := by
    rw [wilson_segment_formula hm,norm_div,norm_mul,Complex.norm_I,one_mul,show ‖(m:ℂ)‖ = |(m:ℝ)| by rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq (by rw [hnm,norm_one]; norm_num)) (abs_nonneg _)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hseg 2)
  rw [div_pow,sq_abs]
  apply (div_le_div_iff₀ (sq_pos_of_ne_zero hmr) (by positivity)).mpr
  nlinarith [sq_abs (m:ℝ),pow_le_pow_left₀ zero_le_one h₁ 2]

def wilsonVisitDiagonal (L : ℝ) (j : Fin 4) (p : Fin 4 → ℤ) : ℝ≥0∞ :=
  let q := wilsonIntegerMomentum p
  if p=0 then 0 else ENNReal.ofReal (wilsonTransverseEntry (osAxis j) (osAxis j) q *
    wilsonVisitFactor L (‖q‖^2)/(2*‖q‖^2))

theorem wilson_visit_axis_weight (L : ℝ) (j : Fin 4) (p : Fin 4 → ℤ) :
    wilsonVisitAxisWeight L j p = ENNReal.ofReal (1/(1+(p j:ℝ)^2))*wilsonVisitDiagonal L j p := by
  by_cases hp : p=0
  · simp [wilsonVisitAxisWeight,wilsonVisitDiagonal,hp]
  simp only [wilsonVisitAxisWeight,wilsonVisitDiagonal,if_neg hp,
    ←ENNReal.ofReal_mul (by positivity : 0≤1/(1+(p j:ℝ)^2)),one_div_mul_eq_div]

def wilsonContactLine (L : ℝ) (j : Fin 4) (p : Fin 4 → ℤ) (l : ℝ) :=
  ENNReal.ofReal (‖wilsonSegmentMark (p j) l‖^2) * wilsonVisitDiagonal L j p

theorem wilson_contact_line_bound (L : ℝ) (j : Fin 4) (p : Fin 4 → ℤ) {l : ℝ} (hl : |l|≤2) :
    wilsonContactLine L j p l ≤ 8 * wilsonVisitAxisWeight L j p := by
  rw [wilsonContactLine,wilson_visit_axis_weight,←mul_assoc]
  apply mul_le_mul_right'
  rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,←ENNReal.ofReal_mul (by norm_num),mul_one_div]
  exact ENNReal.ofReal_le_ofReal (wilson_segment_window hl _)

theorem wilson_contact_line_perpendicular (L : ℝ) (j : Fin 4) (k : OrderedHopWinding) (l : ℝ) :
    wilsonContactLine L j (j.insertNth (0:ℤ) k) l =
      ENNReal.ofReal (l^2)*wilsonSliceWeight L k := by
  have hv := wilson_visit_axis_weight L j (j.insertNth (0:ℤ) k)
  rw [wilson_visit_perpendicular] at hv
  simp only [Fin.insertNth_apply_same,Int.cast_zero,zero_pow (by decide : 2≠0),add_zero,div_one,
    ENNReal.ofReal_one,one_mul] at hv
  simp only [wilsonContactLine,Fin.insertNth_apply_same,wilson_segment_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs,←hv]

/-- The charged position trace of one visit supplies its positive length
measure. Each of the n lines and the external pair stays on that visit. -/
def wilsonOneVisitResponse (ρ : Measure ℝ) (n : ℕ) (L σ : ℝ) (j : Fin 4) (pStar : Fin 4 → ℤ) : ℝ≥0∞ :=
  ∑' p : Fin n → (Fin 4 → ℤ), ∫⁻ h in Icc (1:ℝ) 2,
    ENNReal.ofReal (‖wilsonSegmentMark (pStar j) (σ*h)‖^2) *
      ∏ i, wilsonContactLine L j (p i) (σ*h) ∂ρ

end UV
