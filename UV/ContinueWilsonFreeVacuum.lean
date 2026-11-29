import UV.ContinueWilsonFreeDeterminant

/-! The zero-photon weight at physical hopping strength. Its diagonal
regularized product separates the full displaced first trace from an
absolutely summable logarithmic remainder, uniformly over allowed lengths. -/

noncomputable section
open Real Finset MeasureTheory Set Filter
open scoped ENNReal
open UV.FurtherCurvatureShell (TorusMode)
namespace UV

private theorem sine_norm_sq (k : TorusMode) (h : Fin 4 → ℝ) (hh : ∀ j,1≤h j) :
    ‖wilsonSineMomentum k h‖^2 ≤ 4 := by
  simp only [EuclideanSpace.norm_sq_eq,wilsonSineMomentum,PiLp.toLp_apply]
  calc
    _ ≤ ∑ _ : Fin 4, (1:ℝ)^2 := by
      apply sum_le_sum
      intro j _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (zero_le_one.trans (hh j))]
      exact (div_le_one (zero_lt_one.trans_le (hh j))).mpr ((abs_sin_le_one _).trans (hh j))
    _ = _ := by simp

/-- Uniform absolute remainder over the four-dimensional mode lattice.
No derivative or Fourier series in the length variables is needed here. -/
theorem wilson_free_vacuum_majorant {m w : ℝ} (hm : 0<m) (hw : 0≤w) :
    ∃ C : ℝ, 0≤C ∧ ∀ (k : TorusMode) (h : Fin 4 → ℝ), (∀ j,1≤h j) →
      |wilsonFreeLogRemainder m w k h| ≤ C*(wilsonChargedFactor k)^2 := by
  let M := m+4*w
  have hM : 0<M := by dsimp [M]; positivity
  let δ := m/M
  have hδ : 0<δ := div_pos hm hM
  let C := (4*(4*w)^2/δ+8/δ^2)/M^2
  refine ⟨C,by dsimp [C]; positivity,fun k h hh => ?_⟩
  let E := (1+∑ j,(k j:ℝ)^2)^2
  let p := wilsonPrincipal m w k
  have hp : 0<p := by dsimp [p,wilsonPrincipal]; positivity
  let a := wilsonCosineMass m w k h
  let b := a/p
  let v := ‖wilsonSineMomentum k h‖
  have hd : δ≤b := by
    apply (le_div_iff₀ hp).mpr
    have he : δ*p=m*E := by dsimp [δ,p,wilsonPrincipal,M,E]; field_simp
    rw [he]
    exact wilson_cosine_mass_gap m hw k h
  have ha : |a-p| ≤ 4*w := by
    dsimp [a,wilsonCosineMass,p]
    rw [sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg hw,mul_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hw
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (fun j _ => abs_cos_le_one ((k j:ℝ)*h j))).trans_eq (by simp)
  have hv : v^2 ≤ 4 := sine_norm_sq k h hh
  have ha2 : (a-p)^2≤(4*w)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [wilson_free_log_remainder_formula hm hw]
  apply (wilson_log_relative_estimate (hδ.trans_le hd) (v/p)).trans
  have he : b-1 = (a-p)/p := by dsimp [b]; field_simp
  change 4*(b-1)^2/b + 2*(v/p)^2/b^2 ≤ _
  rw [he]
  calc
    _ = (4*((a-p)^2/b)+2*(v^2/b^2))/p^2 := by ring
    _ ≤ (4*((4*w)^2/δ)+2*(4/δ^2))/p^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply add_le_add (mul_le_mul_of_nonneg_left _ (by norm_num)) (mul_le_mul_of_nonneg_left _ (by norm_num))
      · exact (div_le_div_of_nonneg_right ha2 (hδ.trans_le hd).le).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) hδ hd)
      · exact (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hd 2))
    _ = C*(wilsonChargedFactor k)^2 := by
      change (4*((4*w)^2/δ)+2*(4/δ^2))/(M*E)^2 = ((4*(4*w)^2/δ+8/δ^2)/M^2)*(1/E)^2
      simp only [mul_pow,div_eq_mul_inv,mul_inv_rev,inv_pow]
      ring

theorem wilson_free_vacuum_summable {m w : ℝ} (hm : 0<m) (hw : 0≤w) :
    ∃ A : TorusMode → ℝ, Summable A ∧ ∀ (k : TorusMode) (h : Fin 4 → ℝ), (∀ j,1≤h j) →
      ‖wilsonFreeLogRemainder m w k h‖ ≤ A k := by
  obtain ⟨C,_,hC⟩ := wilson_free_vacuum_majorant hm hw
  have hs := ENNReal.summable_toReal (wilson_charged_square_budget.trans_lt (by finiteness)).ne
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  exact ⟨_,hs.mul_left C,fun k h hh => hC k h hh⟩

/-- Heat-prescribed first coefficient with unit link phases at e=0,
followed by the diagonal det₂ sum. -/
def wilsonZeroPhotonWeight (m w : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  exp ((wilsonFirstWeight m w h (fun _ _ _ => 1)).re + ∑' k,wilsonFreeLogRemainder m w k h)

theorem wilson_free_vacuum_bounds {m w : ℝ} (hm : 0<m) (hw : 0≤w) :
    ∃ c C : ℝ, 0<c ∧ ∀ h : Fin 4 → ℝ, (∀ j,h j∈Icc (1:ℝ) 2) →
      c ≤ wilsonZeroPhotonWeight m w h ∧ wilsonZeroPhotonWeight m w h ≤ C := by
  obtain ⟨A,hA,h⟩ := wilson_free_vacuum_summable hm hw
  obtain ⟨B,hB⟩ := wilson_first_weight_uniform m w
  refine ⟨exp (-(B+∑' k,A k)),exp (B+∑' k,A k),exp_pos _,fun l hl => ?_⟩
  have hF := hB l hl (fun _ _ _ => 1) (by simp)
  have hR : Summable (fun k => wilsonFreeLogRemainder m w k l) :=
    hA.of_norm_bounded (fun k => h k l (fun j => (hl j).1))
  have hb := (Complex.abs_re_le_norm _).trans hF
  have hs : ‖∑' k,wilsonFreeLogRemainder m w k l‖ ≤ ∑' k,A k :=
    (norm_tsum_le_tsum_norm hR.norm).trans (hR.norm.tsum_le_tsum (fun k => h k l (fun j => (hl j).1)) hA)
  have hx := (abs_add_le _ _).trans (add_le_add hb hs)
  exact ⟨exp_le_exp.mpr (abs_le.mp hx).1,exp_le_exp.mpr (abs_le.mp hx).2⟩

end UV
