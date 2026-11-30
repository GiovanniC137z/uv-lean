import UV.WilsonWienerLogMode

/-! Each subtracted physical mode logarithm and their full charged-lattice
sum admit an absolutely convergent Fourier expansion in the shared lengths. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus
open scoped Matrix.Norms.L2Operator

theorem log_mode_on_box {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ w) {R : ℝ → ℝ}
    (box : ∀ t ∈ Icc (1 : ℝ) 2, R (cos t) = t⁻¹) (k : Frequency) (h : Chart)
    (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2) :
    logMode m w R k (lengthPoint h) = wilsonFreeLogRemainder m w k h := by
  rw [wilson_free_log_remainder_formula hm hw]
  have v : extensionMomentum R k (lengthPoint h)=wilsonSineMomentum k h := by
    ext j
    simp only [extensionMomentum,wilsonSineMomentum,PiLp.toLp_apply,modeWave,reciprocalOn,wave_on_lengthPoint,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Int.cast_one,one_mul,box _ (hh _),div_eq_mul_inv]
  simp only [logMode,v,extensionMass,modeWave,wave_on_lengthPoint,Complex.exp_ofReal_mul_I_re,wilsonCosineMass]

def log_mode_smooth {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ w) {R : ℝ → ℝ}
    (sr : ContDiff ℝ (⊤:ℕ∞) R) (k : Frequency) : SmoothLength (fun x => realSpin (logMode m w R k x)) where
  lift y := realSpin (logMode m w R k (chartPoint y))
  read _ := rfl
  smooth := by
    let p := wilsonPrincipal m w k
    have pos : 0<p := by dsimp [p,wilsonPrincipal]; positivity
    have M := (extension_mass_smooth m w k).div_const p
    have Q := (extension_norm_sq_smooth sr k).div_const (p^2)
    have ln := ((M.pow 2).add Q).log (fun y => (add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (div_pos (extension_mass_pos hm hw k (chartPoint y)) pos))
      (div_nonneg (sq_nonneg _) (sq_nonneg p))).ne')
    have scalar := (contDiff_const (c:=(2:ℝ))).mul ln |>.sub
      ((contDiff_const (c:=(4:ℝ))).mul (M.sub (contDiff_const (c:=(1:ℝ)))))
    apply spin_smul_smooth _ contDiff_const
    apply Complex.ofRealCLM.contDiff.comp
    simpa only [logMode,div_pow,p] using scalar

/-- Positive mass controls the low mode logarithms on the entire length
torus. One constant works before the charged sum, at every momentum. -/
theorem all_mode_log_budget {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ w) {R : ℝ → ℝ}
    (sr : ContDiff ℝ (⊤:ℕ∞) R) :
    ∃ C : ℝ, 0<C ∧ ∀ k, Represents (C/(wilsonPrincipal m w k)^2) (fun x => realSpin (logMode m w R k x)) := by
  classical
  obtain ⟨B,hB,budget⟩ := uniform_extension_budget sr w
  let p := wilsonPrincipal m w
  let F := fun k x => realSpin (logMode m w R k x)
  let low := (low_modes_finite hm hw (8*B)).toFinset
  let A := fun k => ∑' q, ‖mFourierCoeff (F k) q‖
  let cost := fun k => p k^2 * A k
  have pos (k) : 0<p k := by dsimp [p,wilsonPrincipal]; positivity
  have c0 (k) : 0≤cost k := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  let C := 1+38*B^2+∑ k ∈ low,cost k
  have lo : 0≤∑ k ∈ low,cost k := sum_nonneg (fun k _ => c0 k)
  refine ⟨C,by dsimp only [C]; positivity,fun k => ?_⟩
  by_cases high : 8*B≤p k
  · exact (high_log_mode hm hw hB budget k high).weaken (div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg _))
  · have mem : k∈low := (low_modes_finite hm hw (8*B)).mem_toFinset.mpr (lt_of_not_ge high)
    have single : cost k≤∑ i ∈ low,cost i := single_le_sum (fun j _ => c0 j) mem
    let H := log_mode_smooth hm hw sr k
    refine ⟨_,H.summable,?_,haar_reconstruction H.continuous H.summable⟩
    change A k≤C/(p k)^2
    rw [le_div_iff₀ (sq_pos_of_pos (pos k)),mul_comm]
    exact single.trans (le_add_of_nonneg_left (by positivity : 0≤1+38*B^2))

/-- The charged-lattice logarithmic remainder of the original zero-photon
determinant, with a single shared periodic extension. -/
theorem physical_log_sum {m w : ℝ} (hm : 0<m) (hw : 0≤w) :
    ∃ (f : LengthTorus → ℝ) (C : ℝ), Represents C (fun x => realSpin (f x)) ∧
      ∀ h, (∀ j,h j∈Icc (1:ℝ) 2) → f (lengthPoint h) = ∑' k, wilsonFreeLogRemainder m w k h := by
  obtain ⟨R,sr,box⟩ := reciprocal_cosine_extension
  obtain ⟨C,hC,modes⟩ := all_mode_log_budget hm hw sr
  let p := wilsonPrincipal m w
  let W := fun k => C/(p k)^2
  have s : Summable W := by
    simpa only [W,p,div_eq_mul_inv,inv_pow] using (WilsonCharge.principal_square_summable m w).mul_left C
  let f := fun x => ∑' k, logMode m w R k x
  refine ⟨f,∑' k,W k,?_,fun h hh => tsum_congr fun k => log_mode_on_box hm hw box k h hh⟩
  convert represents_series modes s using 1
  funext x; symm
  have sx : Summable (fun k => logMode m w R k x) := s.of_norm_bounded fun k => by
    simpa [realSpin,norm_smul] using (modes k).bound x
  exact ((Complex.hasSum_ofReal.mpr sx.hasSum).smul_const (1:DiracMatrix)).tsum_eq

end UV.WilsonWiener
