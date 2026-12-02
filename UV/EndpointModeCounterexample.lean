import UV.PoleCertificates
import UV.MasslessBranchExpansion

/-! The exact quadratic counterexample distinguishing endpoint matching
from continuation of a common baseline mode. All numerical margins below
are rational inequalities checked against the actual principal roots. -/
noncomputable section
open Complex Set
open scoped Topology ComplexConjugate

namespace UV

def endpointExampleQX : ℂ := ⟨-1, 1/100⟩
def endpointExampleQY : ℂ := conj endpointExampleQX
def endpointExampleZX : ℂ := principalSqrt endpointExampleQX
def endpointExampleZY : ℂ := conj endpointExampleZX

theorem endpointExample_qx_slit : endpointExampleQX ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  norm_num [endpointExampleQX]

theorem endpointExample_zy_principal : endpointExampleZY = principalSqrt endpointExampleQY := by
  unfold endpointExampleZY endpointExampleZX endpointExampleQY principalSqrt
  rw [Complex.conj_cpow endpointExampleQX _
    (Complex.slitPlane_arg_ne_pi endpointExample_qx_slit)]
  simp only [map_inv₀, Complex.conj_ofNat]

theorem endpointExample_root_squares :
    endpointExampleZX^2 = endpointExampleQX ∧ endpointExampleZY^2 = endpointExampleQY := by
  constructor
  · exact principalSqrt_sq _
  · rw [endpointExampleZY, ← map_pow, endpointExampleZX, principalSqrt_sq]
    rfl

theorem endpointExample_root_parts :
    0 < endpointExampleZX.re ∧ endpointExampleZX.re < 1/100 ∧ 1 < endpointExampleZX.im := by
  have hn : ‖endpointExampleQX‖^2 = 10001/10000 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [endpointExampleQX]
  have hnlo : 1 < ‖endpointExampleQX‖ := by
    nlinarith [norm_nonneg endpointExampleQX]
  have hnhi : ‖endpointExampleQX‖ < 10001/10000 := by
    nlinarith [norm_nonneg endpointExampleQX]
  have hre : endpointExampleZX.re = Real.sqrt ((‖endpointExampleQX‖-1)/2) := by
    rw [endpointExampleZX, principalSqrt_re]
    rfl
  have him : endpointExampleZX.im = Real.sqrt ((‖endpointExampleQX‖+1)/2) := by
    rw [endpointExampleZX, principalSqrt,
      Complex.cpow_inv_two_im_eq_sqrt (show 0 ≤ endpointExampleQX.im by norm_num [endpointExampleQX])]
    change Real.sqrt ((‖endpointExampleQX‖ - (-1))/2) = _
    simp
  rw [hre, him]
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_, ?_⟩
  · exact (Real.sqrt_lt (by linarith) (by norm_num : (0 : ℝ) ≤ 1/100)).mpr (by linarith)
  · exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by linarith)

theorem endpointExample_root_norm_lower : 1 ≤ ‖endpointExampleZY‖ := by
  have him := endpointExample_root_parts.2.2
  have hh := Complex.abs_im_le_norm endpointExampleZX
  rw [endpointExampleZY, norm_conj]
  exact le_trans (by linarith : 1 ≤ endpointExampleZX.im) ((le_abs_self _).trans hh)

theorem endpointExample_matched_root_inside : ‖-endpointExampleZX-endpointExampleZY‖ < 1/20 := by
  have he : -endpointExampleZX-endpointExampleZY = (-2*endpointExampleZX.re : ℝ) := by
    apply Complex.ext <;> simp [endpointExampleZY]; ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos endpointExample_root_parts.1]
  norm_num
  linarith [endpointExample_root_parts.2.1]

theorem endpointExample_tracked_root_outside : 1/20 < ‖endpointExampleZX-endpointExampleZY‖ := by
  have him : (endpointExampleZX-endpointExampleZY).im = 2*endpointExampleZX.im := by
    simp [endpointExampleZY]
    ring
  have hh := Complex.abs_im_le_norm (endpointExampleZX-endpointExampleZY)
  rw [him, abs_of_pos (by linarith [endpointExample_root_parts.2.2])] at hh
  linarith [endpointExample_root_parts.2.2]

def endpointExamplePencil (q z : ℂ) : ℂ := z^2-q

theorem endpointExample_circle_margin {z : ℂ} (hz : ‖z-endpointExampleZY‖ = 1/20) :
    ‖endpointExamplePencil endpointExampleQX z - endpointExamplePencil endpointExampleQY z‖ /
      ‖endpointExamplePencil endpointExampleQY z‖ ≤ 8/39 ∧ (8/39 : ℝ) < 103/500 := by
  have hfact : endpointExamplePencil endpointExampleQY z =
      (z-endpointExampleZY)*(z+endpointExampleZY) := by
    rw [endpointExamplePencil, ← endpointExample_root_squares.2]
    ring
  have htri : 2*‖endpointExampleZY‖ - 1/20 ≤ ‖z+endpointExampleZY‖ := by
    have ht := norm_add_le (z+endpointExampleZY) (-(z-endpointExampleZY))
    have he : (z+endpointExampleZY) + -(z-endpointExampleZY) = (2:ℂ)*endpointExampleZY := by ring
    rw [he, norm_mul, norm_neg, hz] at ht
    norm_num at ht
    linarith
  have hlo : (39/400 : ℝ) ≤ ‖endpointExamplePencil endpointExampleQY z‖ := by
    rw [hfact, norm_mul, hz]
    have hn := endpointExample_root_norm_lower
    nlinarith
  have hnum : ‖endpointExamplePencil endpointExampleQX z - endpointExamplePencil endpointExampleQY z‖ = 1/50 := by
    have he : endpointExamplePencil endpointExampleQX z - endpointExamplePencil endpointExampleQY z =
        Complex.I * (-1/50 : ℝ) := by
      apply Complex.ext <;> simp [endpointExamplePencil, endpointExampleQX, endpointExampleQY]; ring
    rw [he, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  constructor
  · rw [hnum]
    apply (div_le_iff₀ (by linarith : 0 < ‖endpointExamplePencil endpointExampleQY z‖)).mpr
    nlinarith
  · norm_num

def endpointExamplePath (σ lam : ℝ) : ℂ := 1 + (lam : ℂ) * ((-1 + Complex.I*(σ/100 : ℝ)) - 1)
def endpointExampleRootPath (σ lam : ℝ) : ℂ := principalSqrt (endpointExamplePath σ lam)

theorem endpointExample_path_slit {σ : ℝ} (hσ : σ^2=1) (lam : ℝ) :
    endpointExamplePath σ lam ∈ Complex.slitPlane := by
  by_cases h0 : lam=0
  · simp [endpointExamplePath,h0]
  · apply Complex.mem_slitPlane_iff.mpr
    right
    have hs : σ ≠ 0 := by intro hh; simp [hh] at hσ
    simp only [endpointExamplePath, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add,
      Complex.sub_im, Complex.neg_im, Complex.I_re, Complex.I_im, one_mul, sub_zero,
      neg_zero, zero_add]
    exact mul_ne_zero h0 (div_ne_zero hs (by norm_num : (100 : ℝ) ≠ 0))

theorem endpointExample_root_path_continuous {σ : ℝ} (hσ : σ^2=1) :
    ContinuousOn (endpointExampleRootPath σ) (Icc 0 1) := by
  intro lam _
  have hs := (principalSqrt_hasDerivAt (endpointExample_path_slit hσ lam)).continuousAt
  have hp : ContinuousAt (endpointExamplePath σ) lam := by unfold endpointExamplePath; fun_prop
  exact (hs.comp hp).continuousWithinAt

theorem endpointExample_path_simple {σ : ℝ} (hσ : σ^2=1) (lam : ℝ) :
    endpointExamplePencil (endpointExamplePath σ lam) (endpointExampleRootPath σ lam) = 0 ∧
    deriv (endpointExamplePencil (endpointExamplePath σ lam)) (endpointExampleRootPath σ lam) ≠ 0 := by
  have hz : endpointExamplePath σ lam ≠ 0 :=
    (Complex.mem_slitPlane_iff_arg.mp (endpointExample_path_slit hσ lam)).2
  have hd : HasDerivAt (endpointExamplePencil (endpointExamplePath σ lam))
      (2*endpointExampleRootPath σ lam) (endpointExampleRootPath σ lam) := by
    change HasDerivAt (fun z : ℂ => z^2-endpointExamplePath σ lam)
      (2*endpointExampleRootPath σ lam) (endpointExampleRootPath σ lam)
    convert ((hasDerivAt_id (endpointExampleRootPath σ lam)).pow 2).sub_const
      (endpointExamplePath σ lam) using 1
    simp
  refine ⟨?_, ?_⟩
  · simp [endpointExamplePencil, endpointExampleRootPath, principalSqrt_sq]
  · rw [hd.deriv]
    exact mul_ne_zero (by norm_num) (principalSqrt_ne_zero hz)

theorem endpointExample_path_endpoints :
    endpointExampleRootPath 1 0 = 1 ∧ endpointExampleRootPath (-1) 0 = 1 ∧
    endpointExampleRootPath 1 1 = endpointExampleZX ∧
    endpointExampleRootPath (-1) 1 = endpointExampleZY := by
  have h1 : principalSqrt (1 : ℂ) = 1 := by simp [principalSqrt]
  have hx : endpointExamplePath 1 1 = endpointExampleQX := by
    apply Complex.ext <;> norm_num [endpointExamplePath, endpointExampleQX]
  have hy : endpointExamplePath (-1) 1 = endpointExampleQY := by
    apply Complex.ext <;> norm_num [endpointExamplePath, endpointExampleQY, endpointExampleQX]
  simp only [endpointExampleRootPath, endpointExamplePath, Complex.ofReal_zero, zero_mul,
    add_zero, h1, true_and]
  constructor
  · change principalSqrt (endpointExamplePath 1 1) = endpointExampleZX
    rw [hx]
    rfl
  · change principalSqrt (endpointExamplePath (-1) 1) = endpointExampleZY
    rw [hy, ← endpointExample_zy_principal]

theorem endpointExample_opposite_rate_signs :
    0 < poleShiftRate (-endpointExampleZX-1) ∧ poleShiftRate (endpointExampleZX-1) < 0 := by
  simp only [poleShiftRate, Complex.sub_im, Complex.neg_im, Complex.one_im, sub_zero]
  constructor <;> nlinarith [endpointExample_root_parts.2.2]

end UV
