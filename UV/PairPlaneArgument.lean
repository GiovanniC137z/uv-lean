import UV.PairPlaneGreen

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

variable {z : ℂ}
def Pkernel (z : ℂ) (v : ℝ) := z.im/‖z+v‖^2

theorem arg_deriv (hz : 0 < z.im) (v : ℝ) :
    HasDerivAt (fun t : ℝ => -(z+t).arg) (Pkernel z v) v := by
  have hs : z+v ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (.inr (by simpa using hz.ne'))
  have he : HasDerivAt (fun t : ℂ => Complex.log (z+t)) ((z+v)⁻¹) v := by
    simpa using (Complex.hasDerivAt_log hs).comp (v:ℂ) ((hasDerivAt_id' _).const_add z)
  have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt v he.comp_ofReal).neg
  simpa [Function.comp_def,Complex.log_im,Complex.inv_im,Pkernel,Complex.sq_norm,neg_div] using hd

theorem arg_limit (z : ℂ) : Tendsto (fun v : ℝ => -(z+v).arg) atTop (𝓝 0) := by
  have ht : Tendsto (fun v : ℝ => z * (↑v⁻¹:ℂ)+1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=z)).mul
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero)).add_const 1
  have ha := ((Complex.continuousAt_arg (x:=1) (by simp)).tendsto.comp ht).neg
  simp only [Complex.arg_one,neg_zero,Function.comp_def] at ha
  apply ha.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  rw [←Complex.arg_mul_real hv (z * (↑v⁻¹:ℂ)+1),add_mul,mul_assoc,Complex.ofReal_inv,
    inv_mul_cancel₀ (by exact_mod_cast hv.ne'),mul_one,one_mul]

theorem half_line_mass (hz : 0 < z.im) :
    Integrable (Pkernel z) dt ∧ (∫ v, Pkernel z v ∂dt) = z.arg := by
  have h := integrableOn_Ioi_deriv_of_nonneg
    (arg_deriv hz 0).continuousAt.continuousWithinAt (fun t _ => arg_deriv hz t)
    (fun t _ => div_nonneg hz.le (sq_nonneg _)) (arg_limit z)
  refine ⟨h,?_⟩
  simpa [dt] using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => arg_deriv hz t) h (arg_limit z)

def resolvent (d : ℕ) (L : ℝ) (z : ℂ) (v : ℝ) := (b d L v:ℂ)/(z+v)
def PhiC (d : ℕ) (L : ℝ) (z : ℂ) := (1/2:ℂ) * ∫ v, resolvent d L z v ∂dt

theorem PhiC_real (d : ℕ) (L x : ℝ) : PhiC d L x = (Phi d L x:ℂ) := by
  unfold PhiC Phi resolvent dt
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    ←integral_complex_ofReal,Complex.ofReal_add]

theorem res_int (d : ℕ) (hL : 0 < L) (hz : 0 < z.im) :
    Integrable (resolvent d L z) dt := by
  apply ((b_int d hL).integrable.div_const z.im).mono'
    (by apply Measurable.aestronglyMeasurable; unfold resolvent; fun_prop)
  filter_upwards with v
  rw [resolvent,norm_div,Complex.norm_real,Real.norm_of_nonneg (b_range d L v).1]
  apply div_le_div_of_nonneg_left (b_range d L v).1 hz
  simpa [abs_of_pos hz] using Complex.abs_im_le_norm (z+v)

theorem PhiC_im (d : ℕ) (hL : 0 < L) (hz : 0 < z.im) :
    -(PhiC d L z).im = (1/2:ℝ) * ∫ v, b d L v*Pkernel z v ∂dt := by
  have hi := res_int d hL hz
  have he (v : ℝ) : -(resolvent d L z v).im = b d L v * Pkernel z v := by
    rw [resolvent,div_eq_mul_inv,Complex.mul_im,Complex.inv_im,Pkernel,Complex.sq_norm]
    simp; ring
  simp_rw [←he,integral_neg]
  have hra : (∫ v, (resolvent d L z v).im ∂dt) = (∫ v, resolvent d L z v ∂dt).im :=
    integral_im hi
  rw [hra,PhiC,show (1/2:ℂ) = ↑(1/2:ℝ) by push_cast; rfl,Complex.mul_im]
  simp

theorem PhiC_bound (d : ℕ) (hL : 0 < L) (hz : 0 < z.im) :
    0 ≤ -(PhiC d L z).im ∧ -(PhiC d L z).im ≤ z.arg/2 := by
  have hi := res_int d hL hz
  have he (v : ℝ) : -(resolvent d L z v).im = b d L v * Pkernel z v := by
    rw [resolvent,div_eq_mul_inv,Complex.mul_im,Complex.inv_im,Pkernel,Complex.sq_norm]
    simp; ring
  rw [PhiC_im d hL hz]
  have hn (v : ℝ) : 0 ≤ Pkernel z v := div_nonneg hz.le (sq_nonneg _)
  have him : Integrable (fun v => b d L v*Pkernel z v) dt := by
    simp_rw [←he]
    exact hi.im.neg
  have hle := integral_mono him (half_line_mass hz).1
    (fun v => mul_le_of_le_one_left (hn v) (b_range d L v).2)
  rw [(half_line_mass hz).2] at hle
  exact ⟨mul_nonneg (by norm_num) (integral_nonneg fun v =>
    mul_nonneg (b_range d L v).1 (hn v)),by linarith⟩

def F (d : ℕ) (L : ℝ) (z : ℂ) := Complex.exp (PhiC d L z)/Complex.exp (Complex.log z/2)

theorem arg_F (d : ℕ) (hL : 0 < L) (hz : 0 < z.im) :
    (F d L z).arg ∈ Icc (-z.arg) (-z.arg/2) := by
  obtain ⟨h1,h2⟩ := PhiC_bound d hL hz
  have h3 := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have h4 := Complex.arg_nonneg_iff.mpr hz.le
  have he : (PhiC d L z - Complex.log z/2).im = (PhiC d L z).im - z.arg/2 := by simp [Complex.log_im]
  rw [F,←Complex.exp_sub,←Complex.log_im (Complex.exp _),Complex.log_exp (by rw [he]; linarith)
    (by rw [he]; linarith),he]
  exact ⟨by linarith,by linarith⟩

end UV.PairPlane
