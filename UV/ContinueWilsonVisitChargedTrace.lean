import UV.ContinueWilsonVisitInverse
import UV.ExtendCurvaturePotential
import UV.CliffordWard

/-! The displaced single-insertion charged heat trace, evaluated directly
in the Fourier modes of the original compact four-dimensional carrier.
The unit coordinate and its two hop directions are independent of the
choice of side in the vectorial pole denominator. -/

noncomputable section
open Real MeasureTheory Set Finset
open scoped ComplexConjugate
open UV.ExtendCurvaturePotential
namespace UV

private instance wilsonPeriod : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩

def wilsonAxisDisplacement (j : Fin 4) (l : ℝ) : Torus :=
  Pi.single j (l : AddCircle ((2:ℝ)*π))

theorem wilson_torus_character_shift (p : Fin 4 → ℤ) (x : Torus) (j : Fin 4) (l : ℝ) :
    torusCharacter p (x + wilsonAxisDisplacement j l) =
      torusCharacter p x * Complex.exp ((((p j:ℝ)*l:ℝ):ℂ)*Complex.I) := by
  have h (x a : Torus) : torusCharacter p (x+a) = torusCharacter p x * torusCharacter p a := by
    simp only [torusCharacter,ContinuousMap.prod_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      Pi.add_apply,fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]
  rw [h]
  congr 1
  unfold torusCharacter
  simp only [ContinuousMap.prod_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  rw [prod_eq_single j]
  · change fourier (p j) (wilsonAxisDisplacement j l j) = _
    rw [wilsonAxisDisplacement,Pi.single_eq_same,fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  · intro b _ hb; change fourier (p b) (wilsonAxisDisplacement j l b) = 1; rw [wilsonAxisDisplacement,Pi.single_eq_of_ne hb]; exact fourier_eval_zero _
  · simp

/-- The Fourier diagonal of M_F U on the compact torus. -/
theorem wilson_shift_diagonal (F : Torus → ℂ) (p : Fin 4 → ℤ) (j : Fin 4) (l : ℝ) :
    (∫ x, conj (torusCharacter p x) * (F x * torusCharacter p (x+wilsonAxisDisplacement j l)) ∂normalizedTorusVolume) =
      Complex.exp ((((p j:ℝ)*l:ℝ):ℂ)*Complex.I) * ∫ x, F x ∂normalizedTorusVolume := by
  rw [←integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [wilson_torus_character_shift]
  have he : conj (torusCharacter p x) * torusCharacter p x = 1 := by
    rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,torusCharacter_point_norm,one_pow,Complex.ofReal_one]
  calc
    _ = (conj (torusCharacter p x) * torusCharacter p x) * (Complex.exp ((((p j:ℝ)*l:ℝ):ℂ)*Complex.I) * F x) := by ring
    _ = _ := by rw [he,one_mul]

private theorem complex_axis_sum {t : ℝ} (ht : 0<t) (j : Fin 4) (l : ℝ) :
    (∑' p : Fin 4 → ℤ, (exp (-t*(∑ i, (p i:ℝ)^2)):ℂ) *
      Complex.exp ((((p j:ℝ)*l:ℝ):ℂ)*Complex.I)) = (wilsonAxisHeat t l:ℂ) := by
  let g := fun p : Fin 4 → ℤ => exp (-t*(∑ i, (p i:ℝ)^2))
  let f := fun p : Fin 4 → ℤ => (g p:ℂ)*Complex.exp ((((p j:ℝ)*l:ℝ):ℂ)*Complex.I)
  have hs : Summable f := (contact_gaussian_sum ht).1.of_norm_bounded (fun p => by
    change ‖(g p:ℂ)*Complex.exp ((((p j:ℝ)*l:ℝ):ℂ)*Complex.I)‖ ≤ g p
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le])
  have hr : (∑' p, f p).re = wilsonAxisHeat t l := by
    rw [wilson_heat_four_lattice ht l j,Complex.re_tsum hs]
    simp only [f,g,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
  have hc (p : Fin 4 → ℤ) : f (-p)=conj (f p) := by
    simp only [f,g,Pi.neg_apply,Int.cast_neg,neg_sq,map_mul,Complex.conj_ofReal,←Complex.exp_conj,
      Complex.conj_I,neg_mul,Complex.ofReal_neg,mul_neg]
  have hfix : conj (∑' p, f p) = ∑' p, f p := by
    rw [Complex.conj_tsum]
    simp_rw [←hc]
    exact (Equiv.neg _).tsum_eq f
  exact Complex.ext hr (by
    have hi := congrArg Complex.im hfix
    rw [Complex.conj_im] at hi
    simpa only [Complex.ofReal_im] using (show (∑' p, f p).im = 0 by linarith))

def wilsonShiftedHeatTrace (t : ℝ) (F : Torus → ℂ) (j : Fin 4) (l : ℝ) : ℂ :=
  ∑' p : Fin 4 → ℤ, (exp (-t*(∑ i, (p i:ℝ)^2)):ℂ) *
    ∫ x, conj (torusCharacter p x)*(F x*torusCharacter p (x+wilsonAxisDisplacement j l)) ∂normalizedTorusVolume

theorem wilson_charged_heat_trace {t : ℝ} (ht : 0<t) (F : Torus → ℂ) (j : Fin 4) (l : ℝ) :
    wilsonShiftedHeatTrace t F j l = (wilsonAxisHeat t l:ℂ) * ∫ x, F x ∂normalizedTorusVolume := by
  unfold wilsonShiftedHeatTrace
  simp_rw [wilson_shift_diagonal,←mul_assoc]
  rw [tsum_mul_right,complex_axis_sum ht]

theorem wilson_first_displaced_trace (F : Torus → ℂ) (j : Fin 4) (l : ℝ) :
    (∫ t in Ioi (0:ℝ), (t*exp (-t):ℝ) * wilsonShiftedHeatTrace t F j l) =
      (wilsonDisplacedKernel l:ℂ) * ∫ x, F x ∂normalizedTorusVolume := by
  have hk : (∫ t in Ioi (0:ℝ), ((t*exp (-t)*wilsonAxisHeat t l:ℝ):ℂ)) = (wilsonDisplacedKernel l:ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [←hk,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [wilson_charged_heat_trace ht,Complex.ofReal_mul]
  ring

/-- Spin coefficient of an individual oriented shift in the manuscript's
four-component Euclidean Dirac convention. -/
def wilsonVisitSpin (j : Fin 4) (σ h w : ℝ) : DiracMatrix :=
  ((σ/(2*h):ℝ):ℂ) • euclideanGamma j - ((w/2:ℝ):ℂ) • 1

theorem wilson_visit_spin_trace (j : Fin 4) (σ h w : ℝ) :
    (wilsonVisitSpin j σ h w).trace = -2*(w:ℂ) := by
  have hg : (euclideanGamma j).trace=0 := by
    fin_cases j <;> simp [euclideanGamma,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  simp [wilsonVisitSpin,Matrix.trace_sub,Matrix.trace_smul,hg,Matrix.trace_one]
  ring

end UV
