import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import UV.PairPlaneArgument
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Resolvent formula on the Euclidean spectral strip. The two
horizontal lines concern the dimensionless Dirac eigenvalue only.
They do not change the sector-plane pole prescription. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def band := {z : ℂ | |z.im|≤1}
def Frame (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f band ∧ ∃ C : ℝ,∀ z∈band,‖f z‖≤C

def point (x y : ℝ) : ℂ := x+y*I
def rim (x : ℝ) (s : Bool) := point x (if s then 1 else -1)
def boundary (f : ℂ → ℂ) (p x : ℝ) :=
  f (rim x false)/(rim x false-p)-f (rim x true)/(rim x true-p)

theorem point_re (x y : ℝ) : (point x y).re=x := by simp [point]
theorem point_im (x y : ℝ) : (point x y).im=y := by simp [point]

theorem rim_mem (x : ℝ) (s : Bool) : rim x s∈band := by
  cases s <;> simp [rim,band,point_im]

theorem rim_far (x : ℝ) (s : Bool) (p : ℝ) : 1≤‖rim x s-p‖ := by
  have h := abs_im_le_norm (rim x s-(p:ℂ))
  cases s <;> simpa [rim,point_im] using h

theorem no_zero (x : ℝ) (s : Bool) (p : ℝ) : rim x s-(p:ℂ)≠0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (rim_far x s p))

theorem rim_diff (x p : ℝ) :
    (rim x false-(p:ℂ))⁻¹-(rim x true-(p:ℂ))⁻¹=
      (2*I)*(((1+(x-p)^2)⁻¹:ℝ):ℂ) := by
  have he : (rim x false-(p:ℂ))*(rim x true-(p:ℂ))=↑(1+(x-p)^2:ℝ) := by
    rw [Complex.ext_iff]
    simp only [mul_re,mul_im,sub_re,sub_im,ofReal_re,ofReal_im,rim,point_re,point_im]
    norm_num
    ring
  rw [inv_sub_inv (no_zero x false p) (no_zero x true p),he,Complex.ofReal_inv]
  rw [div_eq_mul_inv]
  congr 1
  simp [rim,point]
  ring

theorem divide_rim (f : ℂ → ℂ) (p x : ℝ) :
    boundary f p x=dslope f (p:ℂ) (rim x false)-dslope f (p:ℂ) (rim x true)+
      (2*I*f p)*(((1+(x-p)^2)⁻¹:ℝ):ℂ) := by
  rw [dslope_of_ne f (sub_ne_zero.mp (no_zero x false p)),
    dslope_of_ne f (sub_ne_zero.mp (no_zero x true p)),slope_def_field,slope_def_field,
    boundary]
  simp only [div_eq_mul_inv]
  linear_combination f p * rim_diff x p

theorem row_integral (p : ℝ) :
    Integrable (fun x : ℝ => (((1+(x-p)^2)⁻¹:ℝ):ℂ)) ∧
      (∫ x : ℝ,(((1+(x-p)^2)⁻¹:ℝ):ℂ))=(Real.pi:ℂ) := by
  have he : (∫ x : ℝ,(((1+(x-p)^2)⁻¹:ℝ):ℂ))=(Real.pi:ℂ) := by
    rw [integral_complex_ofReal,integral_sub_right_eq_self (fun y : ℝ => (1+y^2)⁻¹)]
    exact congrArg Complex.ofReal integral_univ_inv_one_add_sq
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by exact_mod_cast Real.pi_ne_zero)),he⟩

end UV.PairPlane.Diagonal

end

/-! On the positive-real-part domain the two-record resolvent
admits a direct holomorphic estimate. No complex extension of
the original probability measure is needed. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Metric
variable {z : ℂ} {L : ℝ}

theorem right_dist {v d : ℝ} (hv : 0<v) (hz : d≤z.re) :
    d≤‖z+(v:ℂ)‖ := by
  have h := Complex.re_le_norm (z+(v:ℂ))
  rw [add_re,ofReal_re] at h
  linarith

theorem right_cost (d : ℕ) (hL : 0<L) {a : ℝ} (ha : 0<a) (hz : a≤z.re) :
    Integrable (resolvent d L z) dt ∧ ‖PhiC d L z‖ ≤ mass d L/a := by
  have hm : ∀ᵐ v ∂dt,‖resolvent d L z v‖ ≤ b d L v/a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [resolvent,norm_div,Complex.norm_real,Real.norm_of_nonneg (b_range d L v).1]
    exact div_le_div_of_nonneg_left (b_range d L v).1 ha (right_dist hv hz)
  have hi := (b_int d hL).integrable.div_const a
  refine ⟨hi.mono' (by apply Measurable.aestronglyMeasurable;unfold resolvent;fun_prop) hm,?_⟩
  rw [PhiC,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
  have he := norm_integral_le_of_norm_le hi hm
  rw [integral_div,b_mass d hL] at he
  exact he

theorem right_diff (d : ℕ) (hL : 0<L) (hz : 0<z.re) :
    DifferentiableAt ℂ (PhiC d L) z := by
  let g (y : ℂ) (v : ℝ) := -(b d L v:ℂ)/(y+(v:ℂ))^2
  have hx := half_pos hz
  have hdist {v : ℝ} (hv : 0<v) {y : ℂ} (hy : y∈ball z (z.re/2)) :
      z.re/2 ≤ ‖y+(v:ℂ)‖ := by
    apply right_dist hv
    rw [mem_ball,dist_comm,dist_eq_norm] at hy
    have h := Complex.re_le_norm (z-y)
    rw [sub_re] at h
    linarith
  have hd : HasDerivAt (fun y => ∫ v,resolvent d L y v ∂dt)
      (∫ v,g z v ∂dt) z := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=resolvent d L) (F':=g) hx (.of_forall fun _ => by
        apply Measurable.aestronglyMeasurable;unfold resolvent;fun_prop)
      (right_cost d hL hz le_rfl).1 (by
        apply Measurable.aestronglyMeasurable;unfold g;fun_prop) ?_
      ((b_int d hL).integrable.div_const ((z.re/2)^2)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      intro y hy
      unfold g
      rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (b_range d L v).1,norm_pow]
      exact div_le_div_of_nonneg_left (b_range d L v).1 (by positivity)
        (pow_le_pow_left₀ hx.le (hdist hv hy) _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    intro y hy
    have hn := norm_pos_iff.mp (hx.trans_le (hdist hv hy))
    simpa only [g,resolvent,zero_mul,mul_one,zero_sub] using
      (hasDerivAt_const y (b d L v:ℂ)).div ((hasDerivAt_id' y).add_const (v:ℂ)) hn
  exact hd.differentiableAt.const_mul _

end UV.PairPlane.Diagonal

end

/-! Dimensionless spectral variable z, with physical mass m = 2a.
The open symbol is exactly L(m−i a z)F(m²+(a z)²). The same
positive mass that opens the gap controls both strip boundaries. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {a L : ℝ} {z : ℂ}

def squareMass (a : ℝ) (z : ℂ) := (a:ℂ)^2*(4+z^2)
def openNumerator (a : ℝ) (z : ℂ) := (a:ℂ)*(2-I*z)
def openSymbol (d : ℕ) (L a : ℝ) (z : ℂ) :=
  (L:ℂ)*openNumerator a z*F d L (squareMass a z)

theorem square_re (a : ℝ) (z : ℂ) :
    (squareMass a z).re=a^2*(4+z.re^2-z.im^2) := by
  simp [squareMass,pow_two]
  ring

theorem square_pos (a : ℝ) (hz : z∈band) : a^2≤(squareMass a z).re := by
  have hh : |z.im|≤1 := hz
  rw [square_re]
  exact le_mul_of_one_le_right (sq_nonneg _) (by
    nlinarith [sq_nonneg z.re,abs_le.mp hh |>.1,abs_le.mp hh |>.2])

theorem numerator_at (a : ℝ) (z : ℂ) :
    ‖openNumerator a z‖^2=a^2*((2+z.im)^2+z.re^2) := by
  rw [openNumerator,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp
  ring

theorem numerator_le (a : ℝ) (hz : z∈band) :
    ‖openNumerator a z‖^2≤ 2^2*‖squareMass a z‖ := by
  have hh : |z.im|≤1 := hz
  apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _))
  rw [numerator_at,square_re,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith [sq_nonneg z.re,abs_le.mp hh |>.1,abs_le.mp hh |>.2]) (sq_nonneg _)

theorem root_norm {w : ℂ} (hw : w≠0) : ‖Complex.exp (Complex.log w/2)‖^2=‖w‖ := by
  rw [← norm_pow,sq,← Complex.exp_add,add_halves,Complex.exp_log hw]

theorem open_frame (d : ℕ) (hL : 0<L) (ha : 0<a) : Frame (openSymbol d L a) := by
  have hp {z} (hz : z∈band) := (sq_pos_of_pos ha).trans_le (square_pos a hz)
  refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_,L*2*Real.exp (mass d L/a^2),?_⟩
  · have hc : DifferentiableAt ℂ (squareMass a) z := by unfold squareMass;fun_prop
    have hf : DifferentiableAt ℂ (F d L) (squareMass a z) := by
      have hl := Complex.differentiableAt_log (Or.inl (hp hz))
      exact (right_diff d hL (hp hz)).cexp.div ((hl.div_const 2).cexp) (Complex.exp_ne_zero _)
    exact DifferentiableAt.mul (by unfold openNumerator;fun_prop) (hf.comp z hc)
  intro z hz
  have hn := norm_pos_iff.mp ((hp hz).trans_le (Complex.re_le_norm _))
  have hs : ‖openNumerator a z‖≤2*‖Complex.exp (Complex.log (squareMass a z)/2)‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,root_norm hn]
    exact numerator_le a hz
  have he := (Complex.re_le_norm _).trans (right_cost d hL (sq_pos_of_pos ha) (square_pos a hz)).2
  rw [openSymbol,F,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hL.le,norm_div,
    norm_exp]
  have hx : 0<‖Complex.exp (Complex.log (squareMass a z)/2)‖ :=
    norm_pos_iff.mpr (Complex.exp_ne_zero _)
  rw [←mul_div_assoc,div_le_iff₀ hx]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hL.le)
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity))
  exact le_of_eq (by ring)

end UV.PairPlane.Diagonal

end

