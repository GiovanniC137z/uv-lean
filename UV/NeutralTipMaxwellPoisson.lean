import UV.NeutralTipMaxwellChord
import UV.ContinueOrderedTorusGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! Poisson summation for the spatial heat kernel on the cubic three-torus.
The small-time image sum has physical lattice period 2π/d and includes the
zero image explicitly. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
open UV.SectorPlane
namespace UV.NeutralTipMaxwell

private theorem product_tsum {𝕜 : Type*} [RCLike 𝕜] (f : Fin 3 → ℤ → 𝕜)
    (hf : ∀ i,Summable (fun n => ‖f i n‖)) :
    Summable (fun k : OrderedHopWinding => ∏ i, f i (k i)) ∧
    (∑' k : OrderedHopWinding, ∏ i, f i (k i))=∏ i, ∑' n, f i n := by
  have hi (i) : Integrable (f i) Measure.count := integrable_count_iff.mpr (hf i)
  have hpi : Measure.pi (fun _ : Fin 3 => (Measure.count : Measure ℤ)) = Measure.count := by
    apply Measure.ext_of_singleton; intro k
    rw [← Set.univ_pi_singleton k,Measure.pi_pi,Set.univ_pi_singleton]; simp
  have h := Integrable.fintype_prod hi
  rw [hpi] at h
  refine ⟨Summable.of_norm (integrable_count_iff.mp h),?_⟩
  calc
    _ = ∫ k : OrderedHopWinding, ∏ i, f i (k i) ∂Measure.count := by
      simpa [Measure.real] using (integral_countable' h).symm
    _ = _ := by rw [← hpi,integral_fintype_prod_eq_prod]; simp_rw [integral_countable' (hi _)]
                simp [Measure.real]

private def axisWave (a b : ℝ) (n : ℤ) : ℂ :=
  (exp (-(a^2*(n:ℝ)^2)):ℂ)*Complex.exp (((b*(n:ℝ):ℝ):ℂ)*Complex.I)

private theorem axisWave_norm (a b : ℝ) (n : ℤ) :
    ‖axisWave a b n‖ = exp (-(a^2*(n:ℝ)^2)) := by
  simp only [axisWave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    Complex.norm_exp_ofReal_mul_I,mul_one]

/-- The reciprocal heat wave in one coordinate, including its complex
phase, equals the positive periodized Gaussian. -/
theorem axis_heat_poisson {a : ℝ} (ha : 0<a) (b : ℝ) :
    (∑' n : ℤ, axisWave a b n) =
      ((sqrt π/a * ∑' n : ℤ, exp (-((2*π*(n:ℝ)-b)/(2*a))^2)):ℝ) := by
  let q := a^2/π
  have hq : 0<q := by dsimp [q]; positivity
  let h := Complex.tsum_exp_neg_quadratic (a := (q:ℂ)) (by simpa using hq)
    (((b/(2*π):ℝ):ℂ)*Complex.I)
  have pre : 1/(q:ℂ)^(1/2:ℂ)=((sqrt π/a:ℝ):ℂ) := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←Complex.ofReal_cpow hq.le,←sqrt_eq_rpow]
    dsimp [q]
    rw [sqrt_div (sq_nonneg _),sqrt_sq ha.le]
    push_cast; field_simp
  have lhs (n : ℤ) : Complex.exp (-(π:ℂ)*q*n^2+2*π*(((b/(2*π):ℝ):ℂ)*Complex.I)*n) = axisWave a b n := by
    rw [axisWave,Complex.exp_add,Complex.ofReal_exp]
    congr 2 <;> dsimp [q] <;> push_cast <;> field_simp
  have rhs (n : ℤ) : Complex.exp (-(π:ℂ)/q*((n:ℂ)+Complex.I*(((b/(2*π):ℝ):ℂ)*Complex.I))^2) =
      ((exp (-((2*π*(n:ℝ)-b)/(2*a))^2)):ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    rw [mul_comm (((b/(2*π):ℝ):ℂ)) Complex.I,←mul_assoc Complex.I,Complex.I_mul_I,neg_one_mul]
    dsimp [q]; push_cast; field_simp; ring
  simp only [lhs,rhs,pre,←Complex.ofReal_tsum,Complex.ofReal_mul] at h ⊢
  exact h

def heatWave (d w : ℝ) (x : Spatial) (k : OrderedHopWinding) :=
  let p := orderedTorusMomentum (fun _ => d) k
  exp (-(w^2*‖p‖^2))*cos ⟪p,x⟫

def heatImage (d w : ℝ) (x : Spatial) (k : OrderedHopWinding) :=
  exp (-(‖orderedTorusMomentum (fun _ => 2*π/d) k-x‖^2)/(4*w^2))

private theorem axisImage_summable {A L : ℝ} (hA : 0<A) (hL : 0<L) (x : ℝ) :
    Summable (fun n : ℤ => exp (-((L*(n:ℝ)-x)/A)^2)) := by
  have hh := (UV.ExtendNativeHolonomy.normalWinding_gaussian_summable
    (show 0 < (L/A)^2/2 by positivity)).mul_left (exp ((x/A)^2))
  apply hh.of_nonneg_of_le (fun _ => (exp_pos _).le)
  intro n
  rw [←exp_add,exp_le_exp]
  rw [sub_div,mul_div_right_comm]
  nlinarith [sq_nonneg ((L/A)*(n:ℝ)-2*(x/A))]

/-- The complete three-dimensional reciprocal heat sum, including its
constant Fourier mode, equals the Gaussian winding sum at period 2π/d. -/
theorem heat_poisson_three {d w : ℝ} (hd : 0<d) (hw : 0<w) (x : Spatial) :
    Summable (heatImage d w x) ∧
      (∑' k, heatWave d w x k)=(sqrt π/(w*d))^3 * ∑' k, heatImage d w x k := by
  let F := fun (i : Fin 3) => axisWave (w*d) (d*x i)
  let G := fun (i : Fin 3) (n : ℤ) => exp (-(((2*π/d)*(n:ℝ)-x i)/(2*w))^2)
  have sF (i : Fin 3) : Summable (fun n => ‖F i n‖) := by
    simp only [F,axisWave_norm]
    exact UV.ExtendNativeHolonomy.normalWinding_gaussian_summable (sq_pos_of_pos (mul_pos hw hd))
  have sG (i : Fin 3) : Summable (fun n => ‖G i n‖) := by
    simp only [G,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact axisImage_summable (by positivity) (by positivity) _
  have part (i : Fin 3) : (∑' n, F i n) = ((sqrt π/(w*d)*(∑' n, G i n)):ℝ) := by
    rw [show (∑' n, F i n)=_ from axis_heat_poisson (mul_pos hw hd) (d*x i)]
    congr 2
    apply tsum_congr; intro n
    dsimp only [G]; congr 3; field_simp
  have coef (k : OrderedHopWinding) :
      (∏ i, F i (k i)) = ((exp (-(w^2*‖orderedTorusMomentum (fun _ => d) k‖^2)):ℝ):ℂ)*
        Complex.exp (((⟪orderedTorusMomentum (fun _ => d) k,x⟫):ℂ)*Complex.I) := by
    simp only [F,axisWave,Finset.prod_mul_distrib,←Complex.ofReal_prod,←Real.exp_sum,←Complex.exp_sum]
    congr 2
    · congr 1
      rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [orderedTorusMomentum,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,mul_pow]; ring
    · simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Complex.ofReal_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      simp only [orderedTorusMomentum,PiLp.toLp_apply]; push_cast; ring
  have img (k : OrderedHopWinding) : (∏ i, G i (k i)) = heatImage d w x k := by
    rw [heatImage,EuclideanSpace.norm_sq_eq]
    simp only [G,←Real.exp_sum,Finset.sum_div,←Finset.sum_neg_distrib,neg_div]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    simp only [orderedTorusMomentum,PiLp.sub_apply,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
    field_simp; ring
  have ps := product_tsum F sF
  have pg := product_tsum G sG
  have s := ps.1
  have val := congrArg Complex.re ps.2
  rw [Complex.re_tsum s] at val
  simp_rw [coef,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,part,←Complex.ofReal_prod,
    Complex.ofReal_re,Finset.prod_mul_distrib] at val
  have n : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  simp only [Finset.prod_const,n,←pg.2,img] at val
  exact ⟨pg.1.congr img,val⟩

end UV.NeutralTipMaxwell
