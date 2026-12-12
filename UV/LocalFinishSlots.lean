import UV.LocalFinishLaws
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The common-record sine observable and the measured Poisson gas. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate

private theorem gaussian_cos {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (X : Ω → ℝ) (mX : Measurable X) {s : ℝ} (hs : 0≤s)
    (law : ν.map X = gaussianReal 0 (Real.toNNReal s)) (e : ℝ) :
    (∫ y,cos (e*X y) ∂ν) = exp (-(s*e^2/2)) := by
  rw [←integral_map mX.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => cos (e*x)) (ν.map X) by fun_prop),law]
  have hf : Integrable (fun x : ℝ => Complex.exp ((e:ℂ)*x*Complex.I))
      (gaussianReal 0 (Real.toNNReal s)) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact .of_forall fun x => by rw [←Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have eq := integral_re hf
  change (∫ x : ℝ, (Complex.exp ((e:ℂ)*x*Complex.I)).re ∂gaussianReal 0 (Real.toNNReal s)) =
    (∫ x : ℝ, Complex.exp ((e:ℂ)*x*Complex.I) ∂gaussianReal 0 (Real.toNNReal s)).re at eq
  rw [←charFun_apply_real,charFun_gaussianReal] at eq
  simp only [←Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re] at eq
  rw [eq]
  have h : (e:ℂ)*(↑(0:ℝ))*Complex.I - (↑((Real.toNNReal s:ℝ)):ℂ)*(e:ℂ)^2/2=
      ((-(s*e^2/2):ℝ):ℂ) := by rw [Real.coe_toNNReal _ hs]; push_cast; ring
  rw [Complex.ofReal_mul,h,←Complex.ofReal_exp,Complex.ofReal_re]

private theorem double_sine {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure I) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : I → Ω → ℝ) (mX : Measurable (Function.uncurry X)) (e : ℝ) :
    (∫ y, (∫ i,sin (e*X i y) ∂μ)^2 ∂ν) =
    ∫ i, ∫ j, ∫ y,sin (e*X i y)*sin (e*X j y) ∂ν ∂μ ∂μ := by
  let F := fun i y => sin (e*X i y)
  let A := fun y => ∫ i, F i y ∂μ
  have me : Measurable (Function.uncurry F) := Real.continuous_sin.measurable.comp (mX.const_mul e)
  have hi : Integrable (Function.uncurry F) (μ.prod ν) :=
    (integrable_const (1:ℝ)).mono' me.aestronglyMeasurable (.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
  have swap (a : Ω → ℝ) (ia : Integrable a ν) :
      (∫ y, a y*A y ∂ν) = ∫ i, ∫ y, a y*F i y ∂ν ∂μ := by
    have ii : Integrable (Function.uncurry (fun i y => a y*F i y)) (μ.prod ν) := by
      apply (ia.norm.comp_snd (μ:=μ)).mono'
      · exact (ia.aestronglyMeasurable.comp_snd.mul me.aestronglyMeasurable)
      exact .of_forall fun p => by
        change ‖a p.2*F p.1 p.2‖ ≤ ‖a p.2‖
        rw [norm_mul,Real.norm_eq_abs (F _ _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
    rw [integral_integral_swap (f:=fun i y => a y*F i y) ii]
    simp_rw [integral_const_mul]; rfl
  change (∫ y,A y^2 ∂ν) = _
  simp only [sq]
  rw [swap A hi.integral_prod_right]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with i hi'
  exact (integral_congr_ae (.of_forall fun y => mul_comm (A y) (F i y))).trans (swap (F i) hi')

private theorem joint_pair {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : I → Ω → ℝ) (mX : Measurable (Function.uncurry X)) (V e : ℝ) (C : I → I → ℝ)
    (ps : ∀ i j, 0≤V+C i j) (pd : ∀ i j, 0≤V-C i j)
    (sumLaw : ∀ i j, ν.map (fun y => X i y+X j y) =
      gaussianReal 0 (Real.toNNReal (2*(V+C i j))))
    (diffLaw : ∀ i j, ν.map (fun y => X i y-X j y) =
      gaussianReal 0 (Real.toNNReal (2*(V-C i j)))) :
    ∀ i j, (∫ y,sin (e*X i y)*sin (e*X j y) ∂ν) =
      exp (-(e^2*V))*sinh (e^2*C i j) := by
  let f := fun y i j => sin (e*X i y)*sin (e*X j y)
  have fld (i) : Measurable (X i) := mX.comp (measurable_const.prodMk measurable_id)
  intro i j
  have ci (g : Ω→ℝ) (mg : Measurable g) : Integrable (fun y => cos (e*g y)) ν := by
    apply (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    exact .of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  have sub : Measurable (fun y => X i y-X j y) := (fld i).sub (fld j)
  have add : Measurable (fun y => X i y+X j y) := (fld i).add (fld j)
  have h : (fun y => f y i j) = fun y =>
      (cos (e*(X i y-X j y))-cos (e*(X i y+X j y)))/2 := by
    funext y
    rw [mul_sub,mul_add,cos_sub,cos_add]; unfold f; ring
  change (∫ y, f y i j ∂ν) = _
  rw [h,integral_div,integral_sub (ci _ (show Measurable (fun y => X i y-X j y) from sub))
      (ci _ (show Measurable (fun y => X i y+X j y) from add)),
    gaussian_cos ν _ sub (mul_nonneg (by norm_num) (pd i j)) (diffLaw i j),
    gaussian_cos ν _ add (mul_nonneg (by norm_num) (ps i j)) (sumLaw i j),sinh_eq]
  rw [mul_div_assoc',mul_sub (exp _),←exp_add,←exp_add]
  ring_nf

/-- The assumptions are precisely the centered Gaussian laws of the
sum and difference of two holonomies at one Maxwell cutoff. -/
theorem coherent {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure I) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : I → Ω → ℝ) (mX : Measurable (Function.uncurry X)) (V e : ℝ) (C : I → I → ℝ)
    (ps : ∀ i j, 0≤V+C i j) (pd : ∀ i j, 0≤V-C i j)
    (sumLaw : ∀ i j, ν.map (fun y => X i y+X j y) =
      gaussianReal 0 (Real.toNNReal (2*(V+C i j))))
    (diffLaw : ∀ i j, ν.map (fun y => X i y-X j y) =
      gaussianReal 0 (Real.toNNReal (2*(V-C i j)))) :
    (∫ y, (∫ i,sin (e*X i y) ∂μ)^2 ∂ν) =
      exp (-(e^2*V)) * ∫ i,∫ j,sinh (e^2*C i j) ∂μ ∂μ := by
  rw [double_sine μ ν X mX e]
  simp_rw [joint_pair ν X mX V e C ps pd sumLaw diffLaw,integral_const_mul]

/-- Remove the common path phase, leaving the closed holonomy θ. -/
def slot (κ : ℂ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z := κ*(Complex.exp (θ*Complex.I)-1)
  !![1,conj z;z,1]

theorem slot_det (κ : ℂ) (θ : ℝ) :
    (slot κ θ).det = ((1-‖κ‖^2*(2-2*cos θ):ℝ):ℂ) := by
  let z := κ*(Complex.exp (θ*Complex.I)-1)
  change Matrix.det !![1,conj z;z,1] = _
  rw [Matrix.det_fin_two]
  change (1:ℂ)*1-conj z*z=_
  rw [one_mul,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  unfold z
  rw [norm_mul,mul_pow,←Complex.normSq_eq_norm_sq (Complex.exp _ - 1),
    Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,
    Complex.normSq_one,map_one,mul_one,Complex.exp_ofReal_mul_I_re]
  norm_num

/-- μ is the normalized joint center and mark law in a region of volume V.
The conditioned n-center distribution is the product measure. -/
def gas {I : Type*} [MeasurableSpace I] (μ : Measure I) (κ : ℂ) (θ : I → ℝ) (m : ℝ) :=
  ∑' n : ℕ,exp (-m)*m^n/n.factorial*
    ∫ x : Fin n → I, ∏ i,((slot κ (θ (x i))).det).re ∂Measure.pi (fun _ => μ)

theorem measured_gas {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (κ : ℂ) (θ : I → ℝ) (me : Measurable θ) (V L : ℝ) :
    -log (gas μ κ θ (V/L^4)) =
    1/L^4*(V*∫ i,‖κ‖^2*(2-2*cos (θ i)) ∂μ) := by
  let g := fun i => ‖κ‖^2*(2-2*cos (θ i))
  have hi : Integrable g μ := by
    apply (integrable_const (‖κ‖^2*4)).mono' (by
      apply Measurable.aestronglyMeasurable; unfold g; fun_prop)
    exact .of_forall fun i => by
      rw [Real.norm_eq_abs,abs_le]
      unfold g
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (θ i)) (sq_nonneg ‖κ‖),
        mul_le_mul_of_nonneg_left (neg_one_le_cos (θ i)) (sq_nonneg ‖κ‖)]
  let m := V/L^4
  let c := 1-∫ i,g i ∂μ
  have he (n : ℕ) : (∫ x : Fin n → I, ∏ i,((slot κ (θ (x i))).det).re
      ∂Measure.pi (fun _ => μ)) = c^n := by
    simp only [slot_det,Complex.ofReal_re]
    rw [integral_fintype_prod_eq_prod (fun _ i => 1-g i)]
    simp [integral_sub (integrable_const (1:ℝ)) hi,c]
  have hp : gas μ κ θ m = exp (-m+m*c) := by
    unfold gas
    simp_rw [he]
    rw [exp_add,show exp (m*c) = ∑' n : ℕ,(m*c)^n/n.factorial by
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div],←tsum_mul_left]
    apply tsum_congr
    intro n
    rw [mul_pow]; ring
  rw [hp,log_exp]
  unfold m c g
  ring

end UV.LocalLaws
