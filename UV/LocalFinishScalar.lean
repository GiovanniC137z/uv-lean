import UV.LocalFinishSlots
import UV.LocalFinishStopping

/-! Tested scalar consequences of the spectral and link representations. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real Filter
open scoped ENNReal Topology ComplexConjugate

theorem pair_simplify (p : ℝ) {s : ℝ} (hs : 0<s) :
    let D := √(p^2+s)
    1+2*D^2/s-2*p*(D+p)/s=3-2*p*D/s := by
  intro D
  have hd : D^2=p^2+s := sq_sqrt (by positivity)
  rw [hd]
  field_simp
  ring

theorem energy_floor {V : Type*} [NormedAddCommGroup V] {ι : Type*}
    (S : Finset ι) (k : ι → V) (m : ι → ℝ) :
    √(‖∑ i ∈ S, k i‖^2+(∑ i ∈ S, m i)^2) ≤
      ∑ i ∈ S, √(‖k i‖^2+(m i)^2) := by
  let f : ι → EuclideanSpace ℝ (Fin 2) := fun i => !₂[‖k i‖,m i]
  have he : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = √((x 0)^2+(x 1)^2) := by
    intro x
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
    simp
  have hsum (i : Fin 2) : (∑ j ∈ S,f j) i = ∑ j ∈ S,(f j) i := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,PiLp.add_apply,ih]
  have h := norm_sum_le S f
  rw [he,hsum,hsum] at h
  simp_rw [he] at h
  have h0 (i : ι) : f i 0 = ‖k i‖ := rfl
  have h1 (i : ι) : f i 1 = m i := rfl
  simp only [h0,h1] at h
  refine le_trans ?_ h
  apply Real.sqrt_le_sqrt
  gcongr
  exact norm_sum_le S k

theorem band_laplace (μ : Measure ℝ) {t a : ℝ} (ht : 0≤t) :
    ENNReal.ofReal (exp (-(t*a))) * μ (Icc 0 a) ≤
      ∫⁻ x, ENNReal.ofReal (exp (-(t*x))) ∂μ := by
  rw [←setLIntegral_const]
  apply le_trans _ (setLIntegral_le_lintegral (Icc 0 a) _)
  exact setLIntegral_mono' measurableSet_Icc fun x hx =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx.2 ht)))

theorem two_atoms {z m : ℂ} (hp : z+m≠0) (hn : z-m≠0) :
    3/(4*(z+m))+1/(4*(z-m))=(z-m/2)/(z^2-m^2) := by
  rw [sq_sub_sq]
  field_simp
  ring

theorem boundary_fraction (G : ℂ) (L : ℝ) :
    (G / (1 + (L:ℂ)^2*G)).im / π = G.im / (π * ‖1+(L:ℂ)^2*G‖^2) := by
  rw [Complex.div_im,Complex.normSq_eq_norm_sq]
  generalize ‖1+(L:ℂ)^2*G‖^2 = r
  rw [←Complex.ofReal_pow]
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

theorem spectral_kernel (μ : Measure ℝ) {X : ℝ} (hx : 0<X)
    (h : ∀ᵐ s ∂μ, 0<s) :
    -(∫ s, 1/(X+s) ∂μ)/X = ∫ s, (1/s)*(1/(X+s)-1/X) ∂μ := by
  rw [←integral_neg,←integral_div]
  apply integral_congr_ae
  filter_upwards [h] with s hs
  field_simp
  ring

theorem first_moment (μ : Measure ℝ) [IsFiniteMeasure μ] {X : ℝ} (hx : 0<X)
    (h : ∀ᵐ s ∂μ, 0≤s) :
    (∫ s, s/(X+s) ∂μ) = μ.real univ - X * ∫ s, 1/(X+s) ∂μ := by
  have hi : Integrable (fun s => 1/(X+s)) μ := by
    apply (integrable_const (1/X)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [h] with s hs
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hx (by linarith)
  have hc : (∫ _s, (1:ℝ) ∂μ) = μ.real univ := by simp
  rw [←hc,←integral_const_mul,←integral_sub (integrable_const _) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards [h] with s hs
  field_simp
  ring

theorem loop_phase (x y : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-Complex.exp ((y:ℂ)*Complex.I)‖^2 =
      2-2*cos (x-y) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I,
    ←Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,←Complex.exp_add,
    ←sub_eq_add_neg,←sub_mul,←Complex.ofReal_sub,Complex.exp_ofReal_mul_I_re]
  ring

theorem portal_inverse {X b : ℝ} (hx : 0<X) (hb : 0<b) :
    let d := 1/2*(1/X + 1/(X+2*b))
    let e := b/(X*(X+2*b))
    !![X+b,-b;-b,X+b] * !![d,e;e,d] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro d e
  unfold d e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem coupling_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) {g : ℝ} (hg : 0<g) :
    (∫ x in Ioi 0, f x ∂Measure.dirac g) = f g := by
  rw [setIntegral_dirac,if_pos (show g ∈ Ioi 0 from hg)]


private theorem exp_upper {x : ℝ} (hx : 0≤x) : exp (-x) ≤ 1-x+x^2/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
  nlinarith [mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx) h,
    sq_nonneg (x^2)]

theorem step_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : ∀ᵐ x ∂μ,0≤f x)
    (hi : Integrable f μ) (h2 : Integrable (fun x => f x^2) μ) :
    log (∫ x, exp (-f x) ∂μ) + (∫ x,f x ∂μ) ∈ Icc 0 ((∫ x,f x^2 ∂μ)/2) := by
  have hq : Integrable (fun x => exp (-(f x))) μ := by
    apply (integrable_const (1:ℝ)).mono' (continuous_exp.comp_aestronglyMeasurable hi.aestronglyMeasurable.neg)
    filter_upwards [hf] with x hx
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hj : exp (-(∫ x,f x ∂μ)) ≤ ∫ x, exp (-f x) ∂μ := by
    rw [←integral_neg]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (.of_forall (fun _ => trivial)) hi.neg hq
  have hpos := lt_of_lt_of_le (exp_pos _) hj
  refine ⟨by linarith [(le_log_iff_exp_le hpos).mpr hj],?_⟩
  have he : (∫ x, exp (-f x) ∂μ) ≤ ∫ x, (1-f x)+(f x)^2/2 ∂μ := by
    apply integral_mono_ae hq (((integrable_const _).sub hi).add (h2.div_const 2))
    filter_upwards [hf] with x hx
    exact exp_upper hx
  rw [integral_add (show Integrable (fun x => 1-f x) μ from (integrable_const _).sub hi)
    (h2.div_const _),integral_sub (integrable_const _) hi,integral_div] at he
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at he
  linarith [log_le_sub_one_of_pos hpos]

theorem harmonic_floor {a b S c C : ℝ} (ha : 0<a) (hb : 0<b)
    (hs : 0<S) (hC : 0<C) (hc : 0<c) (v : ℝ → ℝ)
    (hi : IntegrableOn (fun r => (v r)^2) (Icc (a*S) (b*S)))
    (hl : c*S ≤ C * ∫ r in Icc (a*S) (b*S), (v r)^2) :
    0<c/(C*b) ∧ c/(C*b) ≤ ∫ r in Icc (a*S) (b*S), (v r)^2/r := by
  have hm : IntegrableOn (fun r => (v r)^2/r) (Icc (a*S) (b*S)) := by
    simp_rw [div_eq_mul_inv]
    apply (hi.div_const (a*S)).mono' (hi.aestronglyMeasurable.mul
      (Measurable.aestronglyMeasurable (by fun_prop)))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have h : 0<r := lt_of_lt_of_le (by positivity) hr.1
    change ‖(v r)^2 * r⁻¹‖ ≤ (v r)^2/(a*S)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hr.1
  have h : (∫ r in Icc (a*S) (b*S), (v r)^2/(b*S)) ≤
      ∫ r in Icc (a*S) (b*S), (v r)^2/r := by
    apply integral_mono_ae (hi.div_const _) hm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact div_le_div_of_nonneg_left (sq_nonneg _) (lt_of_lt_of_le (by positivity) hr.1) hr.2
  refine ⟨by positivity,le_trans ?_ h⟩
  rw [integral_div]
  field_simp
  linarith

theorem emitted_polarization (p D s : ℝ) (j : ℂ) :
    ‖(p:ℂ)*(D*j/s)+p*(p*j/s)‖^2 = p^2*(D+p)^2*‖j‖^2/s^2 := by
  rw [show (p:ℂ)*(D*j/s)+p*(p*j/s)=(p:ℂ)*(D+p)*j/s by ring,
    norm_div,norm_mul,norm_mul,Complex.norm_real,←Complex.ofReal_add,
    Complex.norm_real,Complex.norm_real]
  simp [Real.norm_eq_abs,div_pow,mul_pow]

theorem front_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E k : Ω → ℝ) (t : ℝ) (h : 2 * (∫ x, sin (E x*t)*cos (t*k x) ∂μ) = 0) :
    (∫ x, sin (t*(E x+k x))+sin (t*(E x-k x)) ∂μ) = 0 := by
  rw [←h,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_add,mul_sub,sin_add,sin_sub,mul_comm (E x)]
  ring

theorem wound_majorant {ι : Type*} [Fintype ι] (d E : ι → ℝ)
    (i : ι) {m W r : ℝ} (hm : 0<m) (hE : ∀ j,m ≤ E j)
    (hw : W ≤ ∑ j, |d j|) (hl : W/r ≤ |d i|) :
    (∏ j,exp (-(E j*|d j|))) ≤
      exp (-(W/r * E i/2))*exp (-(m*(∑ j,|d j|)/4))*exp (-(m*W/4)) := by
  rw [←exp_sum,←exp_add,←exp_add,exp_le_exp,Finset.sum_neg_distrib]
  have h : W/r * E i ≤ ∑ j, E j*|d j| := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hl (hm.le.trans (hE i))).trans
      (Finset.single_le_sum (f:=fun j => E j*|d j|) (fun j _ =>
        mul_nonneg (hm.le.trans (hE j)) (abs_nonneg _)) (Finset.mem_univ _))
  have b : m*(∑ j,|d j|) ≤ ∑ j, E j*|d j| := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hE j) (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hw hm.le]

end UV.LocalLaws
