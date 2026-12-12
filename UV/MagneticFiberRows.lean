import UV.ContinueFiveBallMagneticGram
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real UV.SectorPlane
open scoped Topology NNReal
namespace UV.MagneticFiber

/-- Single-site normal mode. The magnetic and two-leg heat cases use
γ = δ/3 and 2δ/3 respectively. -/
def mode (γ : ℝ) (n : ℕ) (x : ℝ) : ℝ := (1 - ((1+x^2)^γ)⁻¹)^n
def weight (n : ℕ) (s : ℝ) := exp (-s)*(s^n/n.factorial)

theorem measured_series (γ x s : ℝ) :
    HasSum (fun n => weight n s * mode γ n x) (exp (-s * (1+x^2)^(-γ))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ (s*(1-((1+x^2)^γ)⁻¹))).mul_left (exp (-s))
  rw [←Real.exp_eq_exp_ℝ,←Real.exp_add,show -s+s*(1-((1+x^2)^γ)⁻¹) = -s*(1+x^2)^(-γ) by
    rw [Real.rpow_neg (by positivity)]; ring] at h
  convert h using 1
  funext n
  unfold mode weight
  rw [mul_pow]
  ring

theorem weighted_decay (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ weight n s ∧ (1+s)*weight n s ≤ 2*((n:ℝ)+1) := by
  have hb (j : ℕ) : weight j s ≤ 1 := by
    rw [weight,exp_neg,inv_mul_le_iff₀ (exp_pos s),mul_one]
    exact pow_div_factorial_le_exp _ hs _
  have h1 : s*weight n s = (n+1:ℝ)*weight (n+1) s := by
    rw [weight,weight,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have := Nat.factorial_pos n
    field_simp
  refine ⟨by unfold weight; positivity,?_⟩
  linarith [hb n,mul_le_mul_of_nonneg_left (hb (n+1)) (show 0 ≤ (n:ℝ)+1 by positivity),
    Nat.cast_nonneg (α:=ℝ) n]

theorem mode_decay {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (x : ℝ) :
    ‖mode γ n x‖ ≤ (6*exp 1/((n:ℝ)+1)^3)*‖(1+x^2)^3‖ := by
  let r := (1+x^2)^γ
  have hr : 1 ≤ r := Real.one_le_rpow (by nlinarith) hg.1
  have hR : r ≤ 1+x^2 := (Real.rpow_le_rpow_of_exponent_le (by nlinarith : 1 ≤ 1+x^2) hg.2).trans_eq (Real.rpow_one _)
  have h0 : 0 < r := by linarith
  have h1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hd : (1-r⁻¹)^n ≤ exp (-(n:ℝ)*r⁻¹) := by
    rw [neg_mul,←mul_neg,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-r⁻¹)]) _
  let t := ((n:ℝ)+1)*r⁻¹
  have ht : t^3/6 ≤ exp t := by
    simpa [Nat.factorial] using pow_div_factorial_le_exp t (by unfold t; positivity) 3
  have he : t^3/6*exp (-(n:ℝ)*r⁻¹) ≤ exp 1 :=
    (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans (by
      rw [←exp_add,exp_le_exp]; unfold t; linarith)
  have hf : exp (-(n:ℝ)*r⁻¹) ≤ 6*exp 1/((n:ℝ)+1)^3*r^3 := by
    unfold t at he
    field_simp at he ⊢
    linarith
  change ‖(1-r⁻¹)^n‖ ≤ _
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _), Real.norm_of_nonneg (by positivity)]
  exact (hd.trans hf).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hR _) (by positivity))

abbrev law := gaussianReal 0 1

theorem gauss_cap : MemLp (fun x : ℝ => (1+x^2)^3) 2 law := by
  have h := integrable_pow_abs_of_integrable_exp_mul (μ:=law) (X:=fun x : ℝ => x)
    (one_ne_zero' ℝ) (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1)) 12
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
  apply (((integrable_const (1:ℝ)).add h).const_mul (2^6:ℝ)).mono' (by fun_prop)
  apply ae_of_all
  intro x
  simp only [norm_pow,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ 1+x^2 by positivity),
    ←pow_mul,Pi.add_apply]
  change (1+x^2)^6 ≤ 2^6*(1+|x|^12)
  rw [show |x|^12 = (x^2)^6 by rw [←sq_abs x, ←pow_mul]]
  rcases le_total (x^2) 1 with hx|hx
  · exact (pow_le_pow_left₀ (by positivity) (show 1+x^2 ≤ 2 by linarith) 6).trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith [pow_nonneg (sq_nonneg x) 6]))
  · have h' := pow_le_pow_left₀ (by positivity) (show 1+x^2 ≤ 2*x^2 by linarith) 6
    rw [mul_pow] at h'
    exact h'.trans (by gcongr; linarith)


theorem mode_mem {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    MemLp (mode γ n) 2 law := gauss_cap.of_le_mul (by apply Measurable.aestronglyMeasurable; unfold mode; fun_prop) (ae_of_all _ (mode_decay hg n))

abbrev normalMode {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :=
  (mode_mem hg n).toLp _

def budget := 6*exp 1*‖gauss_cap.toLp _‖

theorem mode_norm {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ‖normalMode hg n‖ ≤ budget / ((n:ℝ)+1)^3 := by
  rw [budget,mul_div_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(mode_mem hg n).coeFn_toLp,gauss_cap.coeFn_toLp] with x hx hx'
  rw [normalMode,hx,hx']
  exact mode_decay hg n x

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem integral_sq (w : Lp F 2 μ) : (∫ x, ‖w x‖^2 ∂μ) = ‖w‖^2 := by
  have h := congrArg Complex.re (L2.inner_def (𝕜 := ℂ) w w)
  change RCLike.re (inner ℂ w w) = RCLike.re (∫ x, inner ℂ (w x) (w x) ∂μ) at h
  rw [← integral_re (L2.integrable_inner w w)] at h
  simpa only [← @norm_sq_eq_re_inner ℂ] using h.symm

/-- Estimate a component before summing over normal modes. This also
establishes existence of the Bochner integral on the actual fibre. -/
theorem component (w : Lp F 2 μ) (f : X → ℂ) (g : X → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (h2 : Integrable (fun x => g x ^ 2) μ)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C*g x) :
    Integrable (fun x => f x • w x) μ ∧
    (∫ x, ‖f x • w x‖ ∂μ) ≤ C * Real.sqrt (∫ x, g x^2 ∂μ) * ‖w‖ := by
  have gm : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
    (by simpa only [Real.norm_eq_abs,sq_abs] using h2)
  have gi := (gm.integrable_mul (Lp.memLp w).norm).const_mul C
  have he : ∀ᵐ x ∂μ, ‖f x • w x‖ ≤ C*(g x*‖w x‖) := ae_of_all _ fun x => by
    rw [norm_smul,←mul_assoc]; gcongr; exact hC x
  have hsm : AEStronglyMeasurable (fun x => f x • w x) μ := (hf.stronglyMeasurable.smul (Lp.stronglyMeasurable w)).aestronglyMeasurable
  refine ⟨gi.mono' hsm he,(integral_mono_ae (gi.mono' hsm he).norm gi he).trans ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) (f:=g) (g:=fun x => ‖w x‖)
    Real.HolderConjugate.two_two (Eventually.of_forall hg0) (Eventually.of_forall fun x => norm_nonneg _)
    (by simpa using gm) (by simpa using (Lp.memLp w).norm)
  rw [integral_const_mul,mul_assoc]
  by_cases hc : 0 ≤ C
  · apply mul_le_mul_of_nonneg_left _ hc
    simpa only [Pi.mul_apply,Real.rpow_two,←Real.sqrt_eq_rpow,integral_sq,Real.sqrt_sq (norm_nonneg _)] using hh
  · have hz : ∀ x, g x = 0 := fun x => le_antisymm (le_of_not_gt fun h =>
      (mul_neg_of_neg_of_pos (lt_of_not_ge hc) h).not_ge ((norm_nonneg _).trans (hC x))) (hg0 x)
    simp [hz]

theorem weight_linear {t D : ℝ} (ht : 0 ≤ t) (hd : 0 < D) (n : ℕ) :
    (1+t)*weight n (D*t) ≤ (1+D⁻¹)*(2*((n:ℝ)+1)) := by
  obtain ⟨hw,h⟩ := weighted_decay n (mul_nonneg hd.le ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+D⁻¹))
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw
  have e : D⁻¹*(D*t) = t := inv_mul_cancel_left₀ hd.ne' t
  nlinarith [inv_pos.mpr hd]


open scoped ComplexConjugate
/-- Magnetic component in a transverse frame rotated by the unit curl.
The spectral label x carries the total normal momentum q x. -/
def photonFactor (L : ℝ) (p : X → ℝ) (n : ℕ) (c : Lp ℂ 2 μ) (x : X) : ℂ :=
  ((Real.sqrt (p x) * weight n (L*p x) : ℝ) : ℂ) * conj (c x)

def photoCap (L : ℝ) := 2*(1+L⁻¹)

theorem photon_component {L : ℝ} (hl : 0 < L) (p : X → ℝ) (hp : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (n : ℕ) (c : Lp ℂ 2 μ) (w : Lp F 2 μ) :
    Integrable (fun x => photonFactor L p n c x • w x) μ ∧
    (∫ x, ‖photonFactor L p n c x • w x‖ ∂μ) ≤ photoCap L * ((n:ℝ)+1)*‖c‖ * ‖w‖ := by
  have hc := (Lp.stronglyMeasurable c).measurable
  have h := component w (photonFactor L p n c) (fun x => ‖c x‖)
    (by unfold photonFactor weight; fun_prop) hc.norm (fun x => norm_nonneg _)
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp c).1).mp (Lp.memLp c)) (photoCap L*((n:ℝ)+1)) ?_
  · rwa [integral_sq,Real.sqrt_sq (norm_nonneg _)] at h
  intro x
  have h0 := hp0 x
  have hn := (weighted_decay n (mul_nonneg hl.le h0)).1
  rw [photonFactor,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),RCLike.norm_conj]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h : Real.sqrt (p x) ≤ 1+p x := by nlinarith [Real.sq_sqrt h0,sq_nonneg (Real.sqrt (p x)-1)]
  exact ((mul_le_mul_of_nonneg_right h hn).trans (weight_linear h0 hl n)).trans_eq (by unfold photoCap;ring)

abbrev pairLaw (μ : Measure X) := μ.prod (volume : Measure Spatial)
def pairFactor (D : ℝ) (t : X × Spatial → ℝ) (n : ℕ) (c : Lp ℂ 2 μ) (y : X × Spatial) : ℂ :=
  (weight n (D*t y) : ℂ) * conj (c y.1)

def pairCap (D : ℝ) := 4*(1+D⁻¹)*Real.sqrt (∫ k : Spatial, normalPhotonWeight 4 k)

theorem pair_component [SFinite μ] {D : ℝ} (hd : 0 < D) (t : X × Spatial → ℝ)
    (ht : Measurable t) (ht0 : ∀ y, ‖y.2‖^2 ≤ t y) (n : ℕ) (c : Lp ℂ 2 μ) (w : Lp F 2 (pairLaw μ)) :
    Integrable (fun y => pairFactor D t n c y • w y) (pairLaw μ) ∧
    (∫ y, ‖pairFactor D t n c y • w y‖ ∂pairLaw μ) ≤ pairCap D * ((n:ℝ)+1)*‖c‖ * ‖w‖ := by
  have hc := (Lp.stronglyMeasurable c).measurable
  let g := fun y : X × Spatial => ‖c y.1‖*normalPhotonWeight 2 y.2
  have ge : (fun y => g y ^ 2) = (fun y => ‖c y.1‖^2*normalPhotonWeight 4 y.2) := by
    ext y
    simp only [g,normalPhotonWeight,mul_pow,inv_pow,←pow_mul]
  have gi : Integrable (fun y => g y ^ 2) (pairLaw μ) := by
    rw [ge]
    exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp c).1).mp (Lp.memLp c)).mul_prod
      (normal_photon_weight_integrable volume (by rw [finrank_euclideanSpace_fin];decide))
  have h := component w (pairFactor D t n c) g (by unfold pairFactor weight; fun_prop)
    (by unfold g normalPhotonWeight; fun_prop) (by intro; unfold g normalPhotonWeight; positivity)
    gi (4*(1+D⁻¹)*((n:ℝ)+1)) ?_
  · rw [ge,integral_prod_mul (μ:=μ) (ν:=(volume : Measure Spatial)) (fun x => ‖c x‖^2) (normalPhotonWeight 4),integral_sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
    exact ⟨h.1,h.2.trans_eq (by unfold pairCap;ring)⟩
  intro y
  have h0 := (sq_nonneg _).trans (ht0 y)
  have hn := (weighted_decay n (mul_nonneg hd.le h0)).1
  rw [pairFactor,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,RCLike.norm_conj]
  unfold g normalPhotonWeight
  rw [mul_left_comm _ ‖c y.1‖,mul_comm _ ‖c y.1‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hs : (1+‖y.2‖)^2 ≤ 2*(1+t y) := by nlinarith [ht0 y,sq_nonneg (‖y.2‖-1)]
  linarith [mul_le_mul_of_nonneg_left hs hn, weight_linear h0 hd n]


def zeta2 := ∑' n : ℕ, 1/((n:ℝ)+1)^2

theorem zeta2_summable : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr
    ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide))

def bound (C : ℝ) := C*budget*zeta2

theorem bound_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ bound C := by
  have hz : 0 ≤ zeta2 := tsum_nonneg fun n => by positivity
  unfold bound budget
  positivity

omit [InnerProductSpace ℂ F] in
theorem mode_sum [CompleteSpace F] {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1)
    (U : Lp ℝ 2 law →ₗᵢ[ℝ] Lp ℂ 2 μ) (f : ℕ → F)
    {C W : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ W)
    (hf : ∀ n, ‖f n‖ ≤ C*((n:ℝ)+1)*‖U (normalMode hg n)‖ * W) :
    Summable (fun n => ‖f n‖) ∧ ‖∑' n, f n‖ ≤ bound C * W := by
  have h n : ‖f n‖ ≤ C*budget*W*(1/((n:ℝ)+1)^2) := by
    apply (hf n).trans
    rw [U.norm_map]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mode_norm hg n)
      (by positivity : 0 ≤ C*((n:ℝ)+1))) hw).trans_eq
    field_simp
  have hs := zeta2_summable.mul_left (C*budget*W)
  have hh := hs.of_nonneg_of_le (fun n => norm_nonneg _) h
  refine ⟨hh,((norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum h hs)).trans_eq ?_⟩
  rw [tsum_mul_left,bound,zeta2]
  ring

/-- The free spectral coordinates are arbitrary. Only Parseval and
the total normal momentum are used, with no regularity assumed of any
of the spectral wavefunctions. -/
structure Preparation (μ : Measure X) where
  L : ℝ
  positive : 0 < L
  δ : ℝ
  range : 0 < δ ∧ δ < 3/5
  q : X → Spatial
  meas : Measurable q
  U : Lp ℝ 2 law →ₗᵢ[ℝ] Lp ℂ 2 μ

namespace Preparation
variable (A : Preparation μ)

theorem gamma : A.δ/3 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith [A.range.1,A.range.2]
theorem gamma2 : 2*A.δ/3 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith [A.range.1,A.range.2]

def photo (P : Spatial) (w : Lp F 2 μ) (n : ℕ) :=
  ∫ x, photonFactor A.L (fun z => ‖P-A.q z‖) n (A.U (normalMode A.gamma n)) x • w x ∂μ

def heat (P : Spatial) (w : Lp F 2 (pairLaw μ)) (n : ℕ) :=
  ∫ y, pairFactor (A.L^2) (fun z => ‖z.2‖^2+‖P-A.q z.1-z.2‖^2) n
      (A.U (normalMode A.gamma2 n)) y • w y ∂pairLaw μ

theorem photo_bound [CompleteSpace F] (P : Spatial) (w : Lp F 2 μ) :
    Summable (fun n => ‖A.photo P w n‖) ∧ ‖∑' n, A.photo P w n‖ ≤ bound (photoCap A.L)*‖w‖ := by
  have hl := A.positive
  refine mode_sum A.gamma A.U _ (by unfold photoCap; positivity) (norm_nonneg _) fun n => ?_
  apply (norm_integral_le_integral_norm _).trans
  exact (photon_component hl _ (measurable_const.sub A.meas |>.norm)
    (fun _ => norm_nonneg _) _ _ _).2

theorem heat_bound [SFinite μ] [CompleteSpace F] (P : Spatial) (w : Lp F 2 (pairLaw μ)) :
    Summable (fun n => ‖A.heat P w n‖) ∧ ‖∑' n, A.heat P w n‖ ≤ bound (pairCap (A.L^2))*‖w‖ := by
  have hl := A.positive
  have hm := A.meas
  refine mode_sum A.gamma2 A.U _ (by unfold pairCap; positivity) (norm_nonneg _) fun n => ?_
  apply (norm_integral_le_integral_norm _).trans
  exact (pair_component (pow_pos hl 2) (fun z => ‖z.2‖^2+‖P-A.q z.1-z.2‖^2)
    (by fun_prop) (by intro; exact le_add_of_nonneg_right (sq_nonneg _)) _ _ _).2

end Preparation
end UV.MagneticFiber
