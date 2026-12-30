import UV.FermiCuspAverage
import UV.FermiAngleResponse

/-! Two differentiable extensions of the density on either side of
the origin. Only the zero Fourier mode changes from |θ| to ±θ. -/
noncomputable section
open Real MeasureTheory Set
namespace UV.Length

def chart (h c : ℝ) := Ioo (-1:ℝ) 1 ∩ {x : ℝ | |x| < h*c/2}
def baseLaw (h c l : ℝ) := l^(-(1/2):ℝ) * exp (-c*l-c4 h/l^4)
def fixedLaw (h c θ l : ℝ) := baseLaw h c l * exp (logTrace h l 0 θ)
def extended (h c s θ l : ℝ) :=
  baseLaw h c l * exp (stripped h l θ + logTerm (l*(s*θ/h)))
def rate (h l s θ : ℝ) :=
  (∫ t in Ioi (0:ℝ), residualD h l θ t) +
    exp (-(l*(s*θ/h))) * (-(l*s/h)) / (1+exp (-(l*(s*θ/h))))
def extensionD (h c s θ l : ℝ) := extended h c s θ l * rate h l s θ
def rateCap (h : ℝ) := residualPrice h + 1/h

theorem chart_open (h c : ℝ) : IsOpen (chart h c) :=
  isOpen_Ioo.inter (isOpen_lt continuous_abs continuous_const)

theorem chart_zero {h c : ℝ} (hh : 0 < h) (hc : 0 < c) : 0 ∈ chart h c := by
  exact ⟨by norm_num,by simp only [mem_setOf_eq,abs_zero]; positivity⟩

theorem base_integrable {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    IntegrableOn (baseLaw h c) (Ioi 0) := by
  have e : baseLaw h c = law h c 1 0 0 := by
    funext l
    simp [baseLaw,law,logWeight]
    ring_nf
    simp
  rw [e]
  exact law_int hh hc zero_lt_one zero_le_one 0

theorem extension_agrees {s θ : ℝ} (he : s*θ = |θ|) (h c : ℝ) :
    extended h c s θ = fixedLaw h c θ := by
  funext l
  simp [extended,stripped,he,fixedLaw]

theorem extension_derivative {h l θ : ℝ} (hh : 0 < h) (hl : 0 < l) (c s : ℝ)
    (hθ : θ ∈ chart h c) :
    HasDerivAt (fun x => extended h c s x l) (extensionD h c s θ l) θ := by
  have D : HasDerivAt (fun x => logTerm (l*(s*x/h)))
      (exp (-(l*(s*θ/h))) * (-(l*s/h))/(1+exp (-(l*(s*θ/h))))) θ := by
    have e := ((((hasDerivAt_id' θ).const_mul s).div_const h).const_mul l).neg.exp.const_add 1
    convert e.log (by positivity) using 1
    simp only [mul_one,Pi.neg_apply]
    ring
  convert ((stripped_deriv hh hl hθ.1).1.add D).exp.const_mul (baseLaw h c l) using 1
  simp only [extensionD,extended,rate,Pi.add_apply,mul_assoc]

theorem extension_zero (h c s l : ℝ) :
    extensionD h c s 0 l = (-(s/h)/2) * (fixedLaw h c 0 l * l) := by
  unfold extensionD
  rw [extension_agrees (show s*0 = |(0:ℝ)| by simp)]
  simp [rate,residualD_zero]
  ring

theorem rate_bound {h l s θ : ℝ} (hh : 0 < h) (hl : 0 < l) (hs : |s| = 1)
    (hθ : θ ∈ Ioo (-1:ℝ) 1) : ‖rate h l s θ‖ ≤ l*rateCap h := by
  unfold rate rateCap
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add (stripped_deriv hh hl hθ).2 ?_)
  rw [norm_div,norm_mul,norm_neg,norm_div,norm_mul,norm_of_nonneg (exp_pos _).le,
    norm_of_nonneg (by positivity : 0 ≤ 1+exp (-(l*(s*θ/h)))),norm_of_nonneg hl.le,
    norm_of_nonneg hh.le,norm_eq_abs,hs,mul_one,show l*(1/h)=l/h by ring]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [div_pos hl hh]

end UV.Length
