import UV.HeatLinkGaussianShift
import UV.ZeroStanding

/-! Gaussian translation before the harmonic readout. The
factor two in the score comes from the variance of each coordinate,
which is one half in this sampling convention. -/

noncomputable section
open MeasureTheory Real Filter UV.NextCurvatureLaw UV.HeatLinkMaxwell
open UV.ContinueCurvatureGaussian UV.HeatLinkProbe
open scoped ContDiff Topology
namespace UV.MaxwellTranslation

local notation "P" => commonGaussian 4
local notation "Slot" => ModeSlot 4
variable (h : Sample) (L : Sample → ℝ) (W : Sample → ℂ)

structure Score : Prop where
  measurable : Measurable L
  square : Summable (fun i => h i^2)
  limit : ∀ᵐ X ∂P, Tendsto (fun r : ℝ => finiteLinear (readoutSlots r) h X) atTop (𝓝 (L X/2))

structure Bounded : Prop where
  measurable : Measurable W
  bound : ∃ K : ℝ, ∀ X, ‖W X‖ ≤ K

def translate (t : ℝ) (X : Sample) : Sample := fun i => X i+t*h i

def density (t : ℝ) (X : Sample) := exp (t * L X-t^2*shiftNorm h)

theorem translate_meas (t : ℝ) : Measurable (translate h t) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).add_const _

variable (hl : Score h L) (hw : Bounded W)

include hl

theorem translation (t : ℝ) :
    (commonGaussian 4).map (translate h t) =
      (commonGaussian 4).withDensity (fun X => ENNReal.ofReal (density h L t X)) := by
  let g : Sample := fun i => t*h i
  have h₂ : Summable (fun i => g i^2) := by simpa only [g,mul_pow] using hl.square.mul_left (t^2)
  have ht : ∀ᵐ X ∂P, Tendsto (fun r : ℝ => finiteLinear (readoutSlots r) g X) atTop
      (𝓝 (t*(L X/2))) := by
    filter_upwards [hl.limit] with X hx
    simpa only [finiteLinear,g,mul_assoc,Finset.mul_sum] using hx.const_mul t
  have hu := gaussian_translation g h₂ _ ((hl.measurable.div_const 2).const_mul t) ht
  have he : shiftNorm g = t^2*shiftNorm h := by simp only [shiftNorm,g,mul_pow,tsum_mul_left]
  have he' (x : ℝ) : 2*(t*(x/2))=t*x := by ring
  simpa only [translate,shiftDensity,density,he,he'] using hu

theorem score_exp (c : ℝ) :
    Integrable (fun X => exp (c*|L X|)) P := by
  have h₂ : Summable (fun i => (2*h i)^2) := by simpa only [mul_pow] using hl.square.mul_left (2^2)
  have ht : ∀ᵐ X ∂P, Tendsto (fun r : ℝ =>
      finiteLinear (readoutSlots r) (fun i => 2*h i) X) atTop (𝓝 (L X)) := by
    filter_upwards [hl.limit] with X hx
    simpa only [finiteLinear,mul_assoc,Finset.mul_sum,show 2*(L X/2) = L X by ring] using hx.const_mul 2
  exact gaussian_exp_abs hl.measurable (gaussian_of_aemeasurable_cutoff_limit
    readoutSlots readoutSlots_cofinal _ _ hl.measurable h₂ ht) c

include hw

theorem score_cap (c : ℝ) :
    Integrable (fun X => ‖W X‖ * exp (c*|L X|)) P := by
  obtain ⟨K,hK⟩ := hw.bound
  apply ((score_exp h L hl c).const_mul K).mono'
    (hw.measurable.norm.aestronglyMeasurable.mul (score_exp h L hl c).aestronglyMeasurable)
  apply ae_of_all
  intro X
  rw [Pi.mul_apply,Real.norm_of_nonneg (by positivity : 0 ≤ ‖W X‖*exp (c*|L X|))]
  exact mul_le_mul_of_nonneg_right (hK X) (exp_pos _).le

def moment (n : ℕ) (t : ℝ) := ∫ X, marked W L n t X ∂P

theorem score_derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (moment L W n) (moment L W (n+1) t) t :=
  (marked_hasDerivAt hw.measurable.aestronglyMeasurable hl.measurable
    (fun c _ => score_cap h L W hl hw c) n (t:ℂ)).comp_ofReal

theorem moment_shift (t : ℝ) :
    moment L W 0 t = Complex.exp ((t:ℂ)^2*shiftNorm h) * ∫ X, W (translate h t X) ∂P := by
  have hd : Measurable (fun X => ENNReal.ofReal (density h L t X)) :=
    (((hl.measurable.const_mul t).sub_const _).exp).ennreal_ofReal
  rw [←integral_map (translate_meas h t).aemeasurable hw.measurable.aestronglyMeasurable,
    translation h L hl,integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro X
  dsimp only
  rw [ENNReal.toReal_ofReal (by exact (exp_pos _).le : 0 ≤ density h L t X),
    Complex.real_smul,density,Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_pow,←mul_assoc,←Complex.exp_add,
    show (t:ℂ)^2*shiftNorm h + ((t:ℂ)*L X-(t:ℂ)^2*shiftNorm h) = (t:ℂ)*L X by ring]
  simp [marked,mul_comm]

end UV.MaxwellTranslation