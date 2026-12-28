import UV.ZeroShiftScore
import UV.ZeroChargeGrowth

/-! Two exact integrations by parts. Subtracting the square of
the interacting one-point function is essential. Both derivatives
use the same partition function. -/

noncomputable section
open MeasureTheory Real Filter UV.NextCurvatureLaw UV.HeatLinkMaxwell
open UV.ContinueCurvatureGaussian UV.HeatLinkProbe
open scoped ContDiff Topology
namespace UV.MaxwellTranslation

local notation "P" => commonGaussian 4
local notation "Slot" => ModeSlot 4
variable (h : Sample) (L : Sample → ℝ) (W : Sample → ℂ)

open UV.ChargeGrowth

def connected (G : ℝ → ℂ) :=
  iteratedDeriv 2 G 0 / G 0 - (iteratedDeriv 1 G 0 / G 0)^2

def variance :=
  moment L W 2 0 / moment L W 0 0 - (moment L W 1 0 / moment L W 0 0)^2

theorem unweighted (n : ℕ) :
    moment L (fun _ => 1) n 0 = ((∫ X, (L X)^n ∂P : ℝ):ℂ) := by
  simp only [moment,marked,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
    one_mul,←Complex.ofReal_pow,integral_complex_ofReal]

variable (hl : Score h L) (hw : Bounded W)
  {a c : ℝ} (mean : (∫ X,L X ∂P)=0) (sq : (∫ X,L X^2 ∂P)=a)
  (G : ℝ → ℂ) (hg : ContDiff ℝ ∞ G)
  (hs : ∀ t, (∫ X, W (translate h t X) ∂P) = G (c*t))

include hl hw hs

theorem shifted_moment (t : ℝ) :
    moment L W 0 t = moment L (fun _ => 1) 0 t * G (c*t) := by
  have h1 : Bounded (fun _ => 1) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  rw [moment_shift h L W hl hw,moment_shift h L _ hl h1,hs]
  simp

include hg

omit hl hw hs in
theorem probe_chain (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => iteratedDeriv n G (c*r))
      ((c:ℂ)*iteratedDeriv (n+1) G (c*t)) t := by
  have h := (diff_at_order hg n (c*t)).hasDerivAt.scomp t
    ((hasDerivAt_id' t).const_mul c)
  simpa only [Function.comp_def,mul_one,Complex.real_smul,iteratedDeriv_succ] using h

theorem shifted_first (t : ℝ) :
    moment L W 1 t = moment L (fun _ => 1) 1 t * G (c*t) +
      moment L (fun _ => 1) 0 t * ((c:ℂ)*iteratedDeriv 1 G (c*t)) := by
  have h1 : Bounded (fun _ => 1) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  have hu := probe_chain (c:=c) G hg 0 t
  rw [iteratedDeriv_zero] at hu
  have hd := (score_derivative h L (fun _ => 1) hl h1 0 t).mul hu
  exact (score_derivative h L W hl hw 0 t).unique
    (hd.congr_of_eventuallyEq (.of_forall fun u => shifted_moment h L W hl hw G hs u))

include mean sq

theorem exact_variance (hz : G 0 ≠ 0) :
    variance L W = (a:ℂ) + (c:ℂ)^2 * connected G := by
  have h1 : Bounded (fun _ => 1) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  have h₀ : moment L (fun _ => 1) 0 0 = 1 := by simp [unweighted]
  have h₁ : moment L (fun _ => 1) 1 0 = 0 := by simp [unweighted,mean]
  have h₂ : moment L (fun _ => 1) 2 0 = (a:ℂ) := by rw [unweighted,sq]
  have u := probe_chain (c:=c) G hg 0 0
  rw [iteratedDeriv_zero] at u
  have du := (score_derivative h L (fun _ => 1) hl h1 1 0).mul u
  have dv := (score_derivative h L (fun _ => 1) hl h1 0 0).mul
    ((probe_chain (c:=c) G hg 1 0).const_mul (c:ℂ))
  have d := (score_derivative h L W hl hw 1 0).unique
    ((du.add dv).congr_of_eventuallyEq
      (.of_forall fun t => shifted_first h L W hl hw G hg hs t))
  have hv := shifted_first h L W hl hw G hg hs 0
  have hv₀ := shifted_moment h L W hl hw G hs 0
  simp only [h₀,h₁,h₂,mul_zero,zero_mul,zero_add,one_mul,add_zero,Nat.reduceAdd] at d hv hv₀
  unfold variance connected
  rw [d,hv,hv₀]
  field_simp
  ring

end UV.MaxwellTranslation