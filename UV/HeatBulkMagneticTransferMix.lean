import UV.HeatBulkMagneticOneRate

/-! Absolute convergence of the temporal mixture. Tonelli in frequency now converts the measured value into a positive spectral integral without assuming a moment of the rate measure. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)

theorem single_nn {E:ℝ} (e:0≤E):0≤singleWeight u E q:=
  mul_nonneg (Window.weight_nonneg q u) (by positivity)

theorem single_int {E:ℝ} (e:0≤E):Integrable (singleWeight u E):=by
  rcases e.eq_or_lt with rfl|p
  · unfold singleWeight
    simp
  have i:=u.smooth.continuous
  have h:Continuous (singleWeight u E):=by
    unfold singleWeight Window.windowWeight
    fun_prop (disch:=intro x;positivity)
  exact h.integrable_of_hasCompactSupport
    ((u.compact.comp_left (g:=fun x=>timeFactor*x^2) (by simp)).mul_right)

def mixture (u:Window ℝ) (E t:ℝ):=u.paired.pulse t*decayAt E t
variable (μ:Measure ℝ) [IsFiniteMeasure μ] (s:∀ᵐ E ∂μ,0≤E)
include s
theorem mixture_int:Integrable (Function.uncurry (mixture u)) (μ.prod volume):=by
  have i:=u.paired.pulse.integrable (μ:=volume)
  have h:Continuous (Function.uncurry (mixture u)):=by
    unfold Function.uncurry mixture decayAt
    fun_prop
  refine ((integrable_const (μ:=μ) (1:ℝ)).mul_prod i.norm).mono' h.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae s] with x r
  change ‖u.paired.pulse x.2*decayAt x.1 x.2‖≤1*‖u.paired.pulse x.2‖
  rw [one_mul,norm_mul,decayAt,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r) (abs_nonneg _)))

theorem rate_mixture (a:Away u):
    Integrable (fun E=>∫ q,singleWeight u E q) μ ∧
    (∫ t,u.paired.pulse t*Spectral.lap μ |t|)=
      ∫ E,(∫ q,singleWeight u E q) ∂μ:=by
  have i:=mixture_int u μ s
  have e:(fun E=>∫ t,mixture u E t)=ᵐ[μ] (fun E=>∫ q,singleWeight u E q):=
    s.mono fun _ p=>one_rate u a p
  refine ⟨i.integral_prod_left.congr e,?_⟩
  rw [←integral_congr_ae e,integral_integral_swap i]
  simp only [mixture,decayAt,Spectral.lap,integral_const_mul]

end Magnetic
end Volume
end UV.HeatBulk
