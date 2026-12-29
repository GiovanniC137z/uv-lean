import UV.HeatBulkMagneticTensor

/-! Even normalized smooth time windows of shrinking compact support. Their cosine transforms converge pointwise to unity and are uniformly bounded by one. -/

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
namespace TimeTest
open PhotonLimit.Tempered
open Metric
open scoped SchwartzMap
variable (f:SchwartzMap ℝ ℝ) (w:SchwartzMap S ℝ)

def bump (n:ℕ):ContDiffBump (0:ℝ):=
  ⟨Spectral.gap n/2,Spectral.gap n,half_pos (Spectral.gap_pos n),half_lt_self (Spectral.gap_pos n)⟩
def pulse (n:ℕ):SchwartzMap ℝ ℝ:=
  ((bump n).hasCompactSupport_normed (μ:=volume)).toSchwartzMap (bump n).contDiff_normed
theorem pulse_even (n:ℕ) (t:ℝ):pulse n (-t)=pulse n t:=(bump n).normed_neg t
theorem pulse_unit (n:ℕ):(∫ t,pulse n t)=1:=(bump n).integral_normed
theorem pulse_pos (n:ℕ) (t:ℝ):0≤pulse n t:=(bump n).nonneg_normed t
theorem pulse_small {n:ℕ} {t:ℝ} (h:pulse n t≠0):|t|<Spectral.gap n:=by
  have p:t∈Function.support ((bump n).normed volume):=h
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at p
  exact p

def mode (n:ℕ):=cosineLine (pulse n)
theorem mode_bound (n:ℕ):|mode n q|≤1:=by
  refine (line_bdd (pulse n).integrable q).trans_eq ?_
  simp only [Real.norm_of_nonneg (pulse_pos _ _),pulse_unit]

theorem mode_error (n:ℕ):|mode n q-1|≤Spectral.gap n*|q|:=by
  let c:=Spectral.gap n*|q|
  have e:Integrable (pulse n):=(pulse n).integrable
  have h:=line_int e q
  rw [mode,cosineLine,←pulse_unit n,←integral_sub h e]
  refine abs_integral_le_integral_abs.trans ((integral_mono (h.sub e).abs (e.mul_const c)
    (fun t=>?_)).trans_eq (by rw [integral_mul_const,pulse_unit,one_mul]))
  by_cases z:pulse n t=0
  · simp [z]
  rw [Pi.sub_apply,←mul_sub_one,abs_mul,abs_of_nonneg (pulse_pos n t)]
  refine mul_le_mul_of_nonneg_left ?_ (pulse_pos n t)
  have l:=shift_cos (t*q) 0
  rw [Real.cos_zero,sub_zero,abs_mul] at l
  exact l.trans (mul_le_mul_of_nonneg_right (pulse_small z).le (abs_nonneg _))

theorem mode_limit:Tendsto (fun n=>mode n q) atTop (𝓝 1):=by
  rw [tendsto_iff_dist_tendsto_zero]
  have h:=Spectral.gaps.mul_const |q|
  rw [zero_mul] at h
  refine squeeze_zero (fun _=>dist_nonneg) (fun n=>?_) h
  rw [Real.dist_eq]
  exact mode_error q n
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
