import UV.HeatBulkMagneticFactor

/-! Arbitrary real time and spatial Schwartz amplitudes give a genuine Schwartz test on the whole sector plane. -/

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

def external:SchwartzMap Event ℝ where
  toFun:=fun x=> (f ∘ left) x*(w ∘ right) x
  smooth':=((f.smooth ⊤).comp left.contDiff).mul ((w.smooth ⊤).comp right.contDiff)
  decay':=by
    intro k n
    choose C h using fun i=>pair_bound f w k i (n-i)
    refine ⟨∑ i ∈ Finset.range (n+1),(n.choose i:ℝ)*C i,fun x=>?_⟩
    have b:=norm_iteratedFDeriv_mul_le (n:=n) ((f.smooth ⊤).comp left.contDiff)
      ((w.smooth ⊤).comp right.contDiff) x (mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left b (pow_nonneg (norm_nonneg _) k)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc (n.choose i:ℝ),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i x) (by positivity)

def product:Scalar:=SchwartzMap.compCLMOfContinuousLinearEquiv ℝ resolve (external f w)
theorem product_read (t:ℝ) (x:S):product f w (join t x)=f t*w x:=by
  change f (split (join t x)).1*w (split (join t x)).2=_
  rw [split_join]

def center (t:ℝ):V:=join t 0
def probeAt (g:Window S) (t:ℝ):Scalar:=shift (center t) (product f g.pulse)

theorem probe_read (s t:ℝ) (x:S):probeAt f g s (join t x)=f (t-s)*g.pulse x:=by
  have z:join t x=center s+join (t-s) x:=by
    apply resolve.injective
    rw [map_add]
    change split _=split (join s 0)+split (join (t-s) x)
    rw [split_join,split_join,split_join]
    ext <;> simp
  rw [probeAt,z,shift_read,product_read]
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
