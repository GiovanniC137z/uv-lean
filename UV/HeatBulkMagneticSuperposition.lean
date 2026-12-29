import UV.HeatBulkMagneticFuture

/-! A finite signed combination of centered potentials is again one real Schwartz potential. With a sufficiently narrow common window it is supported strictly on the future side. -/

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
variable {I:Type} [Fintype I] (t w:I→ℝ) (n:ℕ)

def curlMap:Scalar→ₗ[ℝ]Tests where
  toFun:=curl
  map_add':=by
    intro a b
    funext i
    fin_cases i <;> simp [curl,add_comm]
  map_smul':=by
    intro c a
    funext i
    fin_cases i <;> simp [curl]

theorem Future.sum {H:I→Scalar} (p:∀ i,Future (H i)):
    Future (∑ i,w i • H i):=by
  suffices ∀ u:Finset I,Future (∑ i ∈ u,w i • H i) from this _
  intro u
  induction u using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i u a h =>
    obtain ⟨d,l,v⟩:=h
    obtain ⟨e,b,y⟩:=p i
    refine ⟨min d e,lt_min l b,fun x z=>?_⟩
    rw [Finset.sum_insert a,SchwartzMap.add_apply,SchwartzMap.smul_apply,v x (lt_min_iff.mp z).1,
      y x (lt_min_iff.mp z).2,smul_zero,add_zero]

def combination:Scalar:=∑ i,w i • probeAt (pulse n) g (t i)
theorem combination_future (p:∀ i,0<t i):
    ∀ᶠ n in atTop,Future (combination g t w n):=by
  have a:∀ᶠ n in atTop,∀ i,Spectral.gap n<t i:=
    eventually_all.mpr fun i=>Spectral.gaps.eventually (gt_mem_nhds (p i))
  exact a.mono fun _ d=>Future.sum w (fun i=>future g (d i))

theorem curl_combination:
    curl (combination g t w n)=∑ i,w i • field g n (t i):=by
  change curlMap _=∑ i,w i • curlMap (probeAt (pulse n) g (t i))
  simp only [combination,map_sum,map_smul]

theorem mirror_combination:
    reflectedTest (curl (combination g t w n))=∑ i,w i • field g n (-t i):=by
  simp only [curl_combination,map_sum,map_smul,flip_field]
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
