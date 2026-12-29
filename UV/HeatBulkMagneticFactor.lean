import UV.HeatBulkMagneticHankel

/-! The pullback along either coordinate projection has Schwartz decay in that coordinate, with explicit control of all derivatives. -/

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

theorem projected {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v:SchwartzMap E ℝ)
    (L:Event→L[ℝ] E) (k n:ℕ):
    ∃ C:ℝ,0≤C ∧ ∀ x,‖L x‖^k*‖iteratedFDeriv ℝ n (v ∘ L) x‖≤C:=by
  obtain ⟨C,p,h⟩:=v.decay k n
  refine ⟨C*‖L‖^n,by positivity,fun x=>?_⟩
  rw [L.iteratedFDeriv_comp_right (v.smooth ⊤) x (mod_cast le_top)]
  have b:‖(iteratedFDeriv ℝ n v (L x)).compContinuousLinearMap (fun _=>L)‖≤
      ‖iteratedFDeriv ℝ n v (L x)‖*‖L‖^n:=by
    simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ n v (L x)) (fun _=>L)
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h (L x)) (by positivity)

def left:Event→L[ℝ] ℝ:=ContinuousLinearMap.fst ℝ _ _
def right:Event→L[ℝ] S:=ContinuousLinearMap.snd ℝ _ _
theorem pair_bound (k m n:ℕ):∃ C:ℝ,∀ x:Event,
    ‖x‖^k*(‖iteratedFDeriv ℝ m (f ∘ left) x‖*‖iteratedFDeriv ℝ n (w ∘ right) x‖)≤C:=by
  obtain ⟨a,ha,u⟩:=projected f left k m
  obtain ⟨b,hb,v⟩:=projected w right k n
  obtain ⟨c,hc,z⟩:=projected f left 0 m
  obtain ⟨d,hd,y⟩:=projected w right 0 n
  simp only [pow_zero,one_mul] at z y
  refine ⟨max (a*d) (c*b),fun x=>?_⟩
  change (max ‖left x‖ ‖right x‖)^k*(_*_ )≤_
  rcases le_total ‖left x‖ ‖right x‖ with l|l
  · rw [max_eq_right l,mul_left_comm]
    exact (mul_le_mul (z x) (v x) (by positivity) hc).trans (le_max_right ..)
  rw [max_eq_left l,←mul_assoc]
  exact (mul_le_mul (u x) (y x) (by positivity) ha).trans (le_max_left ..)
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
