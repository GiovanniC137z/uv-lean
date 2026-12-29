import UV.CriticalWilsonChordLaw
import UV.ZeroFlatScale

/-! Coarse global C² bounds and Lipschitz errors used solely for interpolation. The common transverse sample supplies the coarse random variable. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical
open UV.RelativeSoft.Chord
variable {A:V→V} {W R σ:ℝ}

structure Coarse (A:V→V) (R:ℝ) : Prop where
  nn:0≤R
  smooth:ContDiff ℝ ∞ A
  first:∀ x, ‖fderiv ℝ A x‖≤R
  second:∀ x, ‖fderiv ℝ (fderiv ℝ A) x‖≤R

def errorCost (s:ℝ):=loss ‖pull D‖ * chartCost D s
theorem error_one (s:ℝ):1≤errorCost D s:=
  one_le_mul_of_one_le_of_one_le (loss_one _) (chartCost_one _ _)

theorem physical_coarse (s:ℝ) (t:DepthPoint) (X:Sample):
    Coarse (field D s t.val X) (errorCost D s * chordSize X/t.val^12):=by
  have h:=jet_pull D (chart_smooth D s t.property.1 X)
    (one_le_mul_of_one_le_of_one_le (chartCost_one D s) (size_one t X)) (chart_control D s t X)
  have e: errorCost D s * chordSize X/t.val^12=loss ‖pull D‖ * (chartCost D s*size t X):=by
    unfold errorCost size
    rw [inv_pow,div_eq_mul_inv]
    ring
  rw [e]
  refine ⟨(norm_nonneg _).trans (h 0 (by decide) 0),smooth D s t.property.1 X,fun x=>?_,fun x=>?_⟩
  · rw [←norm_iteratedFDeriv_zero (𝕜:=ℝ) (x:=x),norm_iteratedFDeriv_fderiv]
    exact h 1 (by decide) x
  have hx:=h 2 (by decide) x
  rw [←norm_iteratedFDeriv_fderiv (n:=1),←norm_iteratedFDeriv_fderiv (n:=0),norm_iteratedFDeriv_zero] at hx
  exact hx

theorem Coarse.lip (a:Coarse A R) (x y:V):‖A x-A y‖≤R*‖x-y‖:=
  (convex_univ : Convex ℝ (Set.univ:Set V)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>a.smooth.differentiable (by simp) z) (fun z _=>a.first z) (mem_univ _) (mem_univ _)

theorem Coarse.dlip (a:Coarse A R) (x y:V):‖fderiv ℝ A x-fderiv ℝ A y‖≤R*‖x-y‖:=
  (convex_univ : Convex ℝ (Set.univ:Set V)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>((contDiff_infty.mp a.smooth 2).fderiv_right (m:=1) (by norm_num)).differentiable le_rfl z)
    (fun z _=>a.second z) (mem_univ _) (mem_univ _)

theorem Coarse.path_cont (a:Coarse A R) (x z:V) (u:UnitVector V) (j:Fin 4):
    Continuous (fun t:ℝ=> t*(fderiv ℝ A (x+t • z) u.val) j):=by
  have h:=a.smooth.continuous_fderiv (by simp)
  exact continuous_id'.mul ((EuclideanSpace.proj j).continuous.comp
    ((h.comp (continuous_const.add (continuous_id'.smul continuous_const))).clm_apply continuous_const))


end UV.CriticalWilson
