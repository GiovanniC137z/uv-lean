import UV.PhotonLimitCutTwins
import UV.PhotonLimitCutGram

/-! Unnormalized reflection positivity for the original determinant, with arbitrary finite families of unequal interaction times. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.SectorPlane UV.OpticalMoment UV.SlabPhoton.Vacuum
open UV.SlabPhoton
open Magnetic SlabKernel
open scoped ComplexInnerProductSpace
namespace Sew
variable {R σ:ℝ} (hr:1≤R) (hs:0<σ) (B:Background R) (q g c:ℝ)
variable {I:Type} (u:I→ℝ) (A:I→I→Background R)
  (b:∀ i,0≤u i) (a:Aligned u A) (M:Model false)

variable [Fintype I]
include a b hr hs
theorem unscaled (hg:2*|g|<M.m) (len:∀ i,u i≤M.T/2):
    Good (fun i j=>(exp (logAt M.m σ g R (width (u i) (u j)) q (read R (A i j))):ℂ)):=by
  classical
  let μ:=box R
  obtain ⟨X,_,⟨x⟩⟩:=AllStrength.has_complex_basis (M.spaceTime μ)
  obtain ⟨Y,hY,⟨y⟩⟩:=AllStrength.has_complex_basis (M.half.spaceTime μ)
  obtain ⟨Z,_,⟨z⟩⟩:=AllStrength.has_complex_basis μ
  let S:=single hr hs q g u A (M.T/2)
  let F:=fun i=>M.half.relay μ (S i) y
  let d:=fun i=>(M.half.offTerms (S i) μ y).det
  have r:= (good_mixed z F (fun i=>M.half.relay_square μ (S i) y z)).mul d
  convert r using 1
  funext i j
  have l:0≤M.T/2-splitTime (u i) (u j)-width (u i) (u j):=by
    unfold splitTime width
    linarith [len i]
  have e:M.T/2-splitTime (u i) (u j)+width (u i) (u j)≤M.T:=by
    unfold splitTime width
    linarith [len j]
  exact (exact_det hr hs (A i j) q g _ M hg _ _ l e x).symm.trans
    (M.reflected_slab μ (pair hr hs q g u A (M.T/2) i j) (S i) (S j) x y z
      (pair_left hr hs q g u A b a M i j) (pair_right hr hs q g u A b a M i j))

end Sew
end UV.PhotonLimit
