import UV.PhotonLimitCutEdge
import UV.OpticalEndpointArbitraryBasis

/-! Compression and the closed-cycle formula identify the switched Fredholm determinant with the original slab weight exactly. -/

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

open AllStrength
theorem exact_det (M:Model false) (hg:2*|g|<M.m) (L d:ℝ)
    (h:0≤d-L) (e:d+L≤M.T) {I:Type} [DecidableEq I]
    (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime (box R)))):
    (M.offTerms (switched hr hs B q g c L d) (box R) b).det=
      (exp (logAt M.m σ g R L q (read R B)):ℂ):=by
  classical
  obtain ⟨J,_,⟨z⟩⟩:=has_complex_basis (Vacuum.slab L R)
  let hp:=side_pos (zero_lt_one.trans_le hr)
  let A:=twoBandBoundedSlabHop true B.cf B.cs M.hm.le q g hs hp hp hp
  let D:=twoBandBoundedSlabHop false B.cf B.cs M.hm.le q g hs hp hp hp
  let μ:=Vacuum.slab L R
  let G:=Terms.fold z (operator μ A) (operator μ D) (operator_square_columns μ A z)
    (operator_square_columns μ D z)
  have f:=edge hr hs B q g c M L d h e false
  have u:=edge hr hs B q g c M L d h e true
  refine (Window.compressed f u _ G (M.off_op _ _ b) (Terms.fold_op ..)).trans ?_
  exact determinant hs hg hr L q B z

end Sew
end UV.PhotonLimit
