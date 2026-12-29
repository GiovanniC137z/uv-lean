import UV.OpticalEndpointArbitraryCorner
import UV.OpticalEndpointOrderedMarks
import UV.OpticalEndpointInfiniteVector

/-! A directional insertion on a Wilson chord. Its final zero-momentum direction differentiates the heat kernel and has no photon label. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.FixedShell UV.FurtherOptical UV.ExpandedFredholm Clifford
open scoped Matrix Matrix.Norms.L2Operator

open UV.SlabPhoton.Vacuum
open scoped RealInnerProductSpace

theorem mode_zero (w:UnitVector Spatial) (z:Spatial) :
    twoBandLineMode w 0 z=Complex.I*(⟪z,w.val⟫_ℝ:ℂ) := by
  simp [twoBandLineMode,twoBandDisplacementWave,Measure.real]

theorem last_direction (g s:ℝ) {d:ℕ} (u:Directions d) (b:Spatial) (q:Fin d→Spatial)
    (k z:Spatial) (w:UnitVector Spatial) :
    twoBandFourierLinkKernel g s (Fin.snoc u w) b (Fin.snoc q 0) k z=
      twoBandFourierLinkKernel g s u b q k z*(Complex.I*(⟪z,w.val⟫_ℝ:ℂ)) := by
  simp only [twoBandFourierLinkKernel,twoBand_link_variations_eval,Complex.exp_zero,mul_one,List.prod_ofFn]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,mode_zero,mul_assoc]

theorem resolve_axes (z:Spatial) : ∑ l,⟪z,(axis l).val⟫_ℝ • (axis l).val=z := by
  have h:=(EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  simpa only [OrthonormalBasis.repr_apply_apply,real_inner_comm z,EuclideanSpace.basisFun_apply,UV.SlabPhoton.Vacuum.axis] using h

theorem corner_axes (z:Spatial) (i j:Slot) :
    corner z i j=∑ l,(⟪z,(axis l).val⟫_ℝ:ℂ)*corner (axis l).val i j := by
  have a:alpha z=∑ l,(⟪z,(axis l).val⟫_ℝ:ℂ) • alpha (axis l).val := by
    calc
      _=alphaMap (∑ l,⟪z,(axis l).val⟫_ℝ • (axis l).val) := by rw [resolve_axes];rfl
      _=_ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _=>alpha_mul _ _
  rw [corner,a,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun l _=>by rw [mul_smul_comm,smul_mul_assoc];rfl


end AllStrength

end UV.OpticalMoment
