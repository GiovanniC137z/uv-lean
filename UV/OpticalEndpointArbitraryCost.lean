import UV.OpticalEndpointArbitraryDeterminant
import UV.HeatLinkBackgroundFredholm

/-! An exponential envelope in the squared Hilbert–Schmidt mass. It does not involve the pointwise maximum of the kernel. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength


open SlabKernel UV.ExpandedFredholm UV.HeatLinkMarks
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
  {I:Type} [Countable I] (b:HilbertBasis I ℂ (Lp ℂ 2 μ))

def squareCost (K:Bounded X) := ∫ p:X × X, ‖K.val p.1 p.2‖^2 ∂μ.prod μ

theorem square_columns (K:Bounded X) :
    (∑' i,‖operator μ K (b i)‖^2)=squareCost μ K := by
  have h:=congrArg ENNReal.toReal (columns_cost μ K b)
  rw [ENNReal.toReal_ofReal (tsum_nonneg (fun _=>sq_nonneg _))] at h
  rw [squareCost,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>sq_nonneg _)
    (K.measurable.norm.pow_const 2).aestronglyMeasurable]
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] using h

theorem square_adjoint (K:Bounded X) :
    (∑' i,‖(operator μ K).adjoint (b i)‖^2)=squareCost μ K := by
  have e:(operator μ K).adjoint=operator μ (transposeConj K) := by
    ext x : 1
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left,operator_transpose_pair]
  rw [e,square_columns,squareCost,squareCost]
  simp only [transposeConj,Complex.norm_conj]
  exact integral_prod_swap (μ:=μ) (ν:=μ) (fun p:X × X=>‖K.val p.1 p.2‖^2)

theorem minor_budget [DecidableEq I] (V U:Bounded X) :
    ‖schurNuclearDet (fun i=>(operator μ V).adjoint (b i)) (fun i=>operator μ U (b i))‖ ≤
      Real.exp ((squareCost μ V+squareCost μ U)/2) := by
  have v:=operator_square_columns μ V b
  have u:=operator_square_columns μ U b
  have c:=(nuclear_product b _ _ v u).1
  have e:=nuclear_det_global_bound _ _ c 1
  simp only [one_smul,norm_one,one_mul] at e
  apply e.trans
  rw [exp_le_exp,←square_adjoint μ b,←square_columns μ b]
  have d:=square_adjoint_columns b _ v
  rw [←d.tsum_add u,←tsum_div_const]
  apply c.tsum_le_tsum _ ((d.add u).div_const _)
  intro i
  dsimp only
  nlinarith [sq_nonneg (‖(operator μ V).adjoint (b i)‖-‖operator μ U (b i)‖)]


end AllStrength

end UV.OpticalMoment
