import UV.OpticalEndpointOrderedRows
import UV.OpticalEndpointOrderedPolygon

/-! The ordered real-background series is the Fredholm determinant in any countable Hilbert basis. This step identifies the unexpanded relative vacuum before photon averaging. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabKernel

def orderedLog (p:M.Path) (A:Flux) (e:ℝ) :=
  -(∑' n:ℕ,M.orderedCycle p A e n/((n:ℂ)+1))
def orderedDet (p:M.Path) (A:Flux) (e:ℝ) :=
  Real.exp (M.orderedLog p A e).re

theorem ordered_positive (p:M.Path) (A:Flux) (e:ℝ) :
    Complex.exp (M.orderedLog p A e)=(M.orderedDet p A e:ℂ) ∧ 0<M.orderedDet p A e := by
  have h:conj (M.orderedLog p A e)=M.orderedLog p A e := by
    simp only [orderedLog,map_neg,Complex.conj_tsum,map_div₀,map_add,map_natCast,map_one,←M.ordered_real]
  have z:(M.orderedLog p A e).im=0:=by
    have l:=congrArg Complex.im h
    rw [Complex.conj_im] at l
    linarith
  refine ⟨?_,exp_pos _⟩
  rw [orderedDet,Complex.ofReal_exp]
  exact congrArg _ (Complex.ext rfl (by rw [Complex.ofReal_im,z]))

theorem ordered_fredholm (small:2*|M.g|<M.m) (p:M.Path) (hp:M.inside p) (A:Flux) (e:ℝ)
    {I:Type*} [Countable I] [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 M.boxLaw)) :
    let K:=M.slabHop p A e hp
    let U:=operator M.boxLaw (K false)
    let V:=operator M.boxLaw (K true)
    schurNuclearDet (fun i=>V.adjoint (b i)) (fun i=>U (b i))=(M.orderedDet p A e:ℂ) := by
  intro K U V
  have h:=M.contraction_nn
  have l:=M.contraction_lt small
  have r:‖V‖*‖U‖<1:=(mul_le_mul (M.edge_op A e hp true) (M.edge_op A e hp false)
    (norm_nonneg _) h).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left h l l.le)
  have u:=operator_square_columns M.boxLaw (K false) b
  have v:=operator_square_columns M.boxLaw (K true) b
  have t:=(twoBand_hilbert_schmidt_det_limit b V U (square_adjoint_columns b V v) u r).2
  have a (n:ℕ) : schurCycleTrace b V U n=M.orderedCycle p A e n :=
    (schur_cycle_position _ b (K false) (K true) n).trans (M.ordered_position p A e hp n)
  have z:=(twoBand_fredholm_independent_sections b b V U v u).comp tendsto_atTop_diagonal
  rw [←(M.ordered_positive p A e).1]
  exact tendsto_nhds_unique z (by simpa only [a,orderedLog] using t)

end Model

end UV.OpticalMoment
