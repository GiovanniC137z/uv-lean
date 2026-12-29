import UV.RelativisticFlightTowerKernel
import UV.WilsonChargeDetBound

/-! Finite off-diagonal sections have zero trace and a dimension-independent Frobenius budget. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
open UV.ExpandedFredholm UV.WilsonCharge
open scoped Matrix.Norms.Frobenius
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
  {I:Type} [Countable I] [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 μ))
  (V U A B:Bounded X)

omit [DecidableEq I] in
theorem projected (s t:Finset I):
    (∑ i:s,∑ j:t,‖schurBetween b b s t (operator μ V) i j‖^2)≤squareCost μ V:=by
  rw [Finset.sum_comm,←square_columns μ b]
  refine le_trans ?_ ((operator_square_columns μ V b).sum_le_tsum t (fun _ _=>sq_nonneg _))
  rw [←Finset.sum_coe_sort t (fun j=>‖operator μ V (b j)‖^2)]
  refine Finset.sum_le_sum fun j _=>?_
  exact (Finset.sum_coe_sort s (fun i=>‖⟪b i,operator μ V (b j)⟫‖^2)).le.trans
    (b.orthonormal.sum_inner_products_le _)

def truncation (s:Finset I × Finset I):Matrix (s.2 ⊕ s.1) (s.2 ⊕ s.1) ℂ:=
  Matrix.fromBlocks 0 (schurBetween b b s.2 s.1 (operator μ U))
    (schurBetween b b s.1 s.2 (operator μ V)) 0

def size:=√(squareCost μ U+squareCost μ V)

theorem trunc_norm (s:Finset I × Finset I):‖truncation μ b V U s‖≤size μ V U:=by
  apply Real.le_sqrt_of_sq_le
  rw [frobenius_square]
  simp only [squareSum,Fintype.sum_sum_type,truncation,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,zero_add,add_zero]
  exact add_le_add (projected μ b U s.2 s.1) (projected μ b V s.1 s.2)

def relative:=schurNuclearDet (fun i=>(operator μ V).adjoint (b i)) (fun i=>operator μ U (b i))

omit [Countable I] in
theorem trunc_limit:Tendsto (fun s=>regularizedDet (truncation μ b V U s)) atTop (𝓝 (relative μ b V U)):=by
  refine (twoBand_fredholm_independent_sections b b (operator μ V) (operator μ U)
    (operator_square_columns ..) (operator_square_columns ..)).congr fun s=>?_
  have t:(truncation μ b V U s).trace=0:=by
    simp [Matrix.trace,Matrix.diag,Fintype.sum_sum_type,truncation]
  rw [regularizedDet,t,neg_zero,Complex.exp_zero,mul_one,truncation,←Matrix.fromBlocks_one,
    Matrix.fromBlocks_add,add_zero,zero_add,zero_add,add_zero,Matrix.det_fromBlocks_one₁₁]

end Tower

end Model

end UV.OpticalMoment
