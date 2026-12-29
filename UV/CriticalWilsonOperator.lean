import UV.CriticalWilsonSpin

/-! The marked inverse and the determinant use one common Hilbert–Schmidt estimate, including at real charge zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
variable (D:ChordFrame) {σ:ℝ} (hs:0<σ) (F:UV.BoundedHop.Field) (m:ℝ)

open private squareOfBounded from UV.HeatLinkBackgroundFredholm

theorem op_le_table {X I:Type} [MeasurableSpace X] [Countable I] (μ:Measure X)
    [IsFiniteMeasure μ] (d:HilbertBasis I ℂ (Lp ℂ 2 μ)) (K:SlabKernel.Bounded X):
    ‖SlabKernel.operator μ K‖ ≤ ‖table μ d K‖:=by
  let S:=squareOfBounded μ K
  have hOp : SlabKernel.operator μ K=WilsonKernel.operator μ S := by
    apply ContinuousLinearMap.ext; intro v; apply Lp.ext
    filter_upwards [SlabKernel.operator_coe μ K v,WilsonKernel.operator_coe μ S v] with x hx hy
    exact hx.trans hy.symm
  have ht:‖table μ d K‖^2=WilsonKernel.squareMass μ S:=by
    apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _)).mp
    rw [table_sq,columns_cost,
      ofReal_integral_eq_lintegral_ofReal S.square (ae_of_all _ fun _=>sq_nonneg _)]
    simp only [S,squareOfBounded,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,ht,hOp]
  exact WilsonKernel.output_square μ S v


end UV.CriticalWilson
