import UV.HeatLinkBackgroundFredholm
import UV.WilsonChargeSmoothFredholm
import UV.WilsonChargeHSOperator

/-! The matrix of a bounded endpoint kernel in a genuine Hilbert basis.
The estimates are for the entire infinite matrix, without a charged
momentum cutoff. -/
noncomputable section
open MeasureTheory UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge
open scoped ComplexInnerProductSpace ENNReal ComplexConjugate
namespace UV.BoundedHop

open private norm_sq_tsum from UV.WilsonChargeHSOperator
open private squareOfBounded from UV.HeatLinkBackgroundFredholm
open private one one_coe row_bound from UV.ContinueTwoBandFourierKernel

variable {X I : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) (K : SlabKernel.Bounded X)

def coeff (p : I × I) : ℂ := ⟪b p.1, SlabKernel.operator μ K (b p.2)⟫

theorem column_norm (j : I) :
    HasSum (fun i => ‖coeff μ b K (i,j)‖^2) (‖SlabKernel.operator μ K (b j)‖^2) := by
  let x := SlabKernel.operator μ K (b j)
  simpa only [HilbertBasis.repr_apply_apply,LinearIsometryEquiv.norm_map,coeff] using
    (show HasSum (fun i => ‖b.repr x i‖^2) (‖b.repr x‖^2) from
      (show Summable (fun i => ‖b.repr x i‖^2) by
        simpa using (lp.memℓp (b.repr x)).summable (by norm_num)).hasSum_iff.mpr
          (norm_sq_tsum (b.repr x)))

theorem coeff_squares :
    Summable (fun p => ‖coeff μ b K p‖^2) := by
  apply (Equiv.prodComm I I).summable_iff.mp
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun j => (column_norm μ b K j).summable,?_⟩
  change Summable (fun j => ∑' i, ‖coeff μ b K (i,j)‖ ^ 2)
  simp_rw [fun j => (column_norm μ b K j).tsum_eq]
  exact SlabKernel.operator_square_columns _ _ _

def table : HSKernel I :=
  ⟨coeff μ b K,memℓp_gen (by simpa using coeff_squares μ b K)⟩

theorem table_entry (i j : I) :
    matrixEntry (table μ b K) i j = ⟪b i,SlabKernel.operator μ K (b j)⟫ := rfl

theorem table_sq : ‖table μ b K‖^2 = ∑' j, ‖SlabKernel.operator μ K (b j)‖^2 := by
  rw [← norm_sq_tsum]
  change (∑' p, ‖coeff μ b K p‖^2) = _
  rw [← (Equiv.prodComm I I).tsum_eq (fun p => ‖coeff μ b K p‖^2)]
  refine ((Equiv.prodComm I I).summable_iff.mpr (coeff_squares μ b K)).tsum_prod.trans ?_
  exact tsum_congr fun j => (column_norm μ b K j).tsum_eq

theorem table_bound [Countable I] :
    ‖table μ b K‖ ≤ K.bound * μ.real Set.univ := by
  have hn := K.nonneg
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [table_sq]
  let S := squareOfBounded μ K
  have he : (∑' i, ‖SlabKernel.operator μ K (b i)‖^2) =
      ∫ p : X × X, ‖K.val p.1 p.2‖^2 ∂μ.prod μ := by
    apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _))).mp
    have hS : Integrable (fun p : X × X => ‖K.val p.1 p.2‖^2) (μ.prod μ) := S.square
    rw [columns_cost,ofReal_integral_eq_lintegral_ofReal hS
      (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  rw [he]
  have hl := integral_mono (μ := μ.prod μ) S.square (integrable_const (K.bound^2))
    (fun p => pow_le_pow_left₀ (norm_nonneg _) (K.bounded p.1 p.2) 2)
  refine hl.trans_eq ?_
  rw [integral_const,smul_eq_mul]
  rw [← Set.univ_prod_univ, measureReal_prod_prod]
  ring

def opCost := ‖one μ‖ ^ 2

theorem operator_bound : ‖SlabKernel.operator μ K‖ ≤ K.bound * opCost μ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg K.nonneg (sq_nonneg _))
  intro f
  have h : ‖SlabKernel.operator μ K f‖ ≤ (K.bound*‖one μ‖*‖f‖)*‖one μ‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [SlabKernel.operator_pair_ae μ K f,one_coe μ] with x hx h1
    rw [hx,h1,norm_one,mul_one]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (row_bound μ K x) (norm_nonneg _))
  exact h.trans_eq (by ring)

end UV.BoundedHop