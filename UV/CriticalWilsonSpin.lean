import UV.CriticalWilsonHop

/-! Parseval for the full matrix, with both spin sums and the exact mass normalization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
variable (D:ChordFrame) {σ:ℝ} (hs:0<σ) (F:UV.BoundedHop.Field) (m:ℝ)

private theorem spin_integral (b : NormalReciprocalBasis) {f : SpinPoint → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂spinVolume b)=∫⁻ x, ∑ i : Fin 4, f (x,i) ∂cellVolume b := by
  rw [spinVolume,lintegral_prod f hf.aemeasurable]
  simp only [lintegral_count,tsum_fintype]

private theorem pair_integral (b : NormalReciprocalBasis) {f : SpinPoint × SpinPoint → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂(spinVolume b).prod (spinVolume b)) =
      ∫⁻ x, ∫⁻ y, ∑ i : Fin 4, ∑ j : Fin 4, f ((x,i),(y,j)) ∂cellVolume b ∂cellVolume b := by
  rw [lintegral_prod f hf.aemeasurable,spin_integral b hf.lintegral_prod_right']
  apply lintegral_congr; intro x
  have he (p : SpinPoint) := spin_integral b (f := fun q => f (p,q)) (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  symm
  exact lintegral_finset_sum _ (fun i _ => Finset.measurable_sum _ fun j _ =>
    hf.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))


theorem spin_sum (v:SpinHS): (∑ i:Fin 4,∑ j:Fin 4, ‖v (i,j)‖ₑ^2) = ‖v‖ₑ^2:=by
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  apply Finset.sum_congr rfl; intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

theorem spin_square (n:ℕ) (e:ℝ):
    ENNReal.ofReal (‖(hop D hs F m n e).2‖^2) =
      ‖(m:ℂ)⁻¹‖ₑ^2 * ∫⁻ x, ∫⁻ y, ∑ i:Fin 4,∑ j:Fin 4,
        ‖entry D.basis F n σ e x y i j‖ₑ^2 ∂cellVolume D.basis ∂cellVolume D.basis:=by
  rw [hop,jetTable, norm_smul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm_eq_enorm,table_sq,columns_cost,pair_integral D.basis
    ((UV.BoundedHop.kernel D.basis hs F n e).measurable.enorm.pow_const 2)]
  rfl

theorem exact_square (e:ℝ):
    ENNReal.ofReal (‖(hop D hs F m 0 e).2‖^2) =
      ‖(m:ℂ)⁻¹‖ₑ^2 * ∫⁻ x, ∫⁻ y, ‖endpointSpin D.basis σ e F.A x y‖ₑ^2
        ∂cellVolume D.basis ∂cellVolume D.basis:=by
  rw [spin_square]
  simp_rw [entry_zero D.basis hs F,spin_sum]


end UV.CriticalWilson
