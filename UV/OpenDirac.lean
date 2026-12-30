import UV.OpenRate
import UV.HeatLinkSourceMatrix

/-! Recover the open vector coefficient by inverting the free heat-link symbol on each mode before the radial average. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkGround
namespace UV.OpenRadial
variable {α p A m r z : ℝ}



open UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open scoped Matrix.Norms.L2Operator
variable {w : ℝ → ℝ}

def mass (α m z r : ℝ) := m / denom α m z r
def scalar (α m : ℝ) (w : ℝ → ℝ) (z : ℝ) :=
  ∫ r in unitBand, w r * mass α m z r

theorem Tip.scalar_integral (hw : Tip p A w) (α : ℝ) (hm : 0<m) (hz : 0≤z) :
    IntegrableOn (fun r => w r*mass α m z r) unitBand := by
  have he : Measurable (heat α z) := Real.measurable_exp.comp
    ((measurable_const (a := z)).mul (measurable_id.pow_const α)).neg
  have hmass : Measurable (mass α m z) :=
    measurable_const.div (measurable_const.add (measurable_const.mul (he.pow_const 2)))
  apply (hw.integrable.mul_const (m/m^2)).mono'
    (hw.integrable.aestronglyMeasurable.mul hmass.aestronglyMeasurable)
  filter_upwards with r
  have hp : 0 ≤ mass α m z r := div_nonneg hm.le ((sq_nonneg _).trans (denom_lower α m r hz))
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (hw.nonneg r) hp)]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ hm.le le_rfl (by positivity) (denom_lower α m r hz))
    (hw.nonneg r)

theorem splitting (hm : 0<m) (α : ℝ) (hr : 0<r) (k : OSFourSpace) :
    (freeSymbol m (sqrt (r^α)) k)⁻¹ =
      marked α m (‖k‖^2) r • (-compressedCliffordVertex k) +
        mass α m (‖k‖^2) r • (1 : DiracMatrix) := by
  let h := heat α (‖k‖^2) r
  have hh : 0<h := exp_pos _
  have hsym : freeSymbol m (sqrt (r^α)) k = freeDiracSymbol m (h • k) := by
    change _ = compressedCliffordVertex (h • k) + (m:ℂ) • (1:DiracMatrix)
    rw [freeSymbol,kinetic,map_smul,sq_sqrt (rpow_nonneg hr.le _),add_comm,mul_comm (r^α)]
    rfl
  have hn : freeDiracNumerator m (h • k) =
      h • (-compressedCliffordVertex k) + m • (1:DiracMatrix) := by
    rw [freeDiracNumerator,neg_smul,Complex.coe_smul,smul_neg,←map_smul]
    rfl
  have hd : ‖h • k‖^2 + m^2 = denom α m (‖k‖^2) r := by
    rw [norm_smul,Real.norm_of_nonneg hh.le,mul_pow,add_comm,mul_comm (h^2)];rfl
  rw [hsym,Matrix.inv_eq_right_inv (freeDiracSymbol_mul_propagator hm _),
    freeDiracPropagator,←Complex.ofReal_inv,Complex.coe_smul,hd,hn,smul_add,
    smul_smul,smul_smul,marked,mass,div_eq_inv_mul,div_eq_inv_mul]

theorem Tip.open_vector (hw : Tip p A w) (hm : 0<m) (α : ℝ) (k : OSFourSpace) :
    (∫ r in unitBand, w r • (freeSymbol m (sqrt (r^α)) k)⁻¹) =
      vector α m w (‖k‖^2) • (-compressedCliffordVertex k) +
      scalar α m w (‖k‖^2) • (1:DiracMatrix) := by
  rw [vector,scalar,←integral_smul_const,←integral_smul_const,←integral_add
    ((hw.integral α hm (sq_nonneg _)).smul_const _)
    ((hw.scalar_integral α hm (sq_nonneg _)).smul_const _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  rw [splitting hm α hr.1,smul_add,smul_smul,smul_smul]

theorem Tip.opposite_chirality (hw : Tip p A w) (hm : 0<m) (α : ℝ) (k : OSFourSpace)
    (P Q : DiracMatrix) (ho : P*Q=0) :
    P * (∫ r in unitBand, w r • (freeSymbol m (sqrt (r^α)) k)⁻¹) * Q =
      vector α m w (‖k‖^2) • (P * (-compressedCliffordVertex k) * Q) := by
  rw [hw.open_vector hm,mul_add,mul_smul_comm,mul_smul_comm,mul_one,add_mul,
    smul_mul_assoc,smul_mul_assoc,ho,smul_zero,add_zero]

end UV.OpenRadial
