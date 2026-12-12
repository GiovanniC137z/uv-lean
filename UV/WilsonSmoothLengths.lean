import UV.WilsonSmoothInduced
import UV.WilsonFinishOrders

/-! A single normalized preparation of all four lengths. The
unrestricted Haar cell is used only as an integration coordinate. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open Finset MeasureTheory Set UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.WilsonWiener
open scoped ENNReal Matrix.Norms.L2Operator
open private UV.WilsonCharge.ElectricGraph.midpoint_cell from UV.WilsonFinishGraph

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

structure Density where
  f : ℝ → ℝ
  smooth : ContDiff ℝ (⊤:ℕ∞) f
  support : Function.support f ⊆ Icc (1:ℝ) 2
  nonneg : ∀ h,0≤f h
  positive : 0<f (3/2)

def readLength (x : LengthTorus) (j : Fin 4) : HopLength :=
  ⟨max 1 (min 2 (cellLength x j)),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem measurable_read : Measurable readLength := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.subtype_mk
  have h := (measurable_pi_apply j).comp chart_rep_measurable
  exact measurable_const.max (measurable_const.min (measurable_const.mul h))

namespace Density
variable (u : Density)
def density (x : LengthTorus) := ∏ j,u.f (cellLength x j)
def mass := ∫ x,u.density x
def history := (volume : Measure LengthTorus).withDensity (fun x => ENNReal.ofReal (u.density x))
def law : Measure Bare.Lengths := (ENNReal.ofReal u.mass)⁻¹ • u.history.map readLength

theorem nn (x) : 0≤u.density x := prod_nonneg fun _ _ => u.nonneg _

theorem continuous : Continuous u.density := by
  apply continuous_finset_prod
  intro j _
  obtain ⟨_,rep⟩ := length_density u.smooth u.support j
  simpa [realSpin,preparedLength,cellLength] using Complex.continuous_re.comp (rep.continuous.matrix_elem 0 0)

theorem mass_pos : 0<u.mass := by
  apply u.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) u.nn (x:=lengthPoint (fun _ => 3/2))
  rw [density,UV.WilsonCharge.ElectricGraph.midpoint_cell]
  exact (prod_pos (fun _ _ => u.positive)).ne'

theorem mass_eq : u.history univ=ENNReal.ofReal u.mass := by
  rw [history,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal
    (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ u.nn)).symm

instance : IsProbabilityMeasure u.law := by
  constructor
  rw [law,Measure.smul_apply,smul_eq_mul,Measure.map_apply measurable_read MeasurableSet.univ,
    preimage_univ,mass_eq]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr u.mass_pos).ne' ENNReal.ofReal_ne_top

theorem average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Bare.Lengths → E) [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (m : Measurable f) :
    (∫ h,f h ∂u.law)=u.mass⁻¹ • ∫ x,u.density x • f (readLength x) := by
  rw [law,integral_smul_measure,integral_map measurable_read.aemeasurable m.aestronglyMeasurable,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal u.mass_pos.le,history,
    integral_withDensity_eq_integral_toReal_smul u.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (u.nn _)]

theorem read_eq (x : LengthTorus) (hx : u.density x≠0) :
    (fun j => (readLength x j:ℝ))=cellLength x := by
  funext j
  have h : u.f (cellLength x j) ≠ 0 := fun z => hx (prod_eq_zero (mem_univ j) z)
  have h' := u.support h
  exact (congrArg (max (1:ℝ)) (min_eq_right h'.2)).trans (max_eq_right h'.1)

end Density
end UV.WilsonCharge.Chart
