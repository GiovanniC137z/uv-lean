import UV.CriticalWilsonAtZero

/-! Finite Jensen bound for the absolute Fourier envelope. Padding a partial sum with the point zero allows the same normalization at all truncations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.JointSource

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders
open UV.ResumeCurvatureRawBounds UV.ContinueCurvatureGaussian UV.HeatLinkProbe
local notation "Slot" => ModeSlot 4

theorem padded_jensen {ι : Type} (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Summable w) (r : ℝ) (t : Finset ι) :
    exp (r * ∑ i ∈ t, w i * x i) ≤
      1 + ∑ i ∈ t, w i * exp (r * (1 + ∑' j, w j) * x i) := by
  let A := 1 + ∑' j, w j
  have ha : 1 ≤ A := le_add_of_nonneg_right (tsum_nonneg hw)
  have hp := zero_lt_one.trans_le ha
  let p := fun i => A⁻¹ * w i
  have hn (i) : 0 ≤ p i := mul_nonneg (inv_nonneg.mpr hp.le) (hw _)
  have hh : ∑ i ∈ t, p i ≤ 1 := by
    unfold p
    rw [←Finset.mul_sum,←div_eq_inv_mul]
    exact (div_le_one hp).mpr ((s.sum_le_tsum t (fun i _ => hw i)).trans
      (le_add_of_nonneg_left zero_le_one))
  have l := convexOn_exp.map_add_sum_le (p:=fun i => r*A*x i)
    (fun i (_ : i ∈ t) => hn i) (sub_add_cancel 1 (∑ i ∈ t, p i))
    (fun _ _ => mem_univ _) (sub_nonneg.mpr hh) (mem_univ (0:ℝ))
  have e (i) : p i * (r*A*x i) = r * (w i*x i) := by
    unfold p
    field_simp
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one,e,←Finset.mul_sum] at l
  refine l.trans (add_le_add (sub_le_self _ (Finset.sum_nonneg fun i _ => hn i)) ?_)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  exact mul_le_of_le_one_left (hw _) (inv_le_one_of_one_le₀ ha)

def slotWeight (i : Slot) := rawRegularization i.1

theorem slot_nonneg (i : Slot) : 0 ≤ slotWeight i := rawRegularization_nonneg _

theorem slot_summable : Summable slotWeight := by
  apply (summable_prod_of_nonneg slot_nonneg).2
  refine ⟨fun _ => summable_of_finite_support (Set.toFinite _), ?_⟩
  simp only [slotWeight, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  exact rawRegularization_summable.mul_left _

end UV.CriticalWilson.JointSource
