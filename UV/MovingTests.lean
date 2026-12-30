import UV.MovingVerdict
import UV.MovingRates

/-! Away from the tip the free determinant is bounded on each closed interval. At the tip a reciprocal-radius lower bound prevents integration. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}

open UV.HeatLinkDeterminant
variable {m κ α C : ℝ} {w : ℝ → ℝ} {B : NormalReciprocalBasis}


variable {b : NormalReciprocalBasis}
def tested (b : NormalReciprocalBasis) (m κ α N : ℝ) (w : ℝ → ℝ) (r : ℝ) :=
  w r * exp (radialVacuumLog b m κ (r^α)) * r^(-N)

theorem rest (hα : 0<α) (hm : 0<m) (hk : 0<κ) {N : ℝ} (hn : 0≤N) (hw : ∀ r∈Ioc (0:ℝ) 1, 0≤w r)
    (hi : IntegrableOn w (Ioc 0 1)) (hf : ∀ᶠ r in 𝓝[>] (0:ℝ), tested b m κ α N w r≤1) :
    IntegrableOn (tested b m κ α N w) (Ioc 0 1) := by
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hf
  let C := exp (radialVacuumLog b m κ (a^α))*a^(-N)
  have hC : 0<C := mul_pos (exp_pos _) (rpow_pos_of_pos ha _)
  have he : Measurable (fun r => exp (radialVacuumLog b m κ (r^α))) :=
    Real.measurable_exp.comp ((radialVacuumLog_measurable b m κ).comp (measurable_id.pow_const α))
  have hs : AEStronglyMeasurable (tested b m κ α N w) (volume.restrict (Ioc 0 1)) :=
    (hi.aestronglyMeasurable.mul he.aestronglyMeasurable).mul (measurable_id.pow_const (-N)).aestronglyMeasurable
  apply ((integrable_const (1:ℝ)).add (hi.mul_const C)).mono' hs
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr0 := hr.1
  have hnn := hw r hr
  rw [Real.norm_of_nonneg (show 0 ≤ tested b m κ α N w r by unfold tested; positivity)]
  dsimp only [Pi.add_apply]
  rcases le_total r a with hlt|hlt
  · exact (h (show r∈Ioc 0 a from ⟨hr0,hlt⟩)).trans (le_add_of_nonneg_right (by positivity))
  have H : radialVacuumLog b m κ (r^α) ≤ radialVacuumLog b m κ (a^α) := by
    have hpa := rpow_pos_of_pos ha α
    have hle := rpow_le_rpow ha.le hlt hα.le
    rw [radialVacuumLog_eq b hm hk (rpow_pos_of_pos hr0 α), radialVacuumLog_eq b hm hk hpa]
    exact freeLog_antitone b hm (sqrt_pos.mpr (mul_pos hk hpa))
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hk.le))
  rw [tested,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (exp_le_exp.mpr H) (rpow_le_rpow_of_nonpos ha hlt (neg_nonpos.mpr hn))
      (rpow_nonneg hr0.le _) (exp_pos _).le) hnn).trans (le_add_of_nonneg_left zero_le_one)

theorem fails (hf : ∀ᶠ r in 𝓝[>] (0:ℝ), r^(-1:ℝ) ≤ tested b m κ α 0 w r) :
    ¬IntegrableOn (tested b m κ α 0 w) (Ioc 0 1) := by
  intro hi
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hf
  have hp : 0 < min a 1 := lt_min ha zero_lt_one
  have hu : IntegrableOn (fun r : ℝ => r^(-1:ℝ)) (Ioc 0 (min a 1)) := by
    apply (hi.mono_set (Ioc_subset_Ioc_right (min_le_right ..))).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (rpow_nonneg hr.1.le _)]
    exact h (show r∈Ioc 0 a from ⟨hr.1,hr.2.trans (min_le_left ..)⟩)
  exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hp).mp
    (hu.mono_set Ioo_subset_Ioc_self))

end UV.MovingCollar
