import UV.RelativisticFlightTowerWeight

/-! An exact coordinate change for a countably infinite spin tower. Only the measure changes. Its normalized vectors recover counting measure on every internal line. -/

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

namespace Collar
variable (C:Collar)

def ν:Measure State:=Measure.count.withDensity (fun i=>ENNReal.ofReal (C.w i^2))
theorem weight_square:Summable (fun i=>C.w i^2):=C.finite.of_nonneg_of_le
  (fun _=>sq_nonneg _) fun i=>by rw [sq];exact mul_le_of_le_one_right (C.w_pos i).le (C.w_small i)

instance volume_finite:IsFiniteMeasure C.ν where
  measure_univ_lt_top:=by
    rw [ν,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_count]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun i=>sq_nonneg _) C.weight_square]
    exact ENNReal.ofReal_lt_top

theorem one_mass (i:State):C.ν {i}=ENNReal.ofReal (C.w i^2):=by
  rw [ν,withDensity_apply _ (measurableSet_singleton _)]
  have h:(∫⁻ j in {i},ENNReal.ofReal (C.w j^2) ∂Measure.count)=
      ∫⁻ _ in {i},ENNReal.ofReal (C.w i^2) ∂Measure.count:=by
    exact setLIntegral_congr_fun (measurableSet_singleton _) (fun j a=>by rw [mem_singleton_iff.mp a])
  rw [h,setLIntegral_const,Measure.count_singleton,mul_one]

theorem all_levels {P:State→Prop} (h:∀ᵐ i ∂C.ν,P i) (i:State):P i:=by
  by_contra a
  have v:C.ν {i}=0:=measure_mono_null (t:={i|¬P i})
    (singleton_subset_iff.mpr a) h
  rw [C.one_mass] at v
  exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (C.w_pos _))).ne' v

abbrev H:=Lp ℂ 2 C.ν
def unit (i:State) (j:State):ℂ:=if j=i then (C.w i:ℂ)⁻¹ else 0
theorem unit_mem (i:State):MemLp (C.unit i) 2 C.ν:=by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable ‖(C.w i:ℂ)⁻¹‖
  exact ae_of_all _ fun j=>by unfold unit;split;exact le_rfl;rw [norm_zero];exact norm_nonneg _
def vector (i:State):C.H:=(C.unit_mem i).toLp _
theorem entry (i j:State):C.vector i j=C.unit i j:=C.all_levels (C.unit_mem i).coeFn_toLp j

theorem single (i:State) (f:State→ℂ):
    (∫ j,C.unit i j*f j ∂C.ν)=(C.w i:ℂ)*f i:=by
  have e:(fun j=>C.unit i j*f j)=({i}:Set State).indicator (fun _=>(C.w i:ℂ)⁻¹*f i):=by
    ext j:1
    by_cases a:j=i
    · simp [a,unit]
    simp [unit,a]
  rw [e,integral_indicator (measurableSet_singleton _),setIntegral_const,measureReal_def,
    C.one_mass,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow]
  have h:(C.w i:ℂ)≠0:=by exact_mod_cast (C.w_pos i).ne'
  field_simp

end Collar

end Tower

end Model

end UV.OpticalMoment
