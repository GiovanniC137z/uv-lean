import UV.RelativisticFlightHeat
import UV.RelativisticFlightLoss

/-! A disjoint exhaustion in inverse square-root heat lapse. The first bin includes all large lapses, and every positive lapse is included exactly once. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def edge (s:ℕ):ℝ:=match s with
  | 0=>0
  | n+1=>4^n
abbrev bin (s:ℕ):=Ioc (edge s) (edge (s+1))

theorem edge_mono:Monotone edge:=by
  refine monotone_nat_of_le_succ fun n=>?_
  cases n with
  | zero=>simp [edge]
  | succ n=>simp only [edge];exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
theorem bin_pos (n:ℕ):bin n⊆Ioi 0:=fun _ h=>
  lt_of_le_of_lt (show 0≤edge n from edge_mono (Nat.zero_le n)) h.1
theorem bins_disjoint:Pairwise (Function.onFun Disjoint bin):=by
  intro m n h
  rcases lt_or_gt_of_ne h with l|l
  · exact Ioc_disjoint_Ioc_of_le (edge_mono (show m+1≤n from l))
  exact (Ioc_disjoint_Ioc_of_le (edge_mono (show n+1≤m from l))).symm

theorem bins_cover:(⋃ s,bin s)=Ioi 0:=by
  refine subset_antisymm (iUnion_subset bin_pos) ?_
  intro x hx
  have h:∃ n:ℕ,x≤(4:ℝ)^n:=((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<4)).eventually (eventually_ge_atTop x)).exists
  apply mem_iUnion.mpr
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  cases a:Nat.find h with
  | zero=>exact hx
  | succ n=>exact lt_of_not_ge (Nat.find_min h (show n<Nat.find h by rw [a];omega))

def speed (m v:ℝ):=survival m v/√π
theorem speed_pos (m v:ℝ):0<speed m v:=div_pos (survival_pos ..) (by positivity)
theorem speed_m (m:ℝ):Measurable (speed m):=by unfold speed survival;fun_prop
theorem speed_bound (m v:ℝ):speed m v≤1/√π:=
  div_le_div_of_nonneg_right (survival_le ..) (by positivity)

def rate (m:ℝ) (s:ℕ):Measure ℝ:=
  (volume.restrict (bin s)).withDensity (fun v=>ENNReal.ofReal (speed m v))
def speeds (m:ℝ):Measure ℝ:=
  (volume.restrict (Ioi 0)).withDensity (fun v=>ENNReal.ofReal (speed m v))

theorem rate_sum (m:ℝ):Measure.sum (rate m)=speeds m:=by
  rw [speeds,←bins_cover,Measure.restrict_iUnion bins_disjoint (fun _=>measurableSet_Ioc),
    withDensity_sum]
  rfl

instance (m:ℝ) (s:ℕ):IsFiniteMeasure (rate m s):=by
  constructor
  rw [rate,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  refine lt_of_le_of_lt (lintegral_mono fun v=>ENNReal.ofReal_le_ofReal (speed_bound m v)) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)


end UV.Flight
