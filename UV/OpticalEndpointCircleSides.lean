import UV.OpticalEndpointCircleTime

/-! The two pieces of the normal angular path are read from their outer endpoints toward the common cut. The signs of the right increment and of the shared center are essential. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real UV.OpticalPairVolume

set_option maxHeartbeats 1600000

open ProbabilityTheory
namespace CircleClock

def moment (a b : ℝ) (r : Bool) (u : unitInterval) : ℝ :=
  if r then a+b-b*(u:ℝ) else a*(u:ℝ)

def feature (a b : ℝ) (r : Bool) (u : unitInterval) :=
  spot (a+b) (moment a b r u)-spot (a+b) a

def endMark (a : ℝ) (u : unitInterval) := unit a u-unit a 1

theorem on_clock {a b : ℝ} (ha : 0<a) (hb : 0<b) (r : Bool) (u : unitInterval) :
    moment a b r u∈Icc (0:ℝ) (a+b) := by
  have x := mul_le_of_le_one_right ha.le u.property.2
  have y := mul_le_of_le_one_right hb.le u.property.2
  have l := mul_nonneg ha.le u.property.1
  have m := mul_nonneg hb.le u.property.1
  cases r <;> simp only [moment,mem_Icc,if_false,Bool.false_eq_true,if_true] <;>
    constructor <;> linarith

theorem endMark_pair {a : ℝ} (ha : 0<a) (u v : unitInterval) :
    inner ℝ (endMark a u) (endMark a v)=2*a*(1-max (u:ℝ) (v:ℝ)) := by
  simp only [endMark,inner_sub_left,inner_sub_right,unit_pair ha.le,show ((1:unitInterval):ℝ)=1 from rfl,
    min_eq_left u.property.2,min_eq_right v.property.2,min_self]
  rcases le_total (u:ℝ) (v:ℝ) with h|h
  · rw [min_eq_left h,max_eq_right h];ring
  · rw [min_eq_right h,max_eq_left h];ring

theorem pair_formula {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (r s : Bool) (u v : unitInterval) :
    inner ℝ (feature a b r u) (feature a b s v)=
      2*min (moment a b r u) (moment a b s v)-2*min (moment a b r u) a-
      (2*min a (moment a b s v)-2*a) := by
  have ha' : a∈Icc (0:ℝ) (a+b) := ⟨ha.le,le_add_of_nonneg_right hb.le⟩
  have h : 0<a+b := add_pos ha hb
  rw [feature,feature,inner_sub_left,inner_sub_right,inner_sub_right,
    spot_pair h (on_clock ha hb r u) (on_clock ha hb s v),
    spot_pair h (on_clock ha hb r u) ha',spot_pair h ha' (on_clock ha hb s v),
    spot_pair h ha' ha',min_self]

theorem left_pair {a b : ℝ} (ha : 0<a) (hb : 0<b) (u v : unitInterval) :
    inner ℝ (feature a b false u) (feature a b false v)=inner ℝ (endMark a u) (endMark a v) := by
  rw [pair_formula ha hb,endMark_pair ha]
  simp only [moment,Bool.false_eq_true,if_false,min_eq_left (mul_le_of_le_one_right ha.le u.property.2),
    min_eq_right (mul_le_of_le_one_right ha.le v.property.2)]
  rcases le_total (u:ℝ) (v:ℝ) with h|h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h ha.le),max_eq_right h];ring
  · rw [min_eq_right (mul_le_mul_of_nonneg_left h ha.le),max_eq_left h];ring

theorem right_start {a b : ℝ} (hb : 0<b) (u : unitInterval) : a≤a+b-b*(u:ℝ) :=
  le_sub_iff_add_le.mpr (add_le_add le_rfl (mul_le_of_le_one_right hb.le u.property.2))

theorem right_pair {a b : ℝ} (ha : 0<a) (hb : 0<b) (u v : unitInterval) :
    inner ℝ (feature a b true u) (feature a b true v)=inner ℝ (endMark b u) (endMark b v) := by
  rw [pair_formula ha hb,endMark_pair hb]
  simp only [moment,if_true,min_eq_right (right_start (a:=a) hb u),
    min_eq_left (right_start (a:=a) hb v)]
  rcases le_total (u:ℝ) (v:ℝ) with h|h
  · rw [min_eq_right (sub_le_sub_left (mul_le_mul_of_nonneg_left h hb.le) (a+b)),max_eq_right h];ring
  · rw [min_eq_left (sub_le_sub_left (mul_le_mul_of_nonneg_left h hb.le) (a+b)),max_eq_left h];ring

theorem cross_pair {a b : ℝ} (ha : 0<a) (hb : 0<b) (u v : unitInterval) :
    inner ℝ (feature a b false u) (feature a b true v)=0 := by
  rw [pair_formula ha hb]
  have x := mul_le_of_le_one_right ha.le u.property.2
  have y := right_start (a:=a) hb v
  simp only [moment,Bool.false_eq_true,if_false,if_true,min_eq_left (x.trans y),min_eq_left x,min_eq_left y]
  ring

end CircleClock

end UV.OpticalMoment
