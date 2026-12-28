import UV.OpticalEndpointCircleHistory

/-! The geometric clock is additive before averaging. It runs oppositely on the reflected half and uses the same radial sample throughout. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
def cut (r : Bool) (p : M.Path) : M.half.Path := portion M.ht r p
theorem cut_m (r : Bool) : Measurable (M.cut r) := portion_m M.ht r

theorem cut_val (r : Bool) (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.half.T) :
    (M.cut r p).val t=p.val (if r then M.T-t else t) := portion_at M.ht r p ht

def timer (p : M.Path) (r : Bool) := M.half.clock (M.cut r p) M.half.T

theorem timer_m (r : Bool) : Measurable (fun p=>M.timer p r) :=
  M.half.period_m.comp (M.cut_m r)

theorem timer_pos (p : M.Path) (r : Bool) : 0<M.timer p r := M.half.cycle (M.cut r p)

theorem clock_first (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.half.T) :
    M.half.clock (M.cut false p) t=M.clock p t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  simp only [M.cut_val false p (show s∈Icc (0:ℝ) M.half.T from ⟨hs.1,hs.2.trans ht.2⟩),
    Bool.false_eq_true,if_false]

theorem clock_second (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.half.T) :
    M.half.clock (M.cut true p) t=M.clock p M.T-M.clock p (M.T-t) := by
  have mid : M.T-t ∈ Icc (0:ℝ) M.T := by
    change t∈Icc (0:ℝ) (M.T/2) at ht
    constructor <;> linarith [M.ht,ht.1,ht.2]
  calc
    _ = ∫ u in (0:ℝ)..t,(p.val (M.T-u))⁻¹^8 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro s hs
      simp only [M.cut_val true p (show s∈Icc (0:ℝ) M.half.T from ⟨hs.1,hs.2.trans ht.2⟩),if_true]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (fun s=>(p.val s)⁻¹^8),sub_zero]
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (M.speed_int p (left_mem_Icc.mpr M.ht.le) mid)
        (M.speed_int p mid (right_mem_Icc.mpr M.ht.le)))

theorem timer_left (p : M.Path) : M.timer p false=M.clock p M.half.T :=
  M.clock_first p (right_mem_Icc.mpr M.half.ht.le)

theorem timer_sum (p : M.Path) : M.timer p false+M.timer p true=M.clock p M.T := by
  rw [M.timer_left,timer,M.clock_second p (right_mem_Icc.mpr M.half.ht.le),
    show M.T-M.half.T=M.half.T by change M.T-M.T/2=M.T/2;ring,add_sub_cancel]

theorem visit (p : M.Path) (r : Bool) {t : ℝ} (ht : t∈Icc (0:ℝ) M.half.T) :
    CircleClock.moment (M.timer p false) (M.timer p true) r (M.half.index (M.cut r p) t)=
      M.clock p (if r then M.T-t else t) := by
  have e : M.timer p r * (M.half.index (M.cut r p) t : ℝ) = M.half.clock (M.cut r p) t := by
    rw [M.half.index_exact (M.cut r p) ht]
    exact mul_div_cancel₀ _ (M.timer_pos p r).ne'
  cases r
  · simp only [CircleClock.moment,Bool.false_eq_true,if_false,e,M.clock_first p ht]
  · simp only [CircleClock.moment,if_true,M.timer_sum,e,M.clock_second p ht,sub_sub_cancel]

theorem clock_growth (p : M.Path) : StrictMonoOn (M.clock p) (Icc (0:ℝ) M.T) := by
  intro s hs t ht h
  have e : M.clock p s+(∫ x in s..t,(p.val x)⁻¹^8)=M.clock p t :=
    intervalIntegral.integral_add_adjacent_intervals
      (M.speed_int p (left_mem_Icc.mpr M.ht.le) hs) (M.speed_int p hs ht)
  have a : 0<p.val s := p.property _ hs
  rw [←e]
  exact lt_add_of_pos_right _ (intervalIntegral.integral_pos h
    ((M.speed p).mono (Icc_subset_Icc hs.1 ht.2)) (fun _ _=>by positivity)
    ⟨s,left_mem_Icc.mpr h.le,by positivity⟩)

end Model

end UV.OpticalMoment
