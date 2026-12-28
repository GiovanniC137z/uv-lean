import UV.OpticalEndpointFock
import UV.OpticalEndpointRemoval
import UV.OpticalEndpointGraphs

/-! Resolve a trace containing only one marked off-diagonal hop. The added hop is an actual spatial vertex. Both return directions and the measure-zero equal-time convention are explicit. -/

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

def gate (i : Bool) (s : ℝ) := if i then Ioo s M.T else Ioo (0:ℝ) s

def leg (φ : ℝ→ℂ) (i : Bool) (s t : ℝ) :=
  (M.gate i s).indicator (fun u=>
    if i then -(Flow.decay M.m s u*conj (φ u)) else Flow.decay (-M.m) s u*φ u) t

def bridge (p : M.Path) (φ : ℝ→ℂ) (k : Site) (i : Bool) (s t : ℝ) :=
  M.leg φ i s t * M.G p φ k (!i) (!i) (M.clip t) s

theorem splice (p : M.Path) {φ : ℝ→ℂ} (h : Continuous φ)
    (k : Site) (i : Bool) {s : ℝ} (hs : s∈Icc (0:ℝ) M.T) :
    M.G p φ k i (!i) s s =
      ∫ t,(M.onsite p k t:ℂ)*M.bridge p φ k i s t ∂M.slab := by
  have ct : Continuous (M.field p φ k) := M.drive_c p (M.charged k) h
  have b : M.gate i s ⊆ Ioc (0:ℝ) M.T := by
    intro t ht
    cases i
    · exact ⟨ht.1,ht.2.le.trans hs.2⟩
    · exact ⟨hs.1.trans_lt ht.1,ht.2.le⟩
  have m : MeasurableSet (M.gate i s) := by cases i <;> exact measurableSet_Ioo
  let f:=fun t=>(M.onsite p k t:ℂ)*M.bridge p φ k i s t
  have a : f=(M.gate i s).indicator f := by
    ext1 t
    by_cases y : t∈M.gate i s
    · rw [indicator_of_mem y]
    simp [f,bridge,leg,y]
  change _=∫ t,f t ∂M.slab
  rw [a,integral_indicator m,Measure.restrict_restrict_of_subset b]
  cases i
  · rw [G,Bool.not_false,Flow.extra_upper M.hm ct M.ht.le,intervalIntegral.integral_of_le hs.1,integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t (ht : t∈Ioo (0:ℝ) s)=>?_)
    have u:=M.clip_self (Ioc_subset_Icc_self (b ht))
    simp only [f,bridge,leg,indicator_of_mem (show t∈M.gate false s from ht),Bool.false_eq_true,
      if_false,u,G,Flow.green,if_neg (not_le_of_gt ht.2),Bool.not_false,field,drive,onsite]
    ring
  · rw [G,Bool.not_true,Flow.extra_lower M.m M.T ct,intervalIntegral.integral_of_le hs.2,integral_Ioc_eq_integral_Ioo,
      ←integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t (ht : t∈Ioo s M.T)=>?_)
    have u:=M.clip_self (Ioc_subset_Icc_self (b ht))
    simp only [f,bridge,leg,indicator_of_mem (show t∈M.gate true s from ht),
      if_true,u,G,Flow.green,if_pos ht.1.le,Bool.not_true,field,drive,onsite,map_mul,Complex.conj_ofReal]
    ring

theorem leg_bound {φ : ℝ→ℂ} (h : ∀ u,‖φ u‖=1) (i : Bool) (s t : ℝ) :
    ‖M.leg φ i s t‖≤1 := by
  unfold leg
  by_cases a : t∈M.gate i s
  · rw [indicator_of_mem a]
    cases i
    · simp only [Bool.false_eq_true,if_false,norm_mul,h,mul_one,Flow.decay,Complex.norm_real,
        Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr M.hm.le) (sub_nonneg.mpr a.2.le)
    · simp only [if_true,norm_neg,norm_mul,Complex.norm_conj,h,mul_one,Flow.decay,Complex.norm_real,
        Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos M.hm.le (sub_nonpos.mpr a.1.le)
  rw [indicator_of_notMem a,norm_zero]
  exact zero_le_one

end Model

end UV.OpticalMoment
