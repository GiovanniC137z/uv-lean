import UV.OpticalEndpointShiftSchedule
import UV.MovingAngularNovClosure

/-! A pair of lifted times has covariance twice the clock time after the later hop. This converts arbitrary unsorted products, including ties, to the chronological angular potential. -/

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
attribute [local instance] RadialCut.lawProb radial_stationary


def futureMark (a s t:ℝ) : ℝ := if s≤t then a else 0

def afterHop (p:M.Path) (s:ℝ) : V := M.increment p M.T s

theorem after_pair (p:M.Path) {s t:ℝ} (hs:s∈Icc (0:ℝ) M.T) (ht:t∈Icc (0:ℝ) M.T) :
    inner ℝ (M.afterHop p s) (M.afterHop p t) = 2*(M.clock p M.T-M.clock p (max s t)) := by
  have a:=M.clock_range p hs
  have b:=M.clock_range p ht
  have c:=M.clock_range p (right_mem_Icc.mpr M.ht.le)
  rw [afterHop,afterHop,increment,increment,inner_sub_left,inner_sub_right,inner_sub_right,
    spot_pair (M.cycle p) a b,spot_pair (M.cycle p) a c,spot_pair (M.cycle p) c b,
    spot_pair (M.cycle p) c c,min_self,min_eq_left a.2,min_eq_right b.2]
  rcases le_total s t with h|h
  · rw [max_eq_right h,min_eq_left (M.clock_order p hs ht h)]
    ring
  · rw [max_eq_left h,min_eq_right (M.clock_order p ht hs h)]
    ring

def costPair (p:M.Path) (a b s t u:ℝ) :=
  futureMark a s u*futureMark b t u*(p.val u)⁻¹^8

theorem costPair_eq (p:M.Path) (a b s t:ℝ) :
    M.costPair p a b s t=(Ici (max s t)).indicator (fun u=>a*b*(p.val u)⁻¹^8) := by
  funext u
  simp only [costPair,futureMark,indicator,mem_Ici,max_le_iff]
  split_ifs <;> simp_all

theorem costPair_int (p:M.Path) (a b s t:ℝ) : Integrable (M.costPair p a b s t) M.slab := by
  rw [M.costPair_eq]
  have i:Integrable (fun u=>(p.val u)⁻¹^8) M.slab :=
    (M.speed p).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact (i.const_mul (a*b)).indicator measurableSet_Ici

theorem costPair_total (p:M.Path) (a b:ℝ) {s t:ℝ}
    (hs:s∈Icc (0:ℝ) M.T) (ht:t∈Icc (0:ℝ) M.T) :
    (∫ u,M.costPair p a b s t u ∂M.slab)=
      inner ℝ (a • M.afterHop p s) (b • M.afterHop p t)/2 := by
  have hm:max s t∈Icc (0:ℝ) M.T:=⟨le_max_of_le_left hs.1,max_le hs.2 ht.2⟩
  have e:Ioi (max s t) ∩ Ioc 0 M.T=Ioc (max s t) M.T := by
    ext u
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hm.1.trans_lt h.1,h.2⟩⟩
  rw [M.costPair_eq,integral_indicator measurableSet_Ici,
    setIntegral_congr_set Ioi_ae_eq_Ici.symm,slab,Measure.restrict_restrict measurableSet_Ioi,e,
    integral_const_mul,←intervalIntegral.integral_of_le hm.2,real_inner_smul_left,real_inner_smul_right,
    M.after_pair p hs ht]
  have h:=intervalIntegral.integral_add_adjacent_intervals
    (M.speed_int p (left_mem_Icc.mpr M.ht.le) hm) (M.speed_int p hm (right_mem_Icc.mpr M.ht.le))
  unfold clock
  rw [←h]
  ring

end Model

end UV.OpticalMoment
