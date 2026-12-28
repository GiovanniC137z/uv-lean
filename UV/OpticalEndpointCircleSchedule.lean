import UV.OpticalEndpointCircleSeveral
import UV.OpticalEndpointCircleWeighted

/-! Every ordered sequence of possibly different angular modes has exactly the clock heat weight. Disjoint interiors allow coincident endpoints and zero-length intervals. -/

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
def increment (p : M.Path) (s t : ℝ) :=
  spot (M.clock p M.T) (M.clock p t)-spot (M.clock p M.T) (M.clock p s)

theorem increment_read (p : M.Path) (θ : Theta) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) M.T) (ht : t∈Icc (0:ℝ) M.T) :
    ∀ᵐ z ∂noise,M.angle (M.plant p z θ) t-M.angle (M.plant p z θ) s =
      ((z (M.increment p s t):ℝ):Theta) := by
  let c:=M.clock p M.T
  filter_upwards [stretch_read c (stamp c (M.clock p t)),stretch_read c (stamp c (M.clock p s)),
    sub_eval (spot c (M.clock p t)) (spot c (M.clock p s))] with z x y h
  rw [M.plant_angle,M.plant_angle,add_sub_add_left_eq_sub,←AddCircle.coe_sub,sub_sub_sub_cancel_right,
    index,index,M.clip_self ht,M.clip_self hs,increment]
  exact congrArg (fun r : ℝ=>(r:Theta)) ((congrArg₂ (·-·) x y).trans h.symm)

theorem scheduled_heat {ι : Type} [Fintype ι] (p : M.Path) (θ : Theta) (j : ι→ℤ) (s t : ι→ℝ)
    (hs : ∀ i,s i∈Icc 0 M.T) (ht : ∀ i,t i∈Icc 0 M.T)
    (h : ∀ i,s i≤t i) (sep : ∀ i k,i≠k→t i≤s k ∨ t k≤s i) :
    (∫ z,∏ i,fourier (j i) (M.angle (M.plant p z θ) (t i)-M.angle (M.plant p z θ) (s i)) ∂noise) =
    ∏ i,(Real.exp (-((j i:ℝ)^2*(M.clock p (t i)-M.clock p (s i)))):ℂ) := by
  let V₀ (i : ι):=M.increment p (s i) (t i)
  have e : (∫ z,∏ i,fourier (j i) (M.angle (M.plant p z θ) (t i)-M.angle (M.plant p z θ) (s i)) ∂noise) =
      ∫ z,∏ i,fourier (j i) ((z (V₀ i):ℝ):Theta) ∂noise := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun i=>M.increment_read p θ (hs i) (ht i))] with z h
    exact Finset.prod_congr rfl fun i _=>congrArg (fourier (j i)) (h i)
  have o (i k : ι) (a : i≠k) : inner ℝ (V₀ i) (V₀ k)=0 :=
    no_overlap (M.cycle p) (M.clock_range p (hs i)) (M.clock_range p (ht i))
      (M.clock_range p (hs k)) (M.clock_range p (ht k))
      (M.clock_order p (hs i) (ht i) (h i)) (M.clock_order p (hs k) (ht k) (h k))
      ((sep i k a).imp (M.clock_order p (ht i) (hs k)) (M.clock_order p (ht k) (hs i)))
  have a (i : ι) : ‖V₀ i‖^2=2*(M.clock p (t i)-M.clock p (s i)) :=
    spot_diff (M.cycle p) (M.clock_range p (hs i)) (M.clock_range p (ht i))
      (M.clock_order p (hs i) (ht i) (h i))
  rw [e,gaussian_word,chainNorm V₀ j o,←Complex.ofReal_prod,←Real.exp_sum]
  apply congrArg Complex.ofReal
  apply congrArg Real.exp
  rw [Finset.sum_div,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [a]
  ring

end Model

end UV.OpticalMoment
