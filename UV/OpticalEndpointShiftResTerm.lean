import UV.OpticalEndpointShiftCyclesLog
import UV.OpticalEndpointShiftReturnWord
import UV.OpticalEndpointShiftCycleTime

/-! Undoing the clock reweighting on each individual hopping length. The two opened flips remain in their original time order. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping

def lengthLaw (n:ℕ) := (M.weightedTimes n).map (encode n)
theorem length_finite (small:2*|M.g|<M.m) (n:ℕ) : IsFiniteMeasure (M.lengthLaw n) := by
  letI:=M.strings_finite small
  exact ⟨lt_of_le_of_lt (Measure.le_sum M.lengthLaw n univ) (measure_lt_top M.strings univ)⟩

def resTerm (V:ℝ→ℂ) (i:Bool) (t:ℝ) (z:Tape) (y:ℝ) :=
  (-1/((z.1:ℂ)+2))*M.returnAt V i t z y
theorem res_m {Ω:Type} [MeasurableSpace Ω] {V:Ω→ℝ→ℂ} {t y:Ω→ℝ} {z:Ω→Tape}
    (m:Measurable (Function.uncurry V)) (i:Bool) (ht:Measurable t) (hz:Measurable z) (hy:Measurable y) :
    Measurable (fun a=>M.resTerm (V a) i (t a) (z a) (y a)) := by
  have a:Measurable (fun x=>V x (y x)):=m.comp (f:=fun x:Ω=>(x,y x)) (measurable_id.prodMk hy)
  have b:Measurable (fun x=>V x (t x)):=m.comp (f:=fun x:Ω=>(x,t x)) (measurable_id.prodMk ht)
  have c:Measurable (fun x=>(-1:ℂ)/((z x).1+2)):=by fun_prop
  exact c.mul (((flip_m a i).mul (M.bareSlot_m _ hy ht)).mul
    ((flip_m b _).mul (M.paid_m (w:=V) m i i ht hy hz)))

variable {V:ℝ→ℂ}
theorem res_b (b:∀ t,‖V t‖≤|M.g|) (i:Bool) (t:ℝ) (z:Tape) (y:ℝ) :
    ‖M.resTerm V i t z y‖≤|M.g| * ‖V t‖ := by
  rw [resTerm,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (cycleRoot_small (i,t,0,z))).trans ?_
  simp only [returnAt,norm_mul,flip_price]
  exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) ((M.bareSlot_le ..).trans
    (M.bareDecay_range ..).2)).trans (b _))
    (mul_le_of_le_one_right (norm_nonneg _) (M.paid_unit b ..)) (by positivity) (abs_nonneg _)

theorem res_original (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (i:Bool) (t y:ℝ) (n:ℕ) :
    (∫ z,M.resTerm V i t z y ∂M.lengthLaw n) =
      (-1/((n:ℂ)+2))*flipEntry i (V y)*
        (M.bareSlot (!i) y t*flipEntry (!i) (V t)*M.jet V i y n i t) := by
  have m:Measurable (fun z=>M.resTerm V i t z y) :=
    M.res_m (V:=fun _=>V) (v.measurable.comp measurable_snd) i measurable_const measurable_id measurable_const
  rw [lengthLaw,integral_map (encode_m n).aemeasurable m.aestronglyMeasurable,weightedTimes,
    integral_withDensity_eq_integral_toReal_smul (M.costTimes_m n).ennreal_ofReal
      (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) _,jet,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x=>?_
  dsimp only
  rw [ENNReal.toReal_ofReal (M.costTimes_nn ..),Complex.real_smul,←M.paid_original b]
  unfold resTerm returnAt
  change (M.costTimes n x:ℂ)*((-1/((n:ℂ)+2))*_)=_
  ring

end Model

end UV.OpticalMoment
