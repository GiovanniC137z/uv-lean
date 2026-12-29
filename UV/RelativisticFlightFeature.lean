import UV.RelativisticFlightRatio
import UV.RelativisticFlightJumpPowers
import UV.SwitchedFinishLattice

/-! The scalar variance used in the Maxwell estimate is the sum of all transverse torus modes and the continuous carrier frequency. The chord is exactly the one used on the sample path. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

variable {W E:Type} [MeasurableSpace W] {P:Measure W}
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E]

theorem countable_m {J:Type} [Countable J] {g:J→W→E} (h:∀ n,Measurable (g n)):
    Measurable (fun w=>∑' n,g n w):=by
  let f:=fun (D:Finset J) w=>∑ i∈D,g i w
  have m:∀ D,Measurable (f D):=fun D=>Finset.measurable_sum D fun i _=>h i
  have s:MeasurableSet {w|Summable fun i=>g i w}:=measurableSet_exists_tendsto (l:=atTop) m
  have e:(fun w=>∑' n,g n w)={w|Summable fun i=>g i w}.indicator
      (fun w=>limUnder atTop (fun D=>f D w)):=by
    funext w
    by_cases a:Summable fun i=>g i w
    · rw [indicator_of_mem (show w∈{w|Summable fun i=>g i w} from a)]
      exact a.hasSum.limUnder_eq.symm
    rw [indicator_of_notMem (show w∉{w|Summable fun i=>g i w} from a),tsum_eq_zero_of_not_summable a]
  rw [e]
  exact (StronglyMeasurable.limUnder (l:=atTop) (fun D=>(m D).stronglyMeasurable)).measurable.indicator s


theorem same_chord (x:ℝ):UV.NeutralTipMaxwell.segment x=chord x:=by
  rw [UV.NeutralTipMaxwell.segment,intervalIntegral.integral_of_le zero_le_one,chord]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  dsimp only [cis]
  rw [Complex.ofReal_mul]
  congr 1;ring

def feature (δ:Fin 3→ℝ) (V a:ℝ) (z:S):=√(UV.NeutralTipMaxwell.variance δ V (a+‖z‖) z)
theorem feature_m (δ:Fin 3→ℝ) (V a:ℝ):Measurable (feature δ V a):=by
  unfold feature UV.NeutralTipMaxwell.variance
  refine Measurable.sqrt (Measurable.div_const (countable_m
    (g:=fun k z=>UV.NeutralTipMaxwell.transverseTerm δ (a+‖z‖) z k) ?_) _)
  intro k
  unfold UV.NeutralTipMaxwell.transverseTerm
  simp only [same_chord]
  have b:Measurable (fun z:S=>UV.NeutralTipMaxwell.weight δ (a+‖z‖) k):=by
    unfold UV.NeutralTipMaxwell.weight
    split
    · exact measurable_const
    fun_prop
  exact (b.mul (((ℝ ∙ orderedTorusMomentum δ k)ᗮ.starProjection.continuous.measurable.norm).pow_const _)).mul
    ((chord_m.comp (dot_m measurable_const measurable_id)).norm.pow_const _)

theorem sum_pos_power (x y:ℝ) (a:0≤x) (b:0≤y) (n:ℕ):
    (x+y)^n≤2^n*(x^n+y^n):=by
  have e:x+y≤2*max x y:=by rw [two_mul];exact add_le_add (le_max_left ..) (le_max_right ..)
  refine (pow_le_pow_left₀ (add_nonneg a b) e n).trans ?_
  rw [mul_pow];apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with h|h
  · rw [max_eq_right h];exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h];exact le_add_of_nonneg_right (by positivity)


end UV.Flight
