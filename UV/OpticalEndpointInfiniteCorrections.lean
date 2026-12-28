import UV.OpticalEndpointInfiniteRoot

/-! Realizing the soft-regime split by measurable bounded factors, with the readout evaluated at the true path time. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open ContinuousLoop

def region (k : Spatial) : Prop := ‖k‖∈Ioc (0:ℝ) 1
theorem region_m : MeasurableSet {k : Spatial|region k} :=
  measurableSet_Ioc.preimage measurable_id.norm

def temporalFactor (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) :=
  {k : Spatial | region k}.indicator (fun x=>correction (M.width (p.val t)) ‖x‖ t ν) k
def spatialFactor (k : Spatial) (ν : ℝ) :=
  {k : Spatial | region k}.indicator (fun x=>(fraction ‖x‖ ν:ℂ)) k

theorem correction_cost {p : M.Path} (hp : M.inside p) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T)
    (k : Spatial) (ν : ℝ) :
    ‖M.temporalFactor p t k ν‖≤(2+M.a+M.T)*exp M.a := by
  have h:=M.inside_point hp ht
  have u : M.width (p.val t)≤M.a := by
    rw [width,abs_of_pos h.1]
    exact mul_le_of_le_one_right M.ha.le (rpow_le_one h.1.le h.2 M.E.hg.le)
  have c:=M.width_pos h.1
  have a:=M.ha
  have z:=M.ht
  unfold temporalFactor
  by_cases d : region k
  · rw [indicator_of_mem (show k∈{x : Spatial | region x} from d)]
    refine (correction_le c.le d.1 ht.1 d.2 ν).trans ?_
    exact mul_le_mul (add_le_add (add_le_add le_rfl u) ht.2) (exp_le_exp.mpr u)
      (exp_nonneg _) (by positivity)
  rw [indicator_of_notMem (show k∉{x : Spatial | region x} from d),norm_zero]
  positivity

theorem fraction_cost (k : Spatial) (ν : ℝ) : ‖spatialFactor k ν‖≤1 := by
  unfold spatialFactor
  by_cases d : region k
  · rw [indicator_of_mem (show k∈{x : Spatial | region x} from d),Complex.norm_real,Real.norm_eq_abs]
    exact fraction_le d.1 d.2 ν
  rw [indicator_of_notMem (show k∉{x : Spatial | region x} from d),norm_zero]
  exact zero_le_one

variable {Ω : Type} [MeasurableSpace Ω] {p : Ω→M.Path} {t ν : Ω→ℝ} {k : Ω→Spatial}

theorem temporal_m (hp : Measurable p) (ht : Measurable t) (hk : Measurable k)
    (hn : Measurable ν) :
    Measurable (fun x=>M.temporalFactor (p x) (t x) (k x) (ν x)) := by
  classical
  simp only [temporalFactor,Set.indicator]
  exact Measurable.ite (region_m.preimage hk)
    (correction_m (M.width_meas.comp (M.eval_m hp ht)) hk.norm ht hn) measurable_const

theorem spatial_m (hk : Measurable k) (hn : Measurable ν) :
    Measurable (fun x=>spatialFactor (k x) (ν x)) := by
  classical
  have g : Measurable (fun x=>gain false ‖k x‖ (ν x)) := by
    simp only [gain,Bool.false_eq_true,false_or]
    exact Measurable.ite (measurableSet_lt measurable_const hk.norm) measurable_const
      (measurable_const.min (continuous_sqrt.measurable.comp
        ((hn.pow_const (2:ℕ)).add (hk.norm.pow_const (2:ℕ)))))
  simp only [spatialFactor,Set.indicator]
  exact Measurable.ite (region_m.preimage hk)
    (Complex.measurable_ofReal.comp (hk.norm.div g)) measurable_const

end Model

end UV.OpticalMoment
