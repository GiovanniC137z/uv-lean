import UV.ExchangeDepthCrossLoop
import UV.ExchangeDepthGauss
import UV.ExchangeDepthOccupation

/-! The charged clock is one, two, one. After the first crossed annihilation the two remaining sites form a different pair. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped Classical

def stage₁ (q : Cross T) := Ioc (beginAt q) (second q)
def stage₂ (q : Cross T) := Ioc (second q) (third q)
def stage₃ (q : Cross T) := Ioc (third q) (stopAt q)
def occupied (q : Cross T) := Ioc (beginAt q) (stopAt q)

def countCross (q : Cross T) (v : ℝ) : ℝ :=
  if v∈occupied q then (if v∈stage₂ q then 2 else 1) else 0

theorem middle_meas : MeasurableSet {p : Cross T × ℝ | p.2∈stage₂ p.1} :=
  (measurableSet_lt (second_cont.measurable.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (third_cont.measurable.comp measurable_fst))

theorem last_meas : MeasurableSet {p : Cross T × ℝ | p.2∈stage₃ p.1} :=
  (measurableSet_lt (third_cont.measurable.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (stopAt_cont.measurable.comp measurable_fst))

theorem all_meas : MeasurableSet {p : Cross T × ℝ | p.2∈occupied p.1} :=
  (measurableSet_lt (beginAt_cont.measurable.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (stopAt_cont.measurable.comp measurable_fst))

theorem countCross_meas : Measurable (Function.uncurry (@countCross T)) :=
  Measurable.ite all_meas (Measurable.ite middle_meas measurable_const measurable_const) measurable_const

theorem count_cap (q : Cross T) (v : ℝ) : |countCross q v|≤2 := by
  unfold countCross
  split_ifs <;> norm_num

def crossedAng (q : Cross T) :=
  ∫ v in occupied q,countCross q v ^2 * clock (path q) v

theorem crossedAng_eq {q : Cross T} (hq : q∈ordered T) :
    crossedAng q=ang (path q) (countCross q) := by
  have sub : occupied q ⊆ Ioc 0 T := fun _ h => ⟨hq.1.trans h.1,h.2.trans hq.2.2.le⟩
  let f := fun v => countCross q v ^2 * clock (path q) v
  have e : (occupied q).indicator f = f := by
    ext v
    by_cases h : v∈occupied q
    · simp [h]
    · simp [h,f,countCross]
  have m : MeasurableSet (occupied q) := measurableSet_Ioc
  change (∫ v in occupied q,f v)=∫ v,f v ∂slab T
  conv_rhs => rw [←e,integral_indicator m,slab,Measure.restrict_restrict m,inter_eq_left.mpr sub]

theorem crossedAng_meas : Measurable (@crossedAng T) := by
  have ev : Continuous (fun q : Cross T × ℝ => (path q.1).val q.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp (path_cont.comp continuous_fst)).prodMk continuous_snd)
  have a := ((countCross_meas (T:=T)).pow_const (2:ℕ)).mul (ev.measurable.inv.pow_const (8:ℕ))
  have m := (a.indicator all_meas).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℝ))
  convert m.measurable using 1
  funext q
  exact (integral_indicator (μ:=volume) (s:=occupied q)
    (f:=fun v => countCross q v ^2 * clock (path q) v) measurableSet_Ioc).symm

def residStart (flip : Bool) (q : Cross T) :=
  if flip then startPoint q 2 else startPoint q 0
def residStep (flip : Bool) (q : Cross T) :=
  if flip then startPoint q 1-startPoint q 2 else startPoint q 3-startPoint q 0

def crossX (flip : Bool) (q : Cross T) (v : ℝ) : Fin 2→Spatial :=
  ![if v∈stage₃ q then residStart flip q else startPoint q 0,startPoint q 2]

def crossZ (L : ℝ) (flip : Bool) (q : Cross T) (v : ℝ) : Fin 2→Spatial :=
  ![if v∈occupied q then (if v∈stage₃ q then residStep flip q else step L q 0) else 0,
    if v∈stage₂ q then step L q 2 else 0]

theorem crossX_meas (flip : Bool) (i : Fin 2) :
    Measurable (fun p : Cross T × ℝ => crossX flip p.1 p.2 i) := by
  have m : Measurable (@residStart T flip) := by unfold residStart; cases flip <;> simp <;> fun_prop
  fin_cases i
  · exact Measurable.ite last_meas (m.comp measurable_fst)
      ((start_cont 0).measurable.comp measurable_fst)
  · exact (start_cont 2).measurable.comp measurable_fst

theorem crossZ_meas (L : ℝ) (flip : Bool) (i : Fin 2) :
    Measurable (fun p : Cross T × ℝ => crossZ L flip p.1 p.2 i) := by
  have m : Measurable (@residStep T flip) := by unfold residStep; cases flip <;> simp <;> fun_prop
  fin_cases i
  · exact Measurable.ite all_meas (Measurable.ite last_meas (m.comp measurable_fst)
      ((step_meas L 0).comp measurable_fst)) measurable_const
  · exact Measurable.ite middle_meas ((step_meas L 2).comp measurable_fst) measurable_const

def crossedGauss (L : ℝ) (flip : Bool) (q : Cross T) :=
  gaussAction (2*π/L) (L^3) (path q) (crossX flip q) (crossZ L flip q)

theorem crossedGauss_meas (L : ℝ) (flip : Bool) : Measurable (@crossedGauss T L flip) :=
  meas_gaussAction _ _ (x:=crossX flip) (z:=crossZ L flip) path_cont.measurable
    (crossX_meas flip) (crossZ_meas L flip)

end UV.BandExchange
