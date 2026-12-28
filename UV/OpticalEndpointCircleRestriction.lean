import UV.OpticalEndpointCircleConditional

/-! Both restrictions run from the external endpoint to the center. The clamped extension outside the slab is the one used by the continuous radial law. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
namespace RadialCut
attribute [local instance] lawProb
variable {T : ℝ}

open private UV.OpticalPairVolume.recorded UV.OpticalPairVolume.recorded_measurable
  UV.OpticalPairVolume.timeCoordinate UV.OpticalPairVolume.observedPath from UV.NeutralTipContinuousPath

def cap (T t : ℝ) := min T (max 0 t)

theorem cap_c (T : ℝ) : Continuous (cap T) :=
  continuous_const.min (continuous_const.max continuous_id)

theorem cap_in (hT : 0<T) (t : ℝ) : cap T t ∈ Icc 0 T :=
  ⟨le_min hT.le (le_max_left _ _),min_le_left _ _⟩

theorem cap_val {t : ℝ} (h : t∈Icc (0:ℝ) T) : cap T t=t :=
  (congrArg (min T) (max_eq_right h.1)).trans (min_eq_right h.2)

theorem full (hT : 0<T) (t : ℝ) :
    ∀ᵐ p ∂neutralContinuousRadialLaw hT, p.val (cap T t)=p.val t := by
  have m : MeasurableSet {p : RadialHistory T | p.val (cap T t)=p.val t} :=
    measurableSet_eq_fun (observe _) (observe _)
  rw [neutralContinuousRadialLaw,ae_map_iff (UV.OpticalPairVolume.recorded_measurable hT) m]
  have e : UV.OpticalPairVolume.timeCoordinate T (cap T t)=UV.OpticalPairVolume.timeCoordinate T t := by
    rcases lt_or_ge t 0 with ht|ht
    · apply Subtype.ext
      have z : 1 ≤ (T-t)/T := (one_le_div hT).mpr (by linarith)
      change (projIcc 0 1 zero_le_one ((T-cap T t)/T):ℝ)=(projIcc 0 1 zero_le_one ((T-t)/T):ℝ)
      simp [projIcc,cap,max_eq_left ht.le,min_eq_right hT.le,div_self hT.ne',
        min_eq_left z]
    rcases le_or_gt t T with hu|hu
    · rw [cap_val ⟨ht,hu⟩]
    apply Subtype.ext
    have z : (T-t)/T≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le
    change (projIcc 0 1 zero_le_one ((T-cap T t)/T):ℝ)=(projIcc 0 1 zero_le_one ((T-t)/T):ℝ)
    simp [projIcc,cap,max_eq_right ht,min_eq_left hu.le,z]
  exact ae_of_all _ fun x=>congrArg (UV.OpticalPairVolume.observedPath x) e

def localTime (T : ℝ) (r : Bool) (t : ℝ) :=
  if r then T-cap (T/2) t else cap (T/2) t

theorem local_c (T : ℝ) (r : Bool) : Continuous (localTime T r) := by
  cases r
  · exact cap_c _
  · exact continuous_const.sub (cap_c _)

theorem local_in (hT : 0<T) (r : Bool) (t : ℝ) : localTime T r t ∈ Icc (0:ℝ) T := by
  have g := cap_in (half_pos hT) t
  cases r <;> simp only [localTime,Bool.false_eq_true,if_true,if_false,mem_Icc] <;>
    constructor <;> linarith [g.1,g.2]

def portion (hT : 0<T) (r : Bool) (p : RadialHistory T) : RadialHistory (T/2) :=
  ⟨p.val.comp ⟨localTime T r,local_c _ _⟩,fun t _=>p.property _ (local_in hT r t)⟩

theorem portion_m (hT : 0<T) (r : Bool) : Measurable (portion hT r) :=
  (show Continuous (portion hT r) from
    ((ContinuousMap.continuous_precomp (Z:=ℝ) (⟨localTime T r,local_c _ _⟩ : C(ℝ,ℝ))).comp
      continuous_subtype_val).subtype_mk _).measurable

theorem portion_eval (hT : 0<T) (r : Bool) (p : RadialHistory T) (t : ℝ) :
    (portion hT r p).val t=p.val (localTime T r t) := rfl

theorem portion_at (hT : 0<T) (r : Bool) (p : RadialHistory T) {t : ℝ} (ht : t∈Icc (0:ℝ) (T/2)) :
    (portion hT r p).val t=p.val (if r then T-t else t) := by
  rw [portion_eval,localTime,cap_val ht]

theorem portion_full (hT : 0<T) (r : Bool) (p : RadialHistory T) (t : ℝ) :
    (portion hT r p).val (cap (T/2) t)=(portion hT r p).val t := by
  rw [portion_at hT r p (cap_in (half_pos hT) _)]
  rfl

def pair (hT : 0<T) (p : RadialHistory T) := (portion hT false p, portion hT true p)
theorem pair_m (hT : 0<T) : Measurable (pair hT) :=
  (portion_m hT _).prodMk (portion_m hT _)

end RadialCut

end UV.OpticalMoment
