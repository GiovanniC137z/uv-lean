import UV.OpticalEndpointIncoming

/-! Joint path, momentum and time measurability for the exact columns. This argument integrates only deterministic ordered times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem moving_window {u v : Ω→ℝ} {F : Ω→ℝ→E}
    (hu : Measurable u) (hv : Measurable v) (h : Measurable (Function.uncurry F)) :
    Measurable (fun q => ∫ t in Ioc (u q) (v q),F q t) := by
  let S := {z : Ω × ℝ | z.2∈Ioc (u z.1) (v z.1)}
  have m : MeasurableSet S :=
    (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hv.comp measurable_fst))
  have a := (h.indicator m).stronglyMeasurable.integral_prod_right' (ν:=volume)
  convert a.measurable using 1
  funext q
  rw [←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp [Set.indicator,S]

theorem moving_integral {u v : Ω→ℝ} {F : Ω→ℝ→E}
    (hu : Measurable u) (hv : Measurable v) (h : Measurable (Function.uncurry F)) :
    Measurable (fun q => ∫ t in u q..v q,F q t) :=
  (moving_window hu hv h).sub (moving_window hv hu h)

variable {V : Ω→ℝ→ℂ} (m : ℝ)
theorem iter_m (mV : Measurable (Function.uncurry V)) (n : ℕ) :
    Measurable (fun z : Ω × ℝ=>iter m (V z.1) n z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let j : (Ω × ℝ) × ℝ → Ω × ℝ := fun z=>(z.1.1,z.2)
    have h : Measurable j := measurable_fst.fst.prodMk measurable_snd
    have b : Measurable (fun z : (Ω × ℝ) × ℝ =>
        drive m (V z.1.1 z.2) (iter m (V z.1.1) n z.2)) :=
      ((measurable_const.mul (ih.comp h).fst).add ((mV.comp h).mul (ih.comp h).snd)).prodMk
        (((continuous_star.measurable.comp (mV.comp h)).mul (ih.comp h).fst).add
          (measurable_const.mul (ih.comp h).snd))
    simp only [iter]
    exact moving_integral (Ω:=Ω × ℝ) (E:=Pair) (v:=Prod.snd) (u:=fun _=>0) (F:=fun z t=>
      drive m (V z.1 t) (iter m (V z.1) n t)) measurable_const measurable_snd b

theorem series_m (mV : Measurable (Function.uncurry V)) (c : ∀ q,Continuous (V q)) :
    Measurable (fun z : Ω × ℝ=>series m (V z.1) z.2) :=
  measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (fun s => Finset.measurable_sum s (fun n _ => iter_m m mV n))
    (tendsto_pi_nhds.mpr fun z => series_sum m (c z.1) z.2)

end Flow

end UV.OpticalMoment
