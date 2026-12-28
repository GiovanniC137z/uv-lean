import UV.ExchangeDepthCrossTimes

/-! No independence is assumed between a depth band and subsequent radial motion. Their joint mass is uniform in the absolute start time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def originLaw (hT : 0<T) : Measure (Origin T) :=
  (volume : Measure ℝ).prod (neutralContinuousRadialLaw hT)

def originWindow (T ρ : ℝ) : Set (Origin T) :=
  {a | a.1∈Ioc (T/4) (T/2) ∧ a.2∈eventBand a.1 ρ ∧ edgeControl a.2}

theorem meas_control (T : ℝ) : MeasurableSet {r : RadialHistory T | edgeControl r} := by
  unfold edgeControl
  rw [Set.setOf_and]
  refine (measurableSet_le measurable_const meas_modulus).inter ?_
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (((meas_read _).sub (meas_read _)).abs) (meas_modulus.mul_const _)

theorem origin_meas (T ρ : ℝ) : MeasurableSet (originWindow T ρ) := by
  have ev : Continuous (fun a : Origin T => a.2.val a.1) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  exact (measurable_fst measurableSet_Ioc).inter
    (((ev.measurable measurableSet_Ioc).inter (measurableSet_le (osc_meas.comp measurable_snd)
      measurable_const)).inter (measurable_snd (meas_control T)))

theorem origin_bound (hT : 0<T) :
    ∃ R>0, ∃ A>0, ∀ ρ∈Ioc (0:ℝ) R,
      ENNReal.ofReal (A*ρ^5) ≤ originLaw hT (originWindow T ρ) := by
  haveI := neutral_continuous_radial_probability hT
  obtain ⟨R,hR,c,hc,h⟩ := band_probability hT
  refine ⟨R,hR,c*(T/4),by positivity,?_⟩
  intro ρ hρ
  have p := hρ.1
  rw [originLaw,Measure.prod_apply (origin_meas T ρ)]
  let μ := neutralContinuousRadialLaw hT
  calc
    _ = ∫⁻ _ in Ioc (T/4) (T/2),ENNReal.ofReal (c*ρ^5) := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      refine le_trans ?_ (setLIntegral_le_lintegral (Ioc (T/4) (T/2)) _)
      apply setLIntegral_mono' measurableSet_Ioc
      intro s hs
      have e : Prod.mk s ⁻¹' (originWindow T ρ) =ᵐ[μ] eventBand s ρ := by
        filter_upwards [modulus_edges hT] with r hr
        exact propext ⟨fun m => m.2.1,fun m => ⟨hs,m,hr⟩⟩
      have z := ENNReal.ofReal_le_ofReal (h ρ hρ s)
      rw [ofReal_measureReal] at z
      exact z.trans_eq (measure_congr e.symm)

end UV.BandExchange
