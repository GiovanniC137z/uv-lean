import UV.ExchangeDepthJacobian

/-! Reorder start time, path, three gaps and marks without treating any two depths as independent. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open UV.OpticalCurrentCone
variable {L : ℝ}

def chart (T s : ℝ) (g : Gaps) :=
  0<s ∧ (∀ i,0<g i) ∧ s+g 0+g 1+g 2<T

def packCross (s : ℝ) (g : Gaps) (p : RadialHistory T) (w : CrossMarks) : Cross T := ((s,p),g,w)

theorem regroup (hT : 0<T) (L : ℝ) {F : Cross T → ℝ≥0∞} (mf : Measurable F) :
    (∫⁻ q,F q ∂fullLaw hT L)=
      ∫⁻ s,∫⁻ g,∫⁻ p,∫⁻ w,F (packCross s g p w) ∂crossMarksLaw L ∂neutralContinuousRadialLaw hT := by
  haveI := neutral_continuous_radial_probability hT
  let μ := neutralContinuousRadialLaw hT
  let ν := crossMarksLaw L
  let K (q : Origin T) := ∫⁻ a,F (q,a) ∂(volume.prod ν)
  have mK : Measurable K := mf.lintegral_prod_right'
  rw [fullLaw,lintegral_prod _ mf.aemeasurable]
  change (∫⁻ q,K q ∂(volume.prod μ))=_
  rw [lintegral_prod _ mK.aemeasurable]
  apply lintegral_congr
  intro s
  let G (p : RadialHistory T) (g : Gaps) := ∫⁻ a,F (packCross s g p a) ∂ν
  have mG : Measurable (Function.uncurry G) := by
    have m : Measurable (fun q : (RadialHistory T×Gaps)×CrossMarks => F (packCross s q.1.2 q.1.1 q.2)) :=
      mf.comp (by unfold packCross; fun_prop)
    exact m.lintegral_prod_right'
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ:=μ) (ν:=volume) (f:=G) mG.aemeasurable)
  apply lintegral_congr
  intro p
  exact lintegral_prod _ (mf.comp (measurable_prodMk_left (x:=(s,p)))).aemeasurable

def gapCube (T : ℝ) : Set Gaps := Set.pi univ (fun _ => Ioc 0 T)

theorem chart_bounds {s : ℝ} {g : Gaps} (h : chart T s g) : s∈Ioc 0 T ∧ g∈gapCube T := by
  have a := h.1
  have b := h.2.1
  have c := h.2.2
  refine ⟨⟨a,by linarith [b 0,b 1,b 2]⟩,?_⟩
  intro i _
  refine ⟨b i,?_⟩
  fin_cases i
  · change g 0≤T
    linarith only [a,c,b 1,b 2]
  · change g 1≤T
    linarith only [a,c,b 0,b 2]
  · change g 2≤T
    linarith only [a,c,b 0,b 1]

theorem cross_finite (hT : 0<T) (L : ℝ) {F : Cross T → ℝ≥0∞} (mf : Measurable F)
    {M : ℝ≥0∞} (m : M≠⊤)
    (bd : ∀ s g,chart T s g →
      (∫⁻ p,∫⁻ w,F (packCross s g p w) ∂crossMarksLaw L ∂neutralContinuousRadialLaw hT)≤M) :
    (∫⁻ q,F q ∂crossLaw hT L) < ⊤ := by
  let A := Ioc (0:ℝ) T
  let D := gapCube T
  have ms : MeasurableSet A := measurableSet_Ioc
  have mg : MeasurableSet D := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioc
  have finite : volume D ≠ ⊤ := by
    unfold D gapCube
    rw [volume_pi_pi]
    simp [Real.volume_Ioc]
  rw [crossLaw,←lintegral_indicator (ordered_meas T),regroup hT L (mf.indicator (ordered_meas T))]
  have z : (∫⁻ s,A.indicator (fun _ => ∫⁻ g,D.indicator (fun _ => M) g) s)<⊤ := by
    rw [lintegral_indicator ms,lintegral_indicator mg,lintegral_const,Measure.restrict_apply_univ,
      lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top m.lt_top finite.lt_top)
      (by change volume (Ioc (0:ℝ) T)<⊤; simp)
  refine lt_of_le_of_lt ?_ z
  apply lintegral_mono
  intro s
  by_cases hs : s∈A
  · rw [indicator_of_mem hs]
    apply lintegral_mono
    intro g
    by_cases h : chart T s g
    · rw [indicator_of_mem (show g∈D from (chart_bounds h).2)]
      apply le_trans _ (bd s g h)
      exact lintegral_mono fun p => lintegral_mono fun w => le_of_eq (indicator_of_mem
        (show packCross s g p w∈ordered T from h) F)
    · have h' (p : RadialHistory T) (w : CrossMarks) : packCross s g p w∉ordered T := h
      simp only [indicator_of_notMem (h' _ _),lintegral_zero,zero_le]
  · have h' (g : Gaps) (p : RadialHistory T) (w : CrossMarks) : packCross s g p w∉ordered T :=
      fun h => hs (chart_bounds (s:=s) (g:=g) (T:=T) h).1
    simp only [indicator_of_notMem hs,indicator_of_notMem (h' _ _ _),lintegral_zero,le_refl]

end UV.BandExchange
