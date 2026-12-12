import UV.SwitchedFinishIncrement
/-! Integrating standardized increments over all endpoint times and all
potential intermediate observation times against the stationary law. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

variable {T : ℝ}
abbrev SwitchRadial (T : ℝ) := ReturnTimes × RadialHistory T
def switchLaw (hT : 0<T) := (returnTimeLaw T).prod (neutralContinuousRadialLaw hT)
instance switch_finite (hT : 0<T) : IsFiniteMeasure (switchLaw hT) := by
  letI := neutral_continuous_radial_probability hT
  unfold switchLaw; infer_instance

def excursion (n : ℕ) (s : ℝ) (p : RadialHistory T) :=
  ∫ v in Icc 0 T, radialRatio s v p ^ n

theorem excursion_nn (n : ℕ) (s : ℝ) (p : RadialHistory T) :
    0≤excursion n s p :=
  integral_nonneg fun _=>pow_nonneg (radial_ratio_nonneg ..) _

theorem switch_times {x : ReturnTimes} (h : x∈returnTimes T) :
    x.1∈Icc 0 T ∧ x.2∈Icc 0 T :=
  ⟨⟨h.1.le,(h.2.1.trans h.2.2).le⟩,⟨(h.1.trans h.2.1).le,h.2.2.le⟩⟩

theorem switch_increments (hT : 0<T) (n : ℕ) :
    Integrable (fun q: SwitchRadial T => radialRatio q.1.1 q.1.2 q.2 ^ n) (switchLaw hT) ∧
    ∀ f:ReturnTimes→ℝ, Measurable f → (∀ x∈returnTimes T,f x∈Icc 0 T) →
      Integrable (fun q: SwitchRadial T => excursion n (f q.1) q.2) (switchLaw hT) ∧
      (∀ᵐ q ∂switchLaw hT, IntegrableOn (fun v=>radialRatio (f q.1) v q.2 ^ n) (Icc 0 T)) := by
  let μ := neutralContinuousRadialLaw hT
  letI := neutral_continuous_radial_probability hT
  obtain ⟨C,hC,cap⟩ := neutral_increment_moments hT n
  have tr : ∀ᵐ x ∂returnTimeLaw T, x∈returnTimes T := ae_restrict_mem (return_times_meas T)
  have aux (f g:ReturnTimes→ℝ) (mf:Measurable f) (mg:Measurable g)
      (ft:∀ x∈returnTimes T,f x∈Icc 0 T) (gt:∀ x∈returnTimes T,g x∈Icc 0 T) :
      Integrable (fun q:SwitchRadial T=>radialRatio (f q.1) (g q.1) q.2 ^ n) (switchLaw hT) ∧
      (∫ q,‖radialRatio (f q.1) (g q.1) q.2 ^ n‖ ∂switchLaw hT)≤
         ∫ _x,C ∂returnTimeLaw T := by
    let F : SwitchRadial T → ℝ := fun q=>radialRatio (f q.1) (g q.1) q.2 ^ n
    have m : Measurable F := (radial_ratio_meas.comp (((mf.prodMk mg).comp
      measurable_fst).prodMk measurable_snd)).pow_const _
    have bound : ∀ᵐ x ∂returnTimeLaw T, (∫ p,‖F (x,p)‖ ∂μ)≤C := by
      filter_upwards [tr] with x hx
      unfold F
      simp only [Real.norm_of_nonneg (pow_nonneg (radial_ratio_nonneg ..) _)]
      exact (cap _ (ft x hx) _ (gt x hx)).2
    have i : Integrable (fun x=>∫ p,‖F (x,p)‖ ∂μ) (returnTimeLaw T) :=
      (integrable_const C).mono' (m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
        (bound.mono fun _ h=> (Real.norm_of_nonneg
          (integral_nonneg fun _=>norm_nonneg _)).le.trans h)
    have j : Integrable F (switchLaw hT) := (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨tr.mono fun x hx=>(cap _ (ft x hx) _ (gt x hx)).1,i⟩
    refine ⟨j,?_⟩
    exact (integral_prod _ j.norm).trans_le (integral_mono_ae i (integrable_const _) bound)
  refine ⟨(aux _ _ measurable_fst measurable_snd (fun _ h=>(switch_times h).1)
    (fun _ h=>(switch_times h).2)).1,?_⟩
  intro f mf ft
  let F : SwitchRadial T × ℝ → ℝ := fun q=>radialRatio (f q.1.1) q.2 q.1.2 ^ n
  have m : Measurable F := (radial_ratio_meas.comp (((mf.comp measurable_fst.fst).prodMk
    measurable_snd).prodMk measurable_fst.snd)).pow_const _
  have i : Integrable F ((switchLaw hT).prod (volume.restrict (Icc 0 T))) := by
    rw [integrable_prod_iff' m.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact (aux f (fun _=>v) mf measurable_const ft (fun _ _=>hv)).1
    · apply (integrable_const (∫ _x,C ∂returnTimeLaw T)).mono'
        (m.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
      exact (aux f (fun _=>v) mf measurable_const ft (fun _ _=>hv)).2
  exact ⟨i.integral_prod_left,i.prod_right_ae⟩

end UV.ClosedReturn
