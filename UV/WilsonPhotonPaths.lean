import UV.WilsonPhotonMoments

/-! Exact Gaussian averaging and all strong real charge derivatives of a
finite signed Wilson path on one shared marked return. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory ProbabilityTheory Matrix Filter Real
open scoped ENNReal NNReal Topology
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]

omit [DecidableEq ι] in
theorem product_path_phase (e : ℝ) (c X : ι→ℝ) :
    ∏ i, phaseMark 0 e (c i*X i)=phaseMark 0 e (c ⬝ᵥ X) := by
  change (∏ i, (-Complex.I*((c i*X i:ℝ):ℂ))^0*Complex.exp ((e:ℂ)*(-Complex.I*((c i*X i:ℝ):ℂ))))=
    (-Complex.I*((c ⬝ᵥ X:ℝ):ℂ))^0*Complex.exp ((e:ℂ)*(-Complex.I*((c ⬝ᵥ X:ℝ):ℂ)))
  simp only [pow_zero,one_mul,dotProduct,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]

theorem gaussian_path_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω→ℝ}
    {v : ℝ≥0} (h : MeasurePreserving X μ (gaussianReal 0 v)) (e : ℝ) :
    (∫ y, phaseMark 0 e (X y) ∂μ)=Complex.exp (-((e:ℂ)^2)*(v:ℝ)/2) := by
  have meas : Measurable (phaseMark 0 e) := by
    change Measurable (fun x : ℝ => (-Complex.I*(x:ℂ))^0*Complex.exp ((e:ℂ)*(-Complex.I*(x:ℂ))))
    fun_prop
  rw [←integral_map h.measurable.aemeasurable meas.aestronglyMeasurable,h.map_eq]
  have eq : (∫ x : ℝ, phaseMark 0 e x ∂gaussianReal 0 v) = charFun (gaussianReal 0 v) (-e) := by
    rw [charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with x
    change (-Complex.I*(x:ℂ))^0*Complex.exp ((e:ℂ)*(-Complex.I*(x:ℂ)))=_
    simp only [pow_zero,one_mul,Complex.ofReal_neg]
    congr 1
    ring
  rw [eq,charFun_gaussianReal]
  congr 1
  push_cast
  ring

def pathReadout (Z : IntervalSlot→PhotonSample→ℝ) (c : ι→ℝ) (t : ι→S→IntervalSlot)
    (z : S×PhotonSample) := c ⬝ᵥ (fun i => Z (t i z.1) z.2)

omit [DecidableEq ι] in
theorem path_readout_measurable {Z : IntervalSlot→PhotonSample→ℝ}
    (hm : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2)) (c : ι→ℝ)
    (t : ι→S→IntervalSlot) (mt : ∀ i,Measurable (t i)) : Measurable (pathReadout Z c t) :=
  (show Measurable (fun x : ι→ℝ => c ⬝ᵥ x) by fun_prop).comp
    (measurable_pi_lambda _ fun i => hm.comp (((mt i).comp measurable_fst).prodMk measurable_snd))

/-- The same jointly measurable field realizes the exact finite path
average and its derivatives of every order in every finite strong Lᵖ.
The source is averaged over geometry only after forming the full line.
-/
theorem prepared_path_charge {d : ℝ} (hd : 0<d) {μ : Measure S} [IsProbabilityMeasure μ]
    (L : S→VisitDepth) (depth : MeasurePreserving L μ (normalizedReturn d))
    (t : ι→S→IntervalSlot) (mt : ∀ i,Measurable (t i)) (same : ∀ i y,(t i y).2.1=L y)
    (c : ι→ℝ) {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠∞) :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ),
      IsProbabilityMeasure ν ∧
      ∃ (meas : Measurable (pathReadout Z c t))
        (mom : ∀ n : ℕ,MemLp (fun z => |pathReadout Z c t z|^n) p (μ.prod ν)),
        (∀ e : ℝ, (∫ z : S×PhotonSample, ∏ i, phaseMark 0 e (c i*Z (t i z.1) z.2) ∂μ.prod ν)=
          ∫ y, Complex.exp (-((e:ℂ)^2)*(lineVariance c (fun i => t i y):ℝ)/2) ∂μ) ∧
        ContDiff ℝ (⊤:ℕ∞) (phaseLp meas mom 0) ∧
          ∀ n : ℕ, iteratedDeriv n (phaseLp meas mom 0)=phaseLp meas mom n := by
  obtain ⟨ν,Z,pr,hm,projections⟩ := physical_interval_process
  letI : IsProbabilityMeasure ν := pr
  have meas := path_readout_measurable hm c t mt
  have mom : ∀ n : ℕ,MemLp (fun z => |pathReadout Z c t z|^n) p (μ.prod ν) :=
    shared_line_moments hd hm projections L depth t mt same c hp
  refine ⟨ν,Z,pr,meas,mom,?_,smooth_wilson_phase meas mom⟩
  intro e
  simp only [product_path_phase]
  change (∫ z, phaseMark 0 e (pathReadout Z c t z) ∂μ.prod ν)=_
  have phaseMeas : Measurable (phaseMark 0 e) := by
    change Measurable (fun x : ℝ => (-Complex.I*(x:ℂ))^0*Complex.exp ((e:ℂ)*(-Complex.I*(x:ℂ))))
    fun_prop
  have hi : Integrable (fun z => phaseMark 0 e (pathReadout Z c t z)) (μ.prod ν) :=
    (integrable_const (μ:=μ.prod ν) (1:ℝ)).mono' (phaseMeas.comp meas).aestronglyMeasurable
      (.of_forall fun _ => by simp [phase_mark_norm])
  rw [integral_prod _ hi]
  apply integral_congr_ae
  exact .of_forall fun y => gaussian_path_average (physical_line_law hm projections c (fun i => t i y)) e

end UV.WilsonCharge
