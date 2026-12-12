import UV.ContinueOSMassiveWick
import UV.WilsonPhotonProcess

/-! Joint realizations of continuous families of massive Gaussian
coordinates on the original cylinder law. The fourth moment on a
compact spatial window follows from the same Hilbert covariance. -/

noncomputable section
namespace UV.CarrierTilt

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

private theorem coordinate_fourth {μ : Measure OSMassiveSamples}
    (hμ : IsProjectiveLimit (α := fun _ => ℝ) μ osMassiveHilbertCovariance.family)
    (v : OSMassiveFormSpace) :
    Integrable (fun z => z v ^ 4) μ ∧ (∫ z, z v ^ 4 ∂μ) = 3 * ‖v‖ ^ 4 := by
  have W := osPositiveProcess_wick osMassiveHilbertCovariance μ hμ
  have eq : (fun z : OSMassiveSamples => z v ^ 4) =
      osMonomial (fun (h : OSMassiveFormSpace) (z : OSMassiveSamples) => z h) [v,v,v,v] := by
    funext z
    simp [osMonomial]
    ring
  rw [eq]
  refine ⟨W.integrable _, ?_⟩
  rw [W.moment 2 _ (by simp)]
  simp [osWickMoment,List.zipIdx,List.eraseIdx,osMassiveHilbertCovariance,real_inner_self_eq_norm_sq]
  ring

/-- Pointwise almost-sure agreement is obtained on the given law by
uniqueness of its finite-dimensional projections. Fubini then gives a
single full-measure set of samples with a finite spatial fourth moment. -/
theorem gaussian_field {μ : Measure OSMassiveSamples} [IsProbabilityMeasure μ]
    (hμ : IsProjectiveLimit (α := fun _ => ℝ) μ osMassiveHilbertCovariance.family)
    (H : OSFourSpace → OSMassiveFormSpace) (hH : Continuous H)
    (ρ : Measure OSFourSpace) [IsFiniteMeasure ρ] (D : Set OSFourSpace) (hD : IsCompact D)
    (hs : ∀ᵐ x ∂ρ, x ∈ D) :
    ∃ Y : OSMassiveSamples → OSFourSpace → ℝ, Measurable (Function.uncurry Y) ∧
      (∀ x, ∀ᵐ z ∂μ, Y z x = z (H x)) ∧ (∀ᵐ z ∂μ, Integrable (fun x => Y z x ^ 4) ρ) := by
  classical
  obtain ⟨ν,Z,_,hν,mZ,eq⟩ := WilsonCharge.joint_gaussian_readout H hH.stronglyMeasurable
  haveI (I : Finset OSMassiveFormSpace) : IsProbabilityMeasure (osMassiveHilbertCovariance.family I) :=
    @OSPositiveCovariance.law_probability _ _ I _ (Classical.decEq _) Subtype.val
  have hm : μ = ν := hμ.unique hν
  rw [← hm] at eq
  refine ⟨fun z x => Z x z, mZ.comp measurable_swap, eq, ?_⟩
  let F (p : OSFourSpace × OSMassiveSamples) := Z p.1 p.2 ^ 4
  have hi : Integrable F (ρ.prod μ) := by
    apply (integrable_prod_iff (mZ.pow_const 4).aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro x
      apply (coordinate_fourth hμ (H x)).1.congr
      filter_upwards [eq x] with z hz
      exact congrArg (fun y : ℝ => y ^ 4) hz.symm
    · have hc : Continuous (fun x => 3 * ‖H x‖ ^ 4) := continuous_const.mul (hH.norm.pow 4)
      obtain ⟨C,hC⟩ := hD.exists_bound_of_continuousOn hc.continuousOn
      have hb : Integrable (fun x => 3 * ‖H x‖ ^ 4) ρ :=
        Integrable.of_bound hc.aestronglyMeasurable C (hs.mono fun x hx => hC x hx)
      apply hb.congr
      apply ae_of_all
      intro x
      refine (coordinate_fourth hμ (H x)).2.symm.trans (integral_congr_ae ?_)
      filter_upwards [eq x] with z hz
      change z (H x) ^ 4 = ‖Z x z ^ 4‖
      rw [hz, Real.norm_of_nonneg (by positivity)]
  exact hi.prod_left_ae

end UV.CarrierTilt
