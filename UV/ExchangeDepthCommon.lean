import UV.ExchangeDepthFeature

/-! One Maxwell law for all simultaneous chords and both orientations. The Gaussian characteristic depends on the square of the sum, including all cross terms. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open ProbabilityTheory UV.WilsonCharge
variable {V : ℝ} {u : Fin 4→ℝ}
def rays (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial) (hu : ∀ i,0<u i) (t : Fin 4→ℝ) :=
  fun i => ray hd hv (x i) (z i) (hu i) (t i)

theorem rays_sum (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial) (hu : ∀ i,0<u i) (t : Fin 4→ℝ)
    (S : Finset (Fin 4)) :
    ∀ᵐ a ∂spectralMeasure,(∑ i∈S,rays hd hv x z hu t i) a =
      ∑ i∈S,feature d V (x i) (z i) (u i) (t i) a := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (rays hd hv x z hu t i) (∑ j∈s,rays hd hv x z hu t j),
      ray_value hd hv (x i) (z i) (hu i) (t i),ih] with a p q e
    rw [p,Pi.add_apply,e,rays,q]

theorem photon_norm (v : Photon) :
    ‖v‖^2 = ∫ a,‖v a‖^2 ∂spectralMeasure := by
  have hi := L2.integrable_inner (𝕜:=ℂ) v v
  have e := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) v v)
  rw [←integral_re hi] at e
  simpa only [←norm_sq_eq_re_inner] using e

theorem norm_rays (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial) (hu : ∀ i,0<u i) (t : Fin 4→ℝ) :
    ‖∑ i,rays hd hv x z hu t i‖^2/2=exchangeHalfVariance d V x z u t := by
  have eq : (fun a=>‖(∑ i,rays hd hv x z hu t i) a‖^2) =ᵐ[spectralMeasure]
      fun a => transverse d x z u t a/V := by
    filter_upwards [rays_sum hd hv x z hu t Finset.univ] with a h
    rw [h,feature_four d hv]
  have mass : (∫ a,transverse d x z u t a ∂spectralMeasure)=
      ∑' k,∫ ν,exchangeFrequency d x z u t k ν :=
    (exchange_frequency_mass hd
      (show 0<Finset.univ.inf' Finset.univ_nonempty u from (Finset.lt_inf'_iff ..).mpr fun i _ => hu i)
      x z u t (fun i => Finset.inf'_le _ (Finset.mem_univ i))).2.2
  rw [photon_norm,integral_congr_ae eq,integral_div,mass,exchangeHalfVariance]
  ring

def common (μ : Measure (Photon→ℝ)) :=
  IsProjectiveLimit (α:=fun _=>ℝ) μ (formCovariance Photon).family
theorem field_exists : ∃ μ,common μ := by
  obtain ⟨μ,h,_⟩ := selection_joint_realization Photon
  exact ⟨μ,h⟩

def amplitude (μ : Measure (Photon→ℝ)) (J : Fin 4→Photon) (G e : ℝ) :=
  (exp (-(e^2*G)):ℂ) * (∫ X,∏ i,Complex.exp (((e*X (J i):ℝ):ℂ)*Complex.I) ∂μ)

theorem shared_field {μ : Measure (Photon→ℝ)} (hμ : common μ)
    (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial) (hu : ∀ i,0<u i) (t : Fin 4→ℝ)
    (G e : ℝ) :
    amplitude μ (rays hd hv x z hu t) G e =
      (exp (-(e^2*(exchangeHalfVariance d V x z u t + G))):ℂ) := by
  rw [amplitude,selection_joint_current μ hμ,←Complex.ofReal_mul,←exp_add,←norm_rays hd hv x z hu t]
  congr 2
  ring

end UV.BandExchange
