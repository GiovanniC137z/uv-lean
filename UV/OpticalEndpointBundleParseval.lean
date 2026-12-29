import UV.OpticalEndpointBundleBessel

/-! The analysis operator is isometric. Its polarized identity sews adjacent factors with the original charged Hilbert inner product. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Z:Type} [MeasurableSpace Z] {ν:Measure Z}

namespace Waves
variable (w:Waves Z H) (μ:Measure Z)

def analysis (h:w.bessel μ):H→L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := w.image μ h
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [w.image_rep μ h (x+y),w.image_rep μ h x,w.image_rep μ h y,
          Lp.coeFn_add (w.image μ h x) (w.image μ h y)] with t e f g p
        rw [e,p,Pi.add_apply,f,g,coeff,coeff,coeff,inner_add_right]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [w.image_rep μ h (c • x),w.image_rep μ h x,
          Lp.coeFn_smul c (w.image μ h x)] with t e f g
        rw [RingHom.id_apply,e,g,Pi.smul_apply,f,coeff,coeff,inner_smul_right,smul_eq_mul] }
    1 (by
      intro x
      rw [one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
      exact (w.image_mass μ h x).le.trans (h x))

theorem complete {D:Type} {e:D→H} (de:DenseRange e)
    (p:∀ d,w.power μ (e d)=ENNReal.ofReal (‖e d‖^2)) : w.tight μ := by
  have h:=w.contract μ de p
  have u (x:H):ENNReal.ofReal (‖w.analysis μ h x‖^2)=w.power μ x:=w.image_mass μ h x
  intro x
  rw [←u]
  refine de.induction_on (p:=fun x=>ENNReal.ofReal (‖w.analysis μ h x‖^2)=
    ENNReal.ofReal (‖x‖^2)) x ?_ (fun d=>(u _).trans (p d))
  exact isClosed_eq (ENNReal.continuous_ofReal.comp ((w.analysis μ h).continuous.norm.pow 2))
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2))

theorem tight.bounded {w:Waves Z H} {μ:Measure Z} (h:w.tight μ) : w.bessel μ:=fun x=>(h x).le

def unitaryPart (h:w.tight μ) : H→ₗᵢ[ℂ]Lp ℂ 2 μ where
  toLinearMap := (w.analysis μ h.bounded).toLinearMap
  norm_map' x := by
    have e:‖w.image μ h.bounded x‖^2=‖x‖^2:= (ENNReal.ofReal_eq_ofReal_iff
      (sq_nonneg _) (sq_nonneg _)).mp ((w.image_mass _ _ x).trans (h x))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

theorem sew (h:w.tight μ) (x y:H) :
    Integrable (fun z=>⟪x,w.ψ z⟫*⟪w.ψ z,y⟫) μ ∧
    (∫ z,⟪x,w.ψ z⟫*⟪w.ψ z,y⟫ ∂μ)=⟪x,y⟫ := by
  let L:=w.unitaryPart μ h
  have a:(fun z=>⟪L x z,L y z⟫)=ᵐ[μ] fun z=>⟪x,w.ψ z⟫*⟪w.ψ z,y⟫ := by
    filter_upwards [w.image_rep μ h.bounded x,w.image_rep μ h.bounded y] with z u v
    change L x z=w.coeff x z at u
    change L y z=w.coeff y z at v
    rw [u,v,coeff,coeff,RCLike.inner_apply,inner_conj_symm,mul_comm]
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (L x) (L y)).congr a,?_⟩
  rw [←integral_congr_ae a,←L2.inner_def,L.inner_map_map]

end Waves

end Magnetic

end UV.OpticalMoment
