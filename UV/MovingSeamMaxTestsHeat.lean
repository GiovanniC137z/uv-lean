import UV.MovingSeamMaxDyadic
import UV.OpticalEndpointConjugation
import UV.SelectionFinishGenerator
import UV.OpticalEndpointGapDensity

/-! Nonnegative bounded endpoint tests and their half-densities on the prepared ground state. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

theorem test_small (H : Test) : Small H.f := by
  obtain ⟨C,hC⟩ := H.bound
  exact ⟨H.m,C,fun x => (abs_of_nonneg (H.nn x)).trans_le (hC _)⟩

def one : Test := ⟨fun _ => 1,measurable_const,fun _ => zero_le_one,1,fun _ => le_rfl⟩

def times (H J : Test) : Test where
  f r := H.f r * J.f r
  m := H.m.mul J.m
  nn x := mul_nonneg (H.nn x) (J.nn x)
  bound := by
    obtain ⟨C,h⟩ := ((test_small H).mul (test_small J)).cap
    exact ⟨C,fun x => (le_abs_self _).trans (h x)⟩

theorem vec_bound (H : Test) (C : ℝ) (h : ∀ x, H.f x ≤ C) : ‖vec H‖ ≤ C := by
  have hc := (H.nn 0).trans (h 0)
  apply le_of_sq_le_sq _ hc
  rw [vec_sq]
  refine (integral_mono (((test_small H).pow 2).integrable _) (integrable_const (C^2))
    (fun x => pow_le_pow_left₀ (H.nn x) (h x) 2)).trans_eq ?_
  exact avg_const _ _

theorem vec_read (H : Test) : (vec H : ℝ → ℂ) =ᵐ[radialMeasure]
    fun r => ((unitWave r * H.f r : ℝ) : ℂ) := vec_coe H

theorem prepared_product (H F : Test) :
    (⟪vec H,vec F⟫).re = ∫ r, H.f r * F.f r ∂law := by
  rw [wave_integral, L2.inner_def,←RCLike.re_eq_complex_re,
    ←integral_re (L2.integrable_inner (𝕜:=ℂ) _ _)]
  apply integral_congr_ae
  filter_upwards [vec_read H,vec_read F] with r h k
  simp only [RCLike.inner_apply,h,k,Complex.conj_ofReal,←Complex.ofReal_mul,
    RCLike.re_eq_complex_re,Complex.ofReal_re]
  ring

theorem prepared_heat (ht : 0 < t) (H F : Test) :
    (∫ q, H.f q.1 * F.f q.2 ∂neutralGroundPairLaw t) =
      exp (t*energy) * (⟪vec H,neutralFriedrichsHeat t (vec F)⟫).re := by
  letI := neutral_ground_kernel_markov ht
  have hi : Small (fun q : ℝ × ℝ => H.f q.1 * F.f q.2) :=
    ((test_small H).comp measurable_fst).mul ((test_small F).comp measurable_snd)
  rw [neutralGroundPairLaw,Measure.integral_compProd (hi.integrable _)]
  simp_rw [integral_const_mul]
  rw [wave_integral,L2.inner_def,←RCLike.re_eq_complex_re,
    ←integral_re (L2.integrable_inner (𝕜:=ℂ) _ _),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [vec_read H,heat_conjugate ht F] with r h k
  simp only [RCLike.inner_apply,h,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,RCLike.re_eq_complex_re]
  unfold evolve at k
  linear_combination unitWave r * H.f r * k

end UV.MovingChargedDepth.Maximal
