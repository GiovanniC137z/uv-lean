import UV.OpticalEndpointBundleTrace

/-! Full charged carrier cycles, with two cuts and any finite number of additional insertions. No mode is removed by a conservation assumption. -/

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

variable [CompleteSpace H]
variable {I:Type} [Countable I] {b:HilbertBasis I ℂ H}
variable {w:Waves Z H} {μ:Measure Z} [SFinite μ]
variable {Y:Type} [MeasurableSpace Y] {ρ:Measure Y} [SFinite ρ]
    {G:H→L[ℂ]H} {F:H→H→Y→ℂ} {C:ℝ≥0∞}
variable (t:w.tight μ)


def close (w:Waves Z H) (U V:H→L[ℂ]H) (F:H→H→Y→ℂ) (p:Z × Y) :=
  F (U.adjoint (w.ψ p.1)) (V (w.ψ p.1)) p.2

variable {U V:H→L[ℂ]H} {D E:ℝ≥0∞} (h:HS b U D) (k:HS b V E) (d:D≠⊤) (e:E≠⊤)
include t h k
theorem Chain.close_bound (q:Chain w μ b ρ G F C) :
    (∫⁻ p,‖close w U V F p‖ₑ ∂μ.prod ρ)≤ C*(D*E) := by
  have a:=two_squares (f:=fun z=>‖U.adjoint (w.ψ z)‖ₑ) (g:=fun z=>‖V (w.ψ z)‖ₑ)
    (U.adjoint.continuous.comp_stronglyMeasurable w.m).enorm
    (V.continuous.comp_stronglyMeasurable w.m).enorm
    (w.operator_square b μ t (h.flip b)) (w.operator_square b μ t k)
  unfold close
  refine (lintegral_prod_le _).trans (le_trans ?_ (mul_le_mul' (le_refl C) a))
  rw [←lintegral_const_mul' _ _ q.finite]
  refine lintegral_mono fun z=>?_
  exact (q.absolute t (U.adjoint (w.ψ z)) (V (w.ψ z))).trans_eq (mul_assoc C _ _)

include d e
theorem Chain.close_value (q:Chain w μ b ρ G F C) :
    Integrable (close w U V F) (μ.prod ρ) ∧
      (∫ p,close w U V F p ∂μ.prod ρ)=∑' i,⟪(G*V).adjoint (b i),U (b i)⟫ := by
  have l:Integrable (close w U V F) (μ.prod ρ):=by
    refine ⟨(q.meas (U.adjoint.continuous.comp_stronglyMeasurable (w.m.comp_measurable measurable_fst))
      (V.continuous.comp_stronglyMeasurable (w.m.comp_measurable measurable_fst)) measurable_snd
      ).aestronglyMeasurable,?_⟩
    exact (q.close_bound t h k).trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top q.finite (ENNReal.mul_ne_top d e)))
  refine ⟨l,?_⟩
  rw [integral_prod _ l]
  refine Eq.trans ?_ (Waves.diagonal t h (k.left b G) d (ENNReal.mul_ne_top enorm_ne_top e))
  refine integral_congr_ae (ae_of_all _ fun z=>?_)
  simp only [close,q.sewn t,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.mul_apply]


end Magnetic

end UV.OpticalMoment
