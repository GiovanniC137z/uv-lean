import UV.OpticalEndpointBundleColumns

/-! An open chain retains a separate spatial mode and real carrier frequency in every gap. The final two vector arguments can be independent boundary readouts. -/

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
variable {I:Type} {b:HilbertBasis I ℂ H}
variable {w:Waves Z H} {μ:Measure Z} [SFinite μ]

inductive Chain (w:Waves Z H) (μ:Measure Z) [SFinite μ] (b:HilbertBasis I ℂ H) :
    {Y:Type}→ [MeasurableSpace Y]→(ρ:Measure Y)→ [SFinite ρ]→
    (H→L[ℂ]H)→(H→H→Y→ℂ)→ℝ≥0∞→Prop
| gap : Chain w μ b μ 1 (fun x y z=>⟪x,w.ψ z⟫*⟪w.ψ z,y⟫) 1
| next {Y:Type} [MeasurableSpace Y] {ρ:Measure Y} [SFinite ρ] {G F C D}
    (T:H→L[ℂ]H) (h:HS b T D) (d:D≠⊤) (q:Chain w μ b ρ G F C) :
    Chain w μ b (μ.prod ρ) (T*G) (fun x y z=>⟪x,w.ψ z.1⟫*F (T.adjoint (w.ψ z.1)) y z.2) (D*C)

variable {Y:Type} [MeasurableSpace Y] {ρ:Measure Y} [SFinite ρ]
    {G:H→L[ℂ]H} {F:H→H→Y→ℂ} {C:ℝ≥0∞}
theorem Chain.finite (q:Chain w μ b ρ G F C) : C≠⊤:=by
  induction q with
  | gap=>exact ENNReal.one_ne_top
  | next _ _ d _ ih=>exact ENNReal.mul_ne_top d ih

theorem Chain.meas {Ω:Type} [MeasurableSpace Ω] (q:Chain w μ b ρ G F C)
    {x y:Ω→H} {r:Ω→Y} (a:StronglyMeasurable x) (c:StronglyMeasurable y) (u:Measurable r) :
    Measurable (fun z=>F (x z) (y z) (r z)) := by
  induction q generalizing x with
  | gap =>
    exact ((a.inner (w.m.comp_measurable u)).mul ((w.m.comp_measurable u).inner c)).measurable
  | next T _ _ _ ih =>
    exact ((a.inner (w.m.comp_measurable u.fst)).measurable.mul
      (ih (T.adjoint.continuous.comp_stronglyMeasurable (w.m.comp_measurable u.fst)) u.snd))

omit [CompleteSpace H] [SFinite μ] in
theorem Waves.right_square (h:w.tight μ) (x:H) : (∫⁻ z,‖⟪w.ψ z,x⟫‖ₑ^2 ∂μ)=‖x‖ₑ^2 :=by
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),←h,←Waves.power_sq]
  rfl

omit [CompleteSpace H] [SFinite μ] in
theorem Waves.left_square (h:w.tight μ) (x:H) : (∫⁻ z,‖⟪x,w.ψ z⟫‖ₑ^2 ∂μ)=‖x‖ₑ^2 :=by
  refine (lintegral_congr (fun z=>congrArg (·^2) (swap_enorm x (w.ψ z)))).trans ?_
  exact Waves.right_square h x


end Magnetic

end UV.OpticalMoment
