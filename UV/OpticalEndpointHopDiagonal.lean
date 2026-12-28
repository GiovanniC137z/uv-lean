import UV.OpticalEndpointHopExtra

/-! A diagonal trace with both orientations of photon ends assigned independently to the two distinct times of the cut. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ] {n : ℕ}
  {R K H : ℝ≥0∞} {l r j k : List (Fin n)}

variable {T : ℝ} (D : Modes X n → Y → Z → ℂ)
  (f g : Modes X n → Y → Z → ℝ → ℂ)

theorem trace_mixed (ht : 0<T) {W : Y→Modes X n→ℝ≥0∞} (u : Word μ R l r K ν W)
    {A B : Side X ℝ n} {w : ℝ→ℝ≥0∞} (mw : Measurable w) (cap : (∫⁻ t,w t ∂times T)≤H)
    (a : A.small μ (times T) R) (b : B.small μ (times T) R)
    {U V : Side X Unit n} (c : U.small μ (Measure.dirac ()) R)
    (d : V.small μ (Measure.dirac ()) R)
    (m : Measurable (Function.uncurry (diagonal D f g T)))
    (price : ∀ z, ∀ᵐ y ∂ν,Measurable (D z y) ∧ (∫⁻ k,‖D z y k‖ₑ ∂ρ)≤W y z ∧
      ∀ᵐ k ∂ρ, proper (f z y k) ∧ proper (g z y k) ∧
        (∀ᵐ t ∂times T,‖f z y k t‖ₑ^2≤w t*A.pay t z*V.pay () z) ∧
        (∀ᵐ t ∂times T,‖g z y k t‖ₑ^2≤w t*B.pay t z*U.pay () z)) :
    Chart μ R (l++(A.labels++U.labels)) (r++(B.labels++V.labels)) (K*H) (ν.prod (ρ.prod volume)) (diagonal D f g T) := by
  refine ⟨m,(u.2.mul ((separated_bound A B mw cap a b).mul (supplement_bound U V c d))).mono m.enorm.lintegral_prod_right'
    (fun z=>?_) (by rw [mul_one])⟩
  let Q := separated A B (times T) w z*supplement U V z
  refine (lintegral_prod_le _).trans ?_
  change _ ≤ (∫⁻ y,W y z ∂ν)*Q
  have my : Measurable (fun y=>W y z) := u.1.comp (measurable_prodMk_right (y:=z))
  rw [←lintegral_mul_const _ my]
  apply lintegral_mono_ae
  filter_upwards [price z] with y c
  refine (lintegral_prod_le _).trans ?_
  refine le_trans ?_ (mul_le_mul' c.2.1 (le_refl Q))
  rw [←lintegral_mul_const _ c.1.enorm]
  apply lintegral_mono_ae
  filter_upwards [c.2.2] with j d
  simp only [diagonal,enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  exact mul_le_mul' le_rfl (mixed_port U V ht d.1 d.2.1 mw z d.2.2.1 d.2.2.2)

end Product

end UV.OpticalMoment
