import UV.OpticalEndpointShiftNorm

/-! Two-sided photon accounting for the time norms, including both signs of a photon at a single cut vertex. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product
open UV.MovingChargedDepth
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ] {n : ℕ}
  {R K H : ℝ≥0∞} {l r j k : List (Fin n)}

variable (C D:Side X Unit n)

variable {A B:Side X ℝ n} {T:ℝ} {w:ℝ→ℝ≥0∞}

theorem mixed_edge {f g:ℝ→ℂ} (a:proper f) (b:proper g)
    (mw:Measurable w) (z:Modes X n)
    (e:∀ᵐ t ∂times T,‖f t‖ₑ^2≤w t*A.pay t z*D.pay () z)
    (h:∀ᵐ t ∂times T,‖g t‖ₑ^2≤w t*B.pay t z*C.pay () z) :
    ‖(edgePrice T f g:ℂ)‖ₑ≤separated A B (times T) w z*supplement C D z := by
  refine (edge_pay a b e h).trans ?_
  have m (U:Side X ℝ n) : Measurable (fun t=>w t*U.pay t z) :=
    mw.mul (U.joint.comp (measurable_prodMk_right (y:=z)))
  rw [lintegral_mul_const _ (m A),lintegral_mul_const _ (m B)]
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
  rw [mul_pow,separated,supplement,root_sq,root_sq,root_sq,Side.total,Side.total]
  exact le_of_eq (by ac_rfl)


variable {T : ℝ} (D : Modes X n → Y → Z → ℂ)
  (f g : Modes X n → Y → Z → ℝ → ℂ)

def edgeKernel (T:ℝ) (z:Modes X n) (q:Y × Z) :=
  D z q.1 q.2*(edgePrice T (f z q.1 q.2) (g z q.1 q.2):ℂ)

theorem trace_edge {W : Y→Modes X n→ℝ≥0∞} (u : Word μ R l r K ν W)
    {A B : Side X ℝ n} {w : ℝ→ℝ≥0∞} (mw : Measurable w) (cap : (∫⁻ t,w t ∂times T)≤H)
    (a : A.small μ (times T) R) (b : B.small μ (times T) R)
    {U V : Side X Unit n} (c : U.small μ (Measure.dirac ()) R)
    (d : V.small μ (Measure.dirac ()) R)
    (m : Measurable (Function.uncurry (edgeKernel D f g T)))
    (price : ∀ z, ∀ᵐ y ∂ν,Measurable (D z y) ∧ (∫⁻ k,‖D z y k‖ₑ ∂ρ)≤W y z ∧
      ∀ᵐ k ∂ρ, proper (f z y k) ∧ proper (g z y k) ∧
        (∀ᵐ t ∂times T,‖f z y k t‖ₑ^2≤w t*A.pay t z*V.pay () z) ∧
        (∀ᵐ t ∂times T,‖g z y k t‖ₑ^2≤w t*B.pay t z*U.pay () z)) :
    Chart μ R (l++(A.labels++U.labels)) (r++(B.labels++V.labels)) (K*H) (ν.prod ρ) (edgeKernel D f g T) := by
  refine ⟨m,(u.2.mul ((separated_bound A B mw cap a b).mul (supplement_bound U V c d))).mono m.enorm.lintegral_prod_right'
    (fun z=>?_) (by rw [mul_one])⟩
  let Q := separated A B (times T) w z*supplement U V z
  refine (lintegral_prod_le _).trans ?_
  change _ ≤ (∫⁻ y,W y z ∂ν)*Q
  have my : Measurable (fun y=>W y z) := u.1.comp (measurable_prodMk_right (y:=z))
  rw [←lintegral_mul_const _ my]
  apply lintegral_mono_ae
  filter_upwards [price z] with y c
  refine le_trans ?_ (mul_le_mul' c.2.1 (le_refl Q))
  rw [←lintegral_mul_const _ c.1.enorm]
  apply lintegral_mono_ae
  filter_upwards [c.2.2] with j d
  simp only [edgeKernel,enorm_mul]
  exact mul_le_mul' le_rfl (mixed_edge U V d.1 d.2.1 mw z d.2.2.1 d.2.2.2)

end Product

end UV.OpticalMoment
