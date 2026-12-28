import UV.OpticalEndpointChannels

/-! Mixed orientations on either end of a charged carrier. The static pair of products is the frequency majorant for the additional legs and carries no integration in time. -/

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

theorem Mix.certified.relax {A:Mix X n} (a:A.certified μ R l K) (h:R≤H) :
    A.certified μ H l K := by
  refine ⟨a.1,?_⟩
  filter_upwards [a.2] with x e
  obtain ⟨d,b,c⟩:=e
  exact ⟨d,fun i hi=>⟨(b i hi).1,(b i hi).2.trans h⟩,c⟩

theorem Bound.relax {F:Modes X n→ℝ≥0∞} (a:Bound μ R l r K F) (h:R≤H) :
    Bound μ H l r K F := by
  refine ⟨a.1,fun u v=>?_⟩
  obtain ⟨A,B,c,d,e⟩:=a.2 u v
  exact ⟨A,B,c.relax h,d.relax h,e⟩

omit [SFinite ν] in
theorem Side.small.relax {A:Side X Y n} (a:A.small μ ν R) (h:R≤H) :
    A.small μ ν H := a.mono fun _ u i v=>(u i v).trans h

variable (C D:Side X Unit n)

def supplement (z:Modes X n) := root (C.pay () z*D.pay () z)

theorem supplement_bound (c:C.small μ (Measure.dirac ()) R)
    (d:D.small μ (Measure.dirac ()) R) :
    Bound μ R C.labels D.labels 1 (supplement C D) := by
  have a:=separated_bound C D (w:=fun _=>1) measurable_const
    (K:=1) (by simp) c d
  convert a using 1
  funext z
  simp [supplement,separated,Side.total]

variable {A B:Side X ℝ n} {T:ℝ} {w:ℝ→ℝ≥0∞}

theorem mixed_port {f g:ℝ→ℂ} (ht:0<T) (a:proper f) (b:proper g)
    (mw:Measurable w) (z:Modes X n)
    (e:∀ᵐ t ∂times T,‖f t‖ₑ^2≤w t*A.pay t z*D.pay () z)
    (h:∀ᵐ t ∂times T,‖g t‖ₑ^2≤w t*B.pay t z*C.pay () z) :
    (∫⁻ ξ,‖port T f g ξ‖ₑ)≤separated A B (times T) w z*supplement C D z := by
  refine (port_pay ht a b e h).trans ?_
  have m (U:Side X ℝ n) : Measurable (fun t=>w t*U.pay t z) :=
    mw.mul (U.joint.comp (measurable_prodMk_right (y:=z)))
  rw [lintegral_mul_const _ (m A),lintegral_mul_const _ (m B)]
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
  rw [mul_pow,separated,supplement,root_sq,root_sq,root_sq,Side.total,Side.total]
  exact le_of_eq (by ac_rfl)

end Product

end UV.OpticalMoment
