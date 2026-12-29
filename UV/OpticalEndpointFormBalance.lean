import UV.OpticalEndpointFormCommutator

/-! The localized equation combines the kinetic commutator with all measured Maxwell, matter and Coulomb matrix elements. The norm here is the physical weighted chart. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}

namespace Weight
variable (W:Weight) (π₀ d)
theorem cross (x:C V):
    ⟪d.lift π₀ x,d.lift π₀ (W.applyTo (W.applyTo x))⟫.re=‖d.lift π₀ (W.applyTo x)‖^2:=by
  have e (t:C V) (r:ℝ):d.field π₀ (W.applyTo t) r=(W.w r:ℂ) • d.field π₀ t r:=by
    rw [Chart.field,W.scalar,Chart.field];exact smul_comm ..
  have i:⟪d.lift π₀ x,d.lift π₀ (W.applyTo (W.applyTo x))⟫=
      ⟪d.lift π₀ (W.applyTo x),d.lift π₀ (W.applyTo x)⟫:=by
    rw [L2.inner_def,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [d.lift_rep π₀ x,d.lift_rep π₀ (W.applyTo x),
      d.lift_rep π₀ (W.applyTo (W.applyTo x))] with r u v w
    rw [u,v,w,e,e,inner_smul_left,Complex.conj_ofReal,inner_smul_right]
  rw [i,norm_sq_eq_re_inner (𝕜:=ℂ)];rfl

def residue (W:Weight) (π₀:V→ₗ[ℂ] S) (d:Chart) (n b:Form V) (E D:ℝ)
    (x:C V) (r:ℝ):ℝ:=
  let z:=W.applyTo x
  ⟪deriv (wave π₀ x) r,d.flux π₀ (W.applyTo z) r⟫.re+
    d.f r*(n r (z.val r) (z.val r)).re+d.f r*(b r (z.val r) (z.val r)).re-
    E*(d.f r*‖wave π₀ z r‖^2)+D*(d.f r*‖wave π₀ x r‖^2)

variable (an:Fibre n) (ab:Fibre b)
include an ab

theorem residue_integral (E D:ℝ) (x:C V) :
    Integrable (W.residue π₀ d n b E D x) dr ∧
    (∫ r,W.residue π₀ d n b E D x r ∂dr)=
      (d.diagonal π₀ n x (W.applyTo (W.applyTo x))).re+
        (d.potential b x (W.applyTo (W.applyTo x))).re-
          E*‖d.lift π₀ (W.applyTo x)‖^2+D*‖d.lift π₀ x‖^2:=by
  let z:=W.applyTo x
  have i:=d.kinetic_int π₀ x (W.applyTo z)
  have a:Integrable (fun r=>⟪deriv (wave π₀ x) r,d.flux π₀ (W.applyTo z) r⟫.re) dr:=i.re
  have j:=d.potential_int an z
  have k:=d.potential_int ab z
  have u:=(d.mass_int π₀ z).const_mul E
  have v:=(d.mass_int π₀ x).const_mul D
  refine ⟨((((a.add'' j).add'' k).sub' u).add v),?_⟩
  unfold residue
  dsimp only
  rw [integral_add (((a.add'' j).add'' k).sub' u) v,integral_sub ((a.add'' j).add'' k) u,
    integral_add (a.add'' j) k,integral_add a j,
    show (∫ r,⟪deriv (wave π₀ x) r,d.flux π₀ (W.applyTo z) r⟫.re ∂dr)=(d.kinetic π₀ x (W.applyTo z)).re from integral_re i,
    integral_const_mul,integral_const_mul,Chart.diagonal,Complex.add_re,
    W.commute an,W.commute ab,d.potential_re an,d.potential_re ab,d.mass,d.mass]
end Weight

end Decay

end UV.WilsonForm
