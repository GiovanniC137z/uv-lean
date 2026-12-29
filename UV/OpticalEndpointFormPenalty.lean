import UV.OpticalEndpointFormBalance
import UV.OpticalEndpointFormFatou

/-! Pointwise weighted estimate before taking any limit. A single lower bound for the diagonal plus the real hopping form is sufficient. -/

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

def Floor (π₀:V→ₗ[ℂ] S) (n b:Form V) (L:ℝ→ℝ):Prop:=
  ∀ r∈interval,∀ x,L r*‖π₀ x‖^2≤(n r x x).re+(b r x x).re

variable {L Z:ℝ→ℝ} {E D:ℝ} (W:Weight)
def price (W:Weight) (L:ℝ→ℝ) (E D:ℝ) (r:ℝ):=(L r-E)*W.w r^2-deriv W.w r^2+D

theorem penalty (a:Floor π₀ n b L)
    (f:∀ r∈interval,Z r≤price W L E D r) (x:C V) {r:ℝ} (hr:r∈interval):
    Z r*‖d.field π₀ x r‖^2≤W.residue π₀ d n b E D x r:=by
  have m:=d.pos hr
  have u:=mul_le_mul_of_nonneg_left (a r hr ((W.applyTo x).val r)) m.le
  change d.f r*(L r*‖wave π₀ (W.applyTo x) r‖^2)≤_ at u
  have t:=W.kinetic_identity d π₀ x hr
  have e:‖d.field π₀ x r‖^2=d.f r*‖wave π₀ x r‖^2:=by
    rw [Chart.field,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt m.le]
  apply (mul_le_mul_of_nonneg_right (f r hr) (sq_nonneg _)).trans
  unfold price Weight.residue
  dsimp only
  have k:=mul_nonneg m.le (sq_nonneg ‖deriv (wave π₀ (W.applyTo x)) r‖)
  rw [e] at t ⊢
  rw [W.scalar,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at u ⊢
  linarith only [u,t,k]

theorem penalty_bill (a:Floor π₀ n b L) (p:Fibre n) (q:Fibre b)
    (g:∀ r∈interval,0≤Z r) (f:∀ r∈interval,Z r≤price W L E D r) (x:C V):
    bill Z (d.lift π₀ x)≤ENNReal.ofReal ((d.diagonal π₀ n x (W.applyTo (W.applyTo x))).re+
      (d.potential b x (W.applyTo (W.applyTo x))).re-
        E*‖d.lift π₀ (W.applyTo x)‖^2+D*‖d.lift π₀ x‖^2):=by
  obtain ⟨i,r⟩:=W.residue_integral π₀ d p q E D x
  rw [←r]
  apply bill_bound g i
  filter_upwards [d.lift_rep π₀ x,radial_ae] with t k u
  rw [k]
  exact penalty W a f x u

end Decay

end UV.WilsonForm
