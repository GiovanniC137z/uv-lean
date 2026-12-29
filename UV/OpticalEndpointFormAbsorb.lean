import UV.OpticalEndpointFormHardy
import UV.OpticalEndpointFormDiagonal
import UV.OpticalVolumeRadial

/-! A subquadratic inverse radial power can be absorbed with any prescribed relative coefficient. The proof is uniform over the entire compact test core. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}

namespace Chart
variable (d:Chart)

def LocalSmall (π₀:V→ₗ[ℂ] S) (n b:Form V) (s A:ℝ):Prop:=
  0<s ∧ s<2 ∧ 0≤A ∧ ∀ r∈interval,∀ z,
    |(b r z z).re|≤(n r z z).re/2+A*r^(-s)*‖π₀ z‖^2

variable {n b:Form V} {s A:ℝ}
theorem local_absorb (k:LocalSmall π₀ n b s A) {η:ℝ} (h:0<η):
    ∃ D:ℝ,0≤D ∧ ∀ r∈interval,∀ z,
      |d.f r*(b r z z).re|≤d.f r*(n r z z).re/2+
        (η*d.hi*(r^2*‖π₀ z‖^2)+D*(d.f r*‖π₀ z‖^2)):=by
  obtain ⟨D,d₀,p⟩:=OpticalPairVolume.hardy_volume_absorption k.1 k.2.1 h k.2.2.1
  refine ⟨D,d₀,fun r hr z=>?_⟩
  have m:=p zero_lt_one hr.1
  rw [one_rpow,mul_one,mul_one] at m
  have t:d.f r*(η/r^2)≤η*d.hi*r^2:=by
    refine (mul_le_mul_of_nonneg_right (d.upper r hr) (by positivity:0≤η/r^2)).trans_eq ?_
    have a:=hr.1
    field_simp
  rw [abs_mul,abs_of_pos (d.pos hr)]
  refine (mul_le_mul_of_nonneg_left (k.2.2.2 r hr z) (d.pos hr).le).trans ?_
  have j:=mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left m (d.pos hr).le).trans
    (show d.f r*(η/r^2+D)≤η*d.hi*r^2+d.f r*D from by rw [mul_add];exact add_le_add t le_rfl)) (sq_nonneg ‖π₀ z‖)
  linarith only [j]

theorem potential_int (p:Fibre n) (x:C V):Integrable (fun r=>d.f r*(n r (x.val r) (x.val r)).re) dr:=by
  apply (d.insert_int p x x).re.congr
  filter_upwards with r
  exact Complex.re_ofReal_mul ..

theorem radial_ineq (p:Fibre n) (a:Fibre b) (k:LocalSmall π₀ n b s A) {η:ℝ} (h:0<η):
    ∃ D:ℝ,0≤D ∧ ∀ x:C V,
      |(d.potential b x x).re|≤(d.potential n x x).re/2+
        (η*d.hard*(d.kinetic π₀ x x).re+D*‖d.lift π₀ x‖^2):=by
  obtain ⟨D,hd,u⟩:=d.local_absorb k h
  refine ⟨D,hd,fun x=>?_⟩
  have g:=integral_cont (show Continuous (fun r:ℝ=>r^2*‖wave π₀ x r‖^2) from
    (continuous_id.pow 2).mul ((wave_smooth π₀ x).continuous.norm.pow _))
  have g₁:=g.const_mul (η*d.hi)
  have g₂:=(d.mass_int π₀ x).const_mul D
  have g₃:=(d.potential_int p x).div_const 2
  rw [d.potential_re a,d.potential_re p,d.mass]
  refine (abs_integral_le_integral_abs ..).trans ?_
  have c:=integral_mono_ae (d.potential_int a x).abs
    (show Integrable (fun r=>d.f r*(n r (x.val r) (x.val r)).re/2+
      (η*d.hi*(r^2*‖wave π₀ x r‖^2)+D*(d.f r*‖wave π₀ x r‖^2))) dr from
      g₃.add (g₁.add g₂)) (radial_ae.mono fun r hr=>u r hr (x.val r))
  have gs:Integrable (fun r=>η*d.hi*(r^2*‖wave π₀ x r‖^2)+D*(d.f r*‖wave π₀ x r‖^2)) dr:=g₁.add g₂
  refine c.trans ?_
  rw [integral_add g₃ gs,integral_add g₁ g₂,integral_div,integral_const_mul,
    integral_const_mul]
  exact add_le_add le_rfl (add_le_add (by
    rw [mul_assoc,mul_assoc η]
    exact mul_le_mul_of_nonneg_left (d.hardy_control π₀ x) h.le) le_rfl)


end Chart

end UV.WilsonForm
