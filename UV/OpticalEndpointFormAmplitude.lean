import UV.OpticalEndpointFormTurning

/-! The actual integrated hopping form has a common linear amplitude. This follows through the full spatial operator, occupation series, photon integral, adjoint and radial integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
variable (s:M.E.detPower<2) {u:SpinFrame n} (h:unitFrame u)

abbrev partner (g:ℝ) (r:ℝ) (x y:Occupied n):=
    (physicalLink (turn M g) s e h).mean (Oscillator.basis MaxwellMode) (species false) (species true) r x y
abbrev hop (g:ℝ):=interaction (turn M g) d e s h
abbrev fieldQ (g t:ℝ):=shifted (entrance d n) (diag M d j e n) (hop M d e s h g) t

theorem linear_partner (g r:ℝ) (x y:Occupied n):
    partner M e s h g r x y=(g:ℂ)*partner M e s h 1 r x y:=by
  unfold partner Link.mean
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [Link.kernel,Link.kernel,raise,raise,←tsum_mul_left]
  exact tsum_congr fun k=>by rw [entry,entry,linear_link M e s h g,mul_assoc]

theorem linear_hop (g:ℝ) (x y:C (Occupied n)):
    hop M d e s h g x y=(g:ℂ)*hop M d e s h 1 x y:=by
  unfold hop interaction Chart.potential
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  change (d.f r:ℂ)*(partner M e s h g r (x.val r) (y.val r)+
    conj (partner M e s h g r (y.val r) (x.val r)))=_
  rw [linear_partner M e s h g,linear_partner M e s h g,map_mul,Complex.conj_ofReal,
    ←mul_add,mul_left_comm]
  rfl

theorem perturbation {g t:ℝ} (r:Relative (entrance d n) (diag M d j e n) (hop M d e s h 1) t)
    (l:|g|≤1):Relative (entrance d n) (diag M d j e n) (hop M d e s h g) t:=by
  refine ⟨r.1,fun x=>?_⟩
  rw [linear_hop M d e s h g,Complex.re_ofReal_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) l).trans (r.2 x)

theorem diagonal_p (n:ℕ):Principal (entrance d n) (diag M d j e n):=by
  have p:=diag_reg M d j e n
  exact d.principal (faithful _) (total _) p.fibre p.2.2.1 p.2.2.2

theorem trial {g t:ℝ} (r:Relative (entrance d n) (diag M d j e n) (hop M d e s h g) t):
    Trial (entrance d n) (fieldQ M d j e s h g t):=
  perturb (diagonal_p M d j e n) r (d.potential_pair (hop_reg (turn M g) e s h))

end Lowest

end UV.WilsonForm
