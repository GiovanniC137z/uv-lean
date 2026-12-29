import UV.OpticalEndpointFormPrice

/-! The simultaneous photon and matter vacuum is annihilated by every density mode. A pair annihilator on its bra also vanishes, so its variational cost is exactly the radial form. -/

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

theorem idle_vac (a:ℂ):active (Finsupp.single (vac n) a)=∅:=by
  by_cases z:a=0
  · simp [z,active]
  rw [active,Finsupp.support_single_ne_zero _ z,Finset.singleton_biUnion]
  rfl

theorem no_cost (a:ℂ) (r:ℝ) (x:Occupied n):
    electro M e n r (Finsupp.single (vac n) a) x=0:=by
  unfold electro Width.square
  refine (tsum_congr ?_).trans tsum_zero
  intro k
  rw [Width.term,density_sum,idle_vac,Finset.sum_empty,inner_zero_left,mul_zero]

theorem no_raise (a:ℂ) (r:ℝ) (x:Occupied n):
    (physicalLink M s e h).mean (Oscillator.basis MaxwellMode) (species false) (species true)
      r (Finsupp.single (vac n) a) x=0:=by
  unfold Link.mean
  apply integral_eq_zero_of_ae
  filter_upwards with t
  rw [Link.kernel,raise]
  refine (tsum_congr ?_).trans tsum_zero
  intro k
  rw [entry,sample_idle _ _ (by rw [idle_vac];simp),map_zero,inner_zero_left,mul_zero]

theorem blank_entry (x:C ℂ) (y:C (Occupied n)):
    diag M d j e n (place (vac n) x) y=bare d j x (piece (vac n) y):=by
  rw [split_diag,flat_entry]
  have p:energy M (vac n)=0:=by simp [energy,vac,free,maxwell]
  rw [p,Complex.ofReal_zero,zero_mul,add_zero]
  apply add_eq_left.mpr
  unfold Chart.potential
  apply integral_eq_zero_of_ae
  filter_upwards with r
  change (d.f r:ℂ)*electro M e n r (Finsupp.single (vac n) (x.val r)) (y.val r)=0
  rw [no_cost,mul_zero]

theorem blank_hop (x y:C ℂ):interaction M d e s h (place (vac n) x) (place (vac n) y)=0:=by
  unfold interaction Chart.potential
  apply integral_eq_zero_of_ae
  filter_upwards with r
  change (d.f r:ℂ)*offBlock M s e h r (Finsupp.single (vac n) (x.val r))
    (Finsupp.single (vac n) (y.val r))=0
  rw [offBlock,Link.interaction,no_raise,no_raise,map_zero,add_zero,mul_zero]

end Lowest

end UV.WilsonForm
