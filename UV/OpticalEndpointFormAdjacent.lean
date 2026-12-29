import UV.OpticalEndpointFormPhotonCut
import UV.OpticalEndpointFormModeShift

/-! The Wilson pair matrix element preserves the charge sector and connects the bare vacuum exclusively to the one-particle, one-hole sector. -/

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

open scoped Classical
variable (P Q:Finset (Signed n)→Prop) (a:Adjacent P Q)
include a

theorem take_two (t:Waves) (x:Occupied n) (i k:Mode n) (S:Finset (Signed n)):
    annihilator (species true k) (annihilator (species false i)
      (sampleMatter t (cut (sector P) x))) (S,())=
    if Q S then annihilator (species true k) (annihilator (species false i)
      (sampleMatter t x)) (S,()) else 0:=by
  simp only [annihilator_apply,sample_cut]
  by_cases b:species true k∈S
  · simp [b]
  by_cases w:species false i∈insert (species true k) S
  · simp [b,toggle,w]
  simp only [toggle,if_neg b,if_neg w,a _ _ _ b w]
  split <;>simp

theorem pass_two (t:Waves) (x y:Occupied n) (i k:Mode n):
    ⟪annihilator (species true k) (annihilator (species false i)
      (sampleMatter t (cut (sector P) x))),sampleMatter t y⟫=
    ⟪annihilator (species true k) (annihilator (species false i)
      (sampleMatter t x)),sampleMatter t (cut (sector Q) y)⟫:=by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  rintro ⟨S,⟨⟩⟩
  rw [take_two P Q a,sample_cut]
  split <;>simp

theorem slide (g r:ℝ) (x y:Occupied n):
    partner M e s h g r (cut (sector P) x) y=partner M e s h g r x (cut (sector Q) y):=by
  unfold partner Link.mean
  apply integral_congr_ae
  filter_upwards with t
  rw [Link.kernel,Link.kernel,raise,raise]
  refine tsum_congr fun k=>?_
  rw [entry,entry]
  exact congrArg (_*·) (pass_two P Q a t x y k.1 k.2)

end Lowest

end UV.WilsonForm
