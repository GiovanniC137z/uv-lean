import UV.OpticalEndpointFormGround
import UV.OpticalEndpointFormFit

/-! The charged-transfer proposition on its smooth quartic-tip profile. The heat time, exponential readout and centrifugal potential use the same r. The normal angular integer is independent of electric charge. -/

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
variable (s:M.E.detPower<2)

def Conclusions (a:ℝ) :Prop:=
  (∀ g:ℝ,∃ t:ℝ,relative M d j e s g t ∧
    ∃ c:Closed (entrance d 1) (full M d j e s g t),c.Hamiltonian t) ∧
  (∃ δ:ℝ,0<δ ∧ ∀ g:ℝ,|g|<δ→∃ t:ℝ,relative M d j e s g t ∧
    ∃ c:Closed (entrance d 1) (full M d j e s g t),c.Hamiltonian t ∧ Ground M d j e s g t c) ∧
  (∀ (g t:ℝ),relative M d j e s g t→
    ∀ (c:Closed (entrance d 1) (full M d j e s g t)) (x:fullSpace) (E:ℝ),
      c.graph t x (E • x)→j≠0→moments x ∧
        ∀ α:ℝ,0<α→3*α< |(j:ℝ)|/a→exponentialMass α x)

theorem conclude (b:M.E.b=0) {a:ℝ} (o:0<a)
    (p:Tendsto (fun r=>d.f r/r^4) (𝓝[>] (0:ℝ)) (𝓝 a)):Conclusions M d j e s a:=by
  refine ⟨every_real M d j e s,small M d j e s b,?_⟩
  intro g t w c x E h k
  exact ⟨interacting_moments (turn M g) d j e s one_unit w c o p h k,fun _ l v=>
    (interacting_decay (turn M g) d j e s one_unit w c o p h l v).1⟩

theorem charged_transfer (U:Model false) (b:U.E.b=0)
    {f:ℝ→ℝ} {a:ℝ} (c:ContDiffOn ℝ ∞ f (Ioc 0 1))
    (p:∀ r∈Ioc (0:ℝ) 1,0<f r) (o:0<a) (l:Tendsto (fun r=>f r/r^4) (𝓝[>] (0:ℝ)) (𝓝 a)):
    ∃ d:Chart,EqOn d.f f interval ∧
      (∀ r∈interval,U.unscaled.spread r^2=U.κ*r ∧ radius U.unscaled r=r) ∧
      ∃ s:U.unscaled.E.detPower<2,Conclusions U.unscaled d j e s a:=by
  obtain ⟨d,h,q⟩:=chart_of_profile c p o l
  have t:U.E.α=1:=U.E.sub
  have u:U.E.detPower<2:=by norm_num [Exponents.detPower,t,b]
  refine ⟨d,h,?_,u,conclude U.unscaled d j e u b o q⟩
  intro r hr
  have m:=U.unscaled.moving_readout hr.1
  rw [spread_sq,m.1,radius,if_pos hr.1,m.2,show U.unscaled.a=1 from rfl,one_mul]
  exact ⟨rfl,rfl⟩

end Lowest

end UV.WilsonForm
