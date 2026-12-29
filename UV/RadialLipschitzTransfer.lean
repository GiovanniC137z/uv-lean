import UV.RadialLipschitzIdentity
import UV.OpticalEndpointFormTransfer

/-! Specialization to the very same charged transfer, for every hopping strength, angular index and electric charge. Only the separate inverse moments require a nonzero angular index. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment
open UV.MovingGauss UV.SectorPlane UV.SlabPhoton UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Lowest
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ)
    (s:M.E.detPower<2) {g t:ℝ}

theorem eigenvector (r:relative M d j e s g t)
    (c:Closed (entrance d 1) (full M d j e s g t))
    {x:fullSpace} {E:ℝ} (u:c.graph t x (E • x)) {K:ℝ≥0} {w:ℝ→ℝ}
    (l:LipschitzOnWith K w interval):identityAt c x E w:=
  lipschitz (diag_reg M d j e 1) (hop_reg (turn M g) e s one_unit)
    r c (trial M d j e s one_unit r) u l

theorem charged_localization (U:Model false) (b:U.E.b=0)
    {f:ℝ→ℝ} {a:ℝ} (c:ContDiffOn ℝ ∞ f (Ioc 0 1))
    (p:∀ r∈Ioc (0:ℝ) 1,0<f r) (o:0<a) (l:Tendsto (fun r=>f r/r^4) (𝓝[>] (0:ℝ)) (𝓝 a)):
    ∃ d:Chart,EqOn d.f f interval ∧
      (∀ r∈interval,U.unscaled.spread r^2=U.κ*r ∧ radius U.unscaled r=r) ∧
      ∃ s:U.unscaled.E.detPower<2,Conclusions U.unscaled d j e s a ∧
        ∀ (g t:ℝ),relative U.unscaled d j e s g t→
        ∀ (A:Closed (entrance d 1) (full U.unscaled d j e s g t)) (x:fullSpace) (E:ℝ),
          A.graph t x (E • x)→∀ (K:ℝ≥0) (w:ℝ→ℝ),LipschitzOnWith K w interval→identityAt A x E w:=by
  obtain ⟨d,r,v,t,h⟩:=charged_transfer j e U b c p o l
  exact ⟨d,r,v,t,h,fun _ _ z A _ _ m _ _ y=>eigenvector U.unscaled d j e t z A m y⟩


end UV.WilsonForm.Decay.Localization
