import UV.OpticalEndpointFormBase

/-! An explicit graph realization of the moving Hamiltonian. The lower bound, graph domain density and equality to the adjoint are all conclusions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [LinearOrder K] [DecidableEq Γ]
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane
variable {cal:Bool} (M:Model cal)

variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]
  (P:HilbertBasis Γ ℂ (Lp ℂ 2 μ)) (d:Chart) (j:ℤ) (e:ℝ) (σ:NonzeroMode→K≃K)
  (s:K→ℝ) (ph:Γ→ℝ) (L:Link Ω I) (p h:I→K)

def Realized (d:Chart) (n b:Form (Test K Γ)) : Prop:=
  let E:=embed (Label K Γ)
  ∃ t:ℝ, Relative (d.lift E) (d.diagonal E n) (d.potential b) t ∧
    ∃ c:Closed (d.lift E) (shifted (d.lift E) (d.diagonal E n) (d.potential b) t),
      c.Hamiltonian t

theorem realize (hs:∀ i,|s i|≤1) (hp:∀ a,0≤ph a) (ip:Function.Injective p)
    (ih:Function.Injective h) :
    Realized d (base M d j e σ s ph) (L.interaction P p h):=by
  have a:=base_reg M d j e σ s ph hs hp
  exact d.form_sum (faithful _) (total _) a.fibre (L.interaction_fibre P ip ih) a.2.2.1
    a.2.2.2 (L.interaction_small P ip ih M.hm (base_floor M d j e σ s ph hs hp))

end Band

end UV.WilsonForm
