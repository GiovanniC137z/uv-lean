import UV.OpticalEndpointFormPoisson
import UV.OpticalEndpointFormSmall

/-! Angular, free matter, Maxwell and full Coulomb terms on the same radial test core. Electric charge and normal angular index remain independent. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane
variable {cal:Bool} (M:Model cal)

def angular (d:Chart) (j:ℤ) (r:ℝ):ℝ:=(j:ℝ)^2/(d.f r)^2
theorem angular_reg (d:Chart) (j:ℤ):
    Regular (embed (Label K Γ)) (fun r x y=>(angular d j r:ℂ)*⟪embed _ x,embed _ y⟫):=by
  apply regular_scalar
  · exact measurable_const.div (d.m.pow_const _)
  · exact continuousOn_const.div (d.c.continuousOn.pow 2) (fun _ h=>(pow_pos (d.pos h) _).ne')
  intro r _
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

variable (d:Chart) (j:ℤ) (e:ℝ) (σ:NonzeroMode→K≃K) (s:K→ℝ) (ph:Γ→ℝ)
def base :Form (Test K Γ):=fun r x y=>level (free M.m ph) x y+
    ((angular d j r:ℂ)*⟪embed _ x,embed _ y⟫+(poisson M e).square σ s r x y)

variable (hs:∀ i,|s i|≤1) (hp:∀ a,0≤ph a)
include hs hp
theorem base_reg : Regular (embed _) (base M d j e σ s ph):=by
  have a:∀ i:Label K Γ,0≤free M.m ph i:=fun i=>
    add_nonneg (mul_nonneg M.hm.le (Nat.cast_nonneg _)) (hp _)
  exact (regular_level a).add ((angular_reg d j).add ((poisson M e).regular σ s hs))

theorem base_floor (r:ℝ) (hr:r∈interval) (x:Test K Γ):
    M.m*number x≤(base M d j e σ s ph r x x).re:=by
  rw [base,Complex.add_re]
  exact (number_le hp M.m x).trans (le_add_of_nonneg_right
    (((angular_reg d j).add ((poisson M e).regular σ s hs)).2.2.2 r hr x))

end Band

end UV.WilsonForm
