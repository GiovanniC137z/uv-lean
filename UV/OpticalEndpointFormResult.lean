import UV.OpticalEndpointFormCharged
import UV.OpticalEndpointDressedOptical

/-! The optical dressed theorem with the same periods, lapse, aperture, mass, hopping amplitude, electric charge and angular integer in the Hamiltonian and all ordered slab claims. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
namespace Band
variable {cal:Bool} (M:Model cal)

def admissible (d:Chart) (j:ℤ) (e:ℝ) (s:M.E.detPower<2) :Prop:=
    (M.E.b=0 ∧ Realized d (diagonalBlock M d j e 1) (offBlock M s e one_unit)) ∨
    (M.E.b=1 ∧ Realized d (diagonalBlock M d j e 2) (offBlock M s e two_unit))
theorem all_strengths (d:Chart) (j:ℤ) (e:ℝ) (s:M.E.detPower<2):
    admissible M d j e s:=by
  rcases M.E.slots with b|b
  · exact Or.inl ⟨b,charged M s e one_unit d j⟩
  exact Or.inr ⟨b,charged M s e two_unit d j⟩

theorem charged_scalar (U:Model false) (b:U.E.b=0) (d:Chart) (j:ℤ) (e:ℝ):
    ∃ s:U.unscaled.E.detPower<2,Realized d (diagonalBlock U.unscaled d j e 1)
      (offBlock U.unscaled s e one_unit):=by
  have a:U.E.α=1:=U.E.sub
  have s:U.E.detPower<2:=by norm_num [Exponents.detPower,b,a]
  exact ⟨s,charged U.unscaled s e one_unit d j⟩

theorem dressed_all (U:Model) (j:ℤ):
    let V:=U.placed 0
    (∀ e:ℝ,admissible V quartic j e V.E.sub) ∧
    ∀ (v w:RadialEnd),PositiveEnd v→PositiveEnd w→∀ (hv:v≠0) (hw:w≠0),
    let R:=V.angularState j (scaled_ne hv) (scaled_ne hw)
    (∃ J:Type,Countable J ∧ Nonempty (HilbertBasis J ℝ NoiseSpace)) ∧
    (∃ L:Type,Countable L ∧ Nonempty (V.CarrierBasis L)) ∧
    R.ρ=V.law.withDensity (fun p=>ENNReal.ofReal
      (V.external (scaledEnd v) (scaledEnd w) j p).re) ∧
    (∀ p:V.Path,∀ t∈Icc (0:ℝ) U.T,V.lapseAt p t^2=U.κ*p.val t^U.E.α ∧
      V.aperture p t=U.a*p.val t^U.E.γ) ∧
    (∀ (L:Type) [DecidableEq L] [Countable L] (c:V.CarrierBasis L),V.arbitraryClaims c R):=by
  intro V
  exact ⟨fun e=>all_strengths V quartic j e _,fun _ _ pv pw hv hw=>U.dressed_optical j pv pw hv hw⟩

end Band

end UV.WilsonForm
