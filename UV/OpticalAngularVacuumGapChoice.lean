import UV.OpticalAngularVacuumPhysical
import UV.OpticalAngularVacuumUniqueness
import UV.OpticalAngularVacuumFamily

/-! The auxiliary common angular gap is absent from the unshifted test energy. Changing it within its proved range leaves the Hamiltonian graph and the full real-charge transfer unchanged. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {cal:Bool} (M:Model cal) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

variable (θ:ℝ) (l j:ℤ) (δ ε:ℝ) (a:allowed M δ) (b:Separated δ θ l j)
  (g:allowed M ε) (k:Separated ε θ l j)

theorem independent_floor:
    let c:=operatorBlock M e h δ θ l j a b
    let d:=operatorBlock M e h ε θ l j g k
    let s:=shift M e h δ a
    let t:=shift M e h ε g
    (∀ x y,c.graph s x y ↔ d.graph t x y) ∧
    (∀ T:ℝ,0≤T→evolve c s T=evolve d t T):=by
  intro c d s t
  have u:EqualEnergy c d s t:=fun x=>
    (physical_cost M e h δ θ l j a b x).trans (physical_cost M e h ε θ l j g k x).symm
  exact ⟨same_graph c d s t u,fun _ p=>equal_transfer c d s t
    (block_trial M e h δ θ l j a b) (block_trial M e h ε θ l j g k) u p⟩

variable {I:Type} (F G:Family I) (u:allowed M F.gap) (v:allowed M G.gap)

theorem same_entries (x:F.offset=G.offset) (y:F.jump=G.jump) (z:F.index=G.index)
    (w:ℕ→I→Block n):matrix M e h F u w=matrix M e h G v w:=by
  obtain ⟨p,f,i,r,b⟩:=F
  obtain ⟨q,l,s,k,t⟩:=G
  dsimp only at x y z
  subst l s k
  funext j
  have r:=(independent_floor M e h f i (r j.2) p q u (b j.2) v (t j.2)).2 M.T M.ht.le
  exact congrArg (fun L:Block n→L[ℂ]Block n=>⟪w j.1 j.2,L (w j.1 j.2)⟫) r

end UV.WilsonForm.AngularVacuum
