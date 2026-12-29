import UV.RelativisticFlightVacuumHamiltonian
import UV.OpticalEndpointFormBlocks

/-! Selection of the actual pair kernel including both occupation signs and all Maxwell modes. Multiplication by the creation character shifts the angular integer by precisely ℓ. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay
variable (M:Model) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

theorem singleton (P:Finset (Signed n)→Prop) (a:fibres n) (c:ℂ):
    Lowest.cut (Lowest.sector P) (Finsupp.single a c)=if P a.1 then Finsupp.single a c else 0:=by
  ext i
  by_cases r:i=a
  · subst i
    rw [Lowest.cut_at]
    split <;>simp_all [Lowest.sector]
  rw [Lowest.cut_at,Finsupp.single_eq_of_ne r,ite_self]
  split <;>simp [Finsupp.single_eq_of_ne r]

theorem adjacent (l z:ℤ):
    Lowest.Adjacent (fun A:Finset (Signed n)=>winding l 0 A=z+l)
      (fun A=>winding l 0 A=z):=by
  intro i k A u v
  simp only [shifted_pair l 0 i k A u v,add_left_inj]

abbrev creation (r:ℝ):Occupied n→Occupied n→ℂ:=
  (physicalLink M M.E.sub e h).mean (Oscillator.basis MaxwellMode) (species false) (species true) r

theorem selection (l:ℤ) (r:ℝ) (a b:fibres n) (c f:ℂ)
    (p:creation M e h r (Finsupp.single a c) (Finsupp.single b f)≠0):
    winding l 0 a.1=winding l 0 b.1+l:=by
  have g:=Lowest.slide M e M.E.sub h _ _ (adjacent l (winding l 0 b.1))
    M.g r (Finsupp.single a c) (Finsupp.single b f)
  rw [singleton,singleton,if_pos rfl] at g
  by_contra k
  rw [if_neg k] at g
  apply p
  refine g.symm.trans ?_
  unfold Lowest.partner Link.mean
  simp [Link.kernel,raise,entry]

end UV.WilsonForm.FlightVacuum
