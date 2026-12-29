import UV.OpticalAngularVacuumFactor
import UV.OpticalAngularVacuumLinear
import UV.OpticalAngularVacuumJoint
import UV.OpticalAngularVacuumPackets

/-! The density formulation for the actual angular preparations, including the dispersive flights. Each specialization carries every column and every angular component. -/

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

variable {I:Type} (F:Family I) (a:allowed M F.gap)

theorem projected_mass (v:Tuple I):
    HasSum (fun i:I=>‖projected n i v‖^2) (‖v‖^2):=by
  change HasSum (fun i:I=>‖radialKet (v i) n‖^2) (‖v‖^2)
  simp only [radial_mass]
  simpa using lp.hasSum_norm (p:=2) (by norm_num) v

theorem tuple_intrinsic (b:HilbertBasis ℕ ℂ (Tuple I)) {ρ:Tuple I→L[ℂ]Tuple I}
    (d:Density b ρ):
    Intrinsic (formAt M e h F a) (realizationAt M e h F a) (shift M e h F.gap a) M.T
      (projected n) b ρ:=
  intrinsic _ _ _ _ _ _ _
    (fun i=>block_trial M e h F.gap F.offset F.jump (F.index i) a (F.separates i))
    M.ht.le (projected_mass (n:=n)) d

variable (L:Model false)

theorem nonzero_density (b:HilbertBasis ℕ ℂ Gap.Vector) {ρ:Gap.Vector→L[ℂ]Gap.Vector}
    (d:Density b ρ):
    let K:=L.unscaled
    let p:allowed K 1:=.inr zero_lt_one
    Intrinsic (formAt K e h nonzero p) (realizationAt K e h nonzero p)
      (shift K e h 1 p) K.T (projected n) b ρ:=
  tuple_intrinsic L.unscaled e h nonzero (.inr zero_lt_one) b d

theorem orbit_density (D:BundleGap) (b:HilbertBasis ℕ ℂ D.Vector) {ρ:D.Vector→L[ℂ]D.Vector}
    (d:Density b ρ):
    let K:=L.unscaled
    let p:allowed K D.lower:=.inr D.pos
    Intrinsic (formAt K e h (orbit D) p) (realizationAt K e h (orbit D) p)
      (shift K e h D.lower p) K.T (projected n) b ρ:=
  tuple_intrinsic L.unscaled e h (orbit D) (.inr D.pos) b d

variable (K:Model) (l:ℤ) (b:HilbertBasis ℕ ℂ Model.State) {ρ:Model.State→L[ℂ]Model.State}

theorem optical_density (d:Density b ρ):
    let A:=K.placed 0
    let p:allowed A 0:=.inl K.E.sub
    Intrinsic (formAt A e h (optical l) p) (realizationAt A e h (optical l) p)
      (shift A e h 0 p) A.T (polarMap n) b ρ:=
  intrinsic _ _ _ _ _ _ _
    (fun j=>block_trial (K.placed 0) e h 0 0 l j (.inl K.E.sub) (through_zero l j))
    K.ht.le (fun v=>all_angular v n) d

theorem flight_density (d:Density b ρ):
    Intrinsic (totalForm K e h l) (realization K e h l) (bound K e h)
      K.T (polarMap n) b ρ:=
  intrinsic _ _ _ _ _ _ _ (flight_trial K e h l) K.ht.le (fun v=>all_angular v n) d

theorem flight_independent (p q:Preparation) (x:Represents p.v ρ) (y:Represents q.v ρ):
    vacuum K e h l p=vacuum K e h l q:=by
  obtain ⟨a,z⟩:=trace_absolute K e h l p
  obtain ⟨c,w⟩:=trace_absolute K e h l q
  apply Complex.ofReal_injective
  refine z.tsum_eq.symm.trans (Eq.trans ?_ w.tsum_eq)
  exact same_value (totalForm K e h l) (realization K e h l) (bound K e h)
    K.T (polarMap n) K.ht.le p.trace q.trace x y a c

end UV.WilsonForm.AngularVacuum
