import UV.RelativisticFlightVacuumJump
import UV.OpticalEndpointFormModeShift
import UV.OpticalEndpointCircleTime

/-! Fourier coordinates for a pair creation with angular character ℓ. The conserved integer is the angular index less ℓ times the particle count. The reindexing covers every integer in every occupation sector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {n:ℕ}
open CircleClock

def particles (A:Finset (Signed n)):ℤ:=∑ i∈A,if i.species then (0:ℤ) else 1
def winding (l j:ℤ) (A:Finset (Signed n)):ℤ:=j+l*particles A

def reindex (n:ℕ) (l:ℤ):ℤ × fibres n ≃ ℤ × fibres n where
  toFun p:=(winding l p.1 p.2.1,p.2)
  invFun p:=(p.1-l*particles p.2.1,p.2)
  left_inv p:=by simp [winding]
  right_inv p:=by simp [winding]

theorem empty_winding (l j:ℤ):winding l j (∅:Finset (Signed n))=j:=by
  simp [winding,particles]

theorem shifted_pair (l j:ℤ) (i k:Mode n) (A:Finset (Signed n))
    (u:species true k∉A) (v:species false i∉insert (species true k) A):
    winding l j (insert (species false i) (insert (species true k) A))=winding l j A+l:=by
  rw [winding,winding,particles,particles,Finset.sum_insert v,Finset.sum_insert u]
  simp only [species,Bool.false_eq_true,if_false,if_true,zero_add]
  ring

theorem angular_character (l j:ℤ) (i k:Mode n) (A:Finset (Signed n))
    (u:species true k∉A) (v:species false i∉insert (species true k) A)
    (θ:CircleClock.Angle):
    fourier (winding l j (insert (species false i) (insert (species true k) A))) θ=
      fourier (winding l j A) θ*fourier l θ:=by
  rw [shifted_pair l j i k A u v,fourier_add]

theorem winding_sector (l j a:ℤ):Lowest.Within
    (fun A:Finset (Signed n)=>winding l j A=a):=by
  intro i k e A u v
  have b:particles (insert i (A.erase k))=particles A:=by
    rw [particles,particles,Finset.sum_insert v,e]
    exact Finset.add_sum_erase _ (fun i=>if i.species then (0:ℤ) else 1) u
  simp only [winding,b]

theorem winding_removal {s:Residual n} {a b:fibres n} {i k:Signed n}
    (v:removal s a i) (w:removal s b k) (l j:ℤ):
    winding l j a.1=winding l j b.1:=by
  rw [winding,winding,particles,particles,←v.2.2,←w.2.2,
    Finset.sum_insert v.2.1,Finset.sum_insert w.2.1,v.1,w.1]

end UV.WilsonForm.FlightVacuum
