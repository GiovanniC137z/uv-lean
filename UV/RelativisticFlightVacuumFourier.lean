import UV.RelativisticFlightVacuumSelection

/-! Check the matrix obtained by integrating the actual angular character. Creation and its adjoint are both retained. After reindexing they act in one block with the physical spatial Wilson kernel. -/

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
open CircleClock

def blend (a b l:ℤ):=∫ θ:CircleClock.Angle,
  (fourier b θ*fourier l θ)*conj (fourier a θ) ∂CircleClock.haar

theorem blend_exact (a b l:ℤ):
    blend a b l=if a=b+l then 1 else 0:=by
  have v:=orthonormal_iff_ite.mp (orthonormal_fourier (T:=2*π)) a (b+l)
  rw [ContinuousMap.inner_toLp AddCircle.haarAddCircle (fourier a) (fourier (b+l))] at v
  simp only [blend,←fourier_add]
  exact v

theorem conserve {A B:Finset (Signed n)} {l a:ℤ} {z:ℂ}
    (k:z≠0→winding l 0 A=winding l 0 B+a) (j j':ℤ):
    blend (winding l j A) (winding l j' B) a*z=if j=j' then z else 0:=by
  by_cases h:z=0
  · simp [h]
  have g:winding l j A=winding l j' B+a ↔ j=j':=by
    have b:=k h
    unfold winding at *
    constructor <;> intro <;> linarith
  simp only [blend_exact,g]
  split <;> simp

theorem pair_blocks (l j j':ℤ) (r:ℝ) (a b:fibres n) (c f:ℂ):
    let x:=Finsupp.single a c
    let y:=Finsupp.single b f
    let i:=winding l j a.1
    let k:=winding l j' b.1
    blend i k l*creation M e h r x y+
      blend i k (-l)*conj (creation M e h r y x)=
    if j=j' then offBlock M M.E.sub e h r x y else 0:=by
  intro x y i k
  have g:conj (creation M e h r y x)≠0→winding l 0 a.1=winding l 0 b.1+ -l:=by
    intro s
    have p:=selection M e h l r b a f c (fun t=>s (by rw [show creation M e h r y x=0 from t,map_zero]))
    linarith
  unfold i k
  rw [conserve (selection M e h l r a b c f) j j',conserve g j j']
  split
  · rfl
  exact add_zero _

end UV.WilsonForm.FlightVacuum
