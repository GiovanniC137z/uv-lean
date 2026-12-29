import UV.OpticalEndpointFormCharged

/-! A criterion for adding an unbounded positive form. Each test needs a bounded column for one positive minorant that captures at least half its quadratic form. No uniform bound on the minorants is assumed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q p:D→D→ℂ}

structure Admissible (ι:D→ₗ[ℂ] X) (q:D→D→ℂ) : Prop extends Pairing q where
  nn:∀ x,0≤(q x x).re
  bound:∀ y,∃ d:ℝ,∀ x,(q x x).re≤6*(q (x-y) (x-y)).re+d*‖ι x‖

theorem triangle (a:Pairing q) (h:∀ x,0≤(q x x).re) (x y:D):
    (q x x).re≤2*(q (x-y) (x-y)).re+2*(q y y).re:=by
  have l:=h (x-y-y)
  rw [a.expand,a.expand,a.minus,Complex.sub_re] at l
  rw [a.expand]
  linarith

theorem exhaust (a:Pairing q) (h:∀ x,0≤(q x x).re)
    (k:∀ y,∃ b:D→D→ℂ,Pairing b ∧ (∀ x,0≤(b x x).re ∧ (b x x).re≤(q x x).re) ∧
      (q y y).re≤2*(b y y).re ∧ ∃ d:ℝ,∀ x,(b x y).re≤d*‖ι x‖):
    Admissible ι q:=by
  refine ⟨a,h,fun y=>?_⟩
  obtain ⟨b,u,v,e,d,t⟩:=k y
  refine ⟨8*d,fun x=>?_⟩
  have g:=(v (x-y)).2
  rw [u.expand] at g
  linarith only [g,(v x).1,e,t x,triangle a h x y]

theorem Admissible.extend (u:Admissible ι p) (v:Trial ι q):
    Trial ι (fun x y=>q x y+p x y):=by
  have w:Pairing q:=⟨v.swap,v.add,v.scale⟩
  have a:=w.plus u.toPairing
  refine ⟨v.faithful,v.total,a.swap,a.add,a.scale,fun x=>?_,?_⟩
  · rw [Complex.add_re]
    exact (v.lower x).trans (le_add_of_nonneg_right (u.nn x))
  obtain ⟨C,k⟩:=v.control
  refine ⟨max C 6,fun y=>?_⟩
  obtain ⟨d,h⟩:=k y
  obtain ⟨e,g⟩:=u.bound y
  refine ⟨d+e,fun x=>?_⟩
  have s:=mul_le_mul_of_nonneg_right (le_max_left C 6)
    ((sq_nonneg _).trans (v.lower (x-y)))
  have r:=mul_le_mul_of_nonneg_right (le_max_right C 6) (u.nn (x-y))
  simp only [Complex.add_re]
  linarith only [s,r,h x,g x]

end UV.WilsonForm.FlightVacuum
