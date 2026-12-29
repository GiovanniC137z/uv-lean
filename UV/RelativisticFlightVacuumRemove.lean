import UV.RelativisticFlightVacuumOrbital

/-! Resolve an occupied configuration by the sign of the removed charge and by the residual configuration. For a fixed residual there is at most one removed orbital in any input basis vector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {n:ℕ}

abbrev Residual (n:ℕ):=Bool × Finset (Signed n)

def removal (s:Residual n) (a:fibres n) (i:Signed n):Prop:=
  i.species=s.1 ∧ i∉s.2 ∧ insert i s.2=a.1

theorem only_one {s:Residual n} {a:fibres n} {i j:Signed n}
    (h:removal s a i) (k:removal s a j):i=j:=by
  have w:i∈insert j s.2:=by rw [k.2.2,←h.2.2];exact Finset.mem_insert_self ..
  exact (Finset.mem_insert.mp w).resolve_right h.2.1

theorem same_input {s:Residual n} {a b:fibres n} {i j:Signed n}
    (h:removal s a i) (k:removal s b j) (w:(i.mode,a.2)=(j.mode,b.2)):a=b:=by
  obtain ⟨m,c⟩:=Prod.mk.inj w
  have t:i=j:=by
    have e:=h.1.trans k.1.symm
    cases i;cases j;congr
  exact Prod.ext (by rw [←h.2.2,←k.2.2,t]) c

variable {E:Type} [AddCommGroup E] [Module ℂ E]

def component (s:Residual n) (v:Probe n→E) (a:fibres n):E:=
  if h:∃ i,removal s a i then Occupation.sign h.choose s.2 • v (h.choose.mode,a.2) else 0

theorem take_component {s:Residual n} {a:fibres n} {i:Signed n}
    (h:removal s a i) (v:Probe n→E):
    component s v a=Occupation.sign i s.2 • v (i.mode,a.2):=by
  have g:∃ j,removal s a j:=⟨i,h⟩
  rw [component,dif_pos g,only_one g.choose_spec h]

def gather (s:Residual n) (v:Probe n→E):Occupied n→ₗ[ℂ] E:=
  Finsupp.linearCombination ℂ (component s v)

theorem gather_single (s:Residual n) (v:Probe n→E) (a:fibres n) (z:ℂ):
    gather s v (Finsupp.single a z)=z • component s v a:=Finsupp.linearCombination_single ..

def shadows (a:fibres n):Finset (Residual n):=a.1.image (fun i=>(i.species,a.1.erase i))

theorem no_component {s:Residual n} {a:fibres n} (h:s∉shadows a) (v:Probe n→E):
    component s v a=0:=by
  rw [component,dif_neg]
  rintro ⟨i,g⟩
  apply h
  refine Finset.mem_image.mpr ⟨i,by rw [←g.2.2];simp,Prod.ext g.1 ?_⟩
  exact show a.1.erase i=s.2 by rw [←g.2.2,Finset.erase_insert g.2.1]

end UV.WilsonForm.FlightVacuum
