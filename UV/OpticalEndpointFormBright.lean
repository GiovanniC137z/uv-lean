import UV.OpticalEndpointFormConstantMode
import UV.OpticalEndpointFormBlocks

/-! The CAR sign of the constant particle-hole state depends on the auxiliary order. It has modulus one and cannot remove the vacuum transition. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}

def pairSet:Finset (Signed 1):={species false zeroMode,species true zeroMode}
def bright:fibres 1:=(pairSet,0)
theorem bright_ne:bright≠vac 1:=by
  intro h
  have k:=congrArg Prod.fst h
  simp [bright,vac,pairSet] at k

def orientation:=conj (Occupation.sign (species true zeroMode) ∅*
  Occupation.sign (species false zeroMode) {species true zeroMode})
theorem oriented:orientation≠0:=by
  have p:‖orientation‖=1:=by simp [orientation]
  exact norm_ne_zero_iff.mp (p.trans_ne one_ne_zero)

theorem pair_set_iff (i k:Mode 1):
    insert (species false i) {species true k}=pairSet↔i=zeroMode ∧ k=zeroMode:=by
  constructor
  · intro t
    have a:species false i∈pairSet:=t ▸ Finset.mem_insert_self ..
    have b:species true k∈pairSet:=t ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [pairSet,Finset.mem_insert,Finset.mem_singleton,species_disjoint,
      or_false,Ne.symm (species_disjoint _ _),false_or] at a b
    exact ⟨species_inj _ a,species_inj _ b⟩
  rintro ⟨rfl,rfl⟩;rfl

theorem constant_ann (i k:Mode 1):
    ⟪annihilator (species true k) (annihilator (species false i) (atom (pairSet,()))),
      atom (∅,())⟫=if i=zeroMode ∧ k=zeroMode then orientation else 0:=by
  rw [←inner_conj_symm,basis_pair,annihilator_apply,annihilator_apply]
  simp only [toggle,Finset.notMem_empty,if_false,Finset.insert_empty,
    Finset.mem_singleton,species_disjoint,←basis_pair (insert (species false i) {species true k},()),
    basis_delta,Prod.mk.injEq,and_true,pair_set_iff]
  by_cases h:i=zeroMode ∧ k=zeroMode
  · obtain ⟨rfl,rfl⟩:=h;simp [orientation]
  simp [h]

end Lowest

end UV.WilsonForm
