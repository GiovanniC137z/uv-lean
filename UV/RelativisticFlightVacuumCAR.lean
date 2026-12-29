import UV.RelativisticFlightVacuumFourier

/-! Identification of the spatial removal fields with the original CAR annihilators on every finite occupation superposition. The photon index is retained in the matrix element. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder

theorem component_car {n:ℕ} {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v:Probe n→E} (h:Orthonormal ℂ v) (s:Residual n) (a:fibres n) (j:Probe n):
    ⟪v j,component s v a⟫=
      annihilator (species s.1 j.1) (atom a) (s.2,j.2):=by
  let i:=species s.1 j.1
  change _=annihilator i (atom a) (s.2,j.2)
  rw [annihilator_apply,←basis_pair,basis_delta]
  by_cases k:removal s a i ∧ j.2=a.2
  · have p:(toggle i s.2,j.2)=a:=Prod.ext (by
      rw [toggle,if_neg k.1.2.1];exact k.1.2.2) k.2
    rw [take_component k.1,inner_smul_right,orthonormal_iff_ite.mp h,if_neg k.1.2.1,if_pos p,
      if_pos (show j=(i.mode,a.2) from Prod.ext rfl k.2)]
  have z:⟪v j,component s v a⟫=0:=by
    unfold component
    split
    · rename_i w
      have c:j≠(w.choose.mode,a.2):=by
        intro f
        have b:i=w.choose:=by
          change species s.1 j.1=_
          rw [f,←w.choose_spec.1]
          rfl
        exact k ⟨b.symm ▸ w.choose_spec,congrArg Prod.snd f⟩
      rw [inner_smul_right,h.2 c,mul_zero]
    exact inner_zero_right _
  rw [z]
  by_cases b:i∈s.2
  · simp [b]
  have d:(toggle i s.2,j.2)≠a:=by
    intro e
    refine k ⟨⟨rfl,b,?_⟩,congrArg Prod.snd e⟩
    rw [←e,toggle,if_neg b]
  rw [if_neg d,mul_zero]

theorem gather_car {n:ℕ} {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v:Probe n→E} (h:Orthonormal ℂ v) (s:Residual n) (x:Occupied n) (j:Probe n):
    ⟪v j,gather s v x⟫=
      annihilator (species s.1 j.1) (embed _ x) (s.2,j.2):=by
  rw [←basis_pair]
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add x y a b=>simp only [map_add,inner_add_right,a,b]
  | single a c=>
    have k:embed _ (Finsupp.single a c)=c • atom a:=Finsupp.linearCombination_single ..
    rw [gather_single,k,map_smul,inner_smul_right,inner_smul_right,basis_pair,component_car h]

end UV.WilsonForm.FlightVacuum
