import UV.OpticalAngularVacuumGapChoice

/-! At zero character the new angular construction recovers the original conserved-sector Hamiltonian, including equality of domains. Every permitted realization of that optical form has the same evolution. -/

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

variable (j:ℤ) (s:M.E.detPower<2)

theorem fixed_fibre (r:ℝ) (x:Occupied n):
    (diagonalBlock M quartic j e n r x x).re=
    physicalDensity M 0 0 j r x+(Lowest.electro M e n r x x).re:=by
  have u:⟪embed _ x,embed _ x⟫.re=‖embed _ x‖^2:=
    (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  rw [diagonalBlock,base,Complex.add_re,level_diag,Complex.add_re,
    Complex.re_ofReal_mul,u,unit_weight,Finset.mul_sum]
  have g:Band.angular quartic j r=(j:ℝ)^2/r^8:=by
    rw [Band.angular,quartic]
    simp [←pow_mul]
  simp only [physicalDensity,frequency,winding,zero_mul,add_zero,zero_add,
    add_mul,Finset.sum_add_distrib,Lowest.electro,free,g]
  ring

abbrev fixedForm (t:ℝ):=shifted (Decay.entrance quartic n) (Decay.diag M quartic j e n)
  (quartic.potential (offBlock M s e h)) t

theorem fixed_cost (t:ℝ) (d:Closed (Decay.entrance quartic n) (fixedForm M e h j s t))
    (x:C (Occupied n)):
    ‖d.z x‖^2-t*‖Decay.entrance quartic n x‖^2=physicalCost M e h 0 0 j x:=by
  have u:=(diag_reg M quartic j e n).fibre
  have k:=regular_hop M e h
  have eq: (quartic.potential (diagonalBlock M quartic j e n) x x).re+
      (quartic.potential (offBlock M s e h) x x).re=
      ∫ r,r^4*physicalPotential M e h 0 0 j r (x.val r) ∂dr:=by
    rw [←subcritical M e h s,quartic.potential_re u,quartic.potential_re k,
      ←integral_add (quartic.potential_int u x) (quartic.potential_int k x)]
    refine integral_congr_ae (.of_forall fun r=>?_)
    dsimp only
    rw [←mul_add,fixed_fibre]
    rfl
  rw [physicalCost,←eq,Closed.square,fixedForm,shifted_re,Decay.diag,
    Chart.diagonal,Complex.add_re,quartic.kinetic_re]
  change _= (∫ r,quartic.f r*‖deriv (wave (embed _) x) r‖^2 ∂dr)+_
  ring

theorem fixed_action (t:ℝ) (d:Closed (Decay.entrance quartic n) (fixedForm M e h j s t))
    (p:Relative (Decay.entrance quartic n) (Decay.diag M quartic j e n)
      (quartic.potential (offBlock M s e h)) t):
    let c:=operatorBlock M e h 0 0 0 j (.inl s) (through_zero 0 j)
    let B:=shift M e h 0 (.inl s)
    (∀ x y,c.graph B x y ↔ d.graph t x y) ∧ (∀ T:ℝ,0≤T→evolve c B T=evolve d t T):=by
  intro c B
  have v:EqualEnergy c d B t:=fun x=>
    (physical_cost M e h 0 0 0 j (.inl s) (through_zero 0 j) x).trans (fixed_cost M e h j s t d x).symm
  have w:Trial (Decay.entrance quartic n) (fixedForm M e h j s t):=
    perturb (Lowest.diagonal_p M quartic j e n) p (quartic.potential_pair (hop_reg M e s h))
  exact ⟨same_graph c d B t v,fun _ a=>equal_transfer c d B t
    (block_trial M e h 0 0 0 j (.inl s) (through_zero 0 j)) w v a⟩

theorem fixed_realized:∃ t:ℝ,∃ d:Closed (Decay.entrance quartic n) (fixedForm M e h j s t),
    let c:=operatorBlock M e h 0 0 0 j (.inl s) (through_zero 0 j)
    let B:=shift M e h 0 (.inl s)
    d.Hamiltonian t ∧ (∀ x y,c.graph B x y ↔ d.graph t x y) ∧
    (∀ T:ℝ,0≤T→evolve c B T=evolve d t T):=by
  obtain ⟨t,p,d,a⟩:=Band.charged M s e h quartic j
  exact ⟨t,d,a,fixed_action M e h j s t d p⟩

end UV.WilsonForm.AngularVacuum
