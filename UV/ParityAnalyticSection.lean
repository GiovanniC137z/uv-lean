import UV.ParityAnalyticPlane

/-! Exact pair decomposition of the differentiated finite-section
heat trace. Once k and k+Q are retained, the summand is independent
of every other mode in the section. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator RealInnerProductSpace
open UV.SectorPlane Classical
variable (Q : ScalarMomentum) (u : UnitVector ScalarMomentum) (t : ℝ)

def seagull (k : ScalarMomentum) :=
  (Real.exp (-t*‖k‖^2)+Real.exp (-t*‖k+Q‖^2))*4
def separated (k : ScalarMomentum) (s : ℝ) :=
  portalHeatLeg t s Q k*(4*((2*⟪u.val,k⟫)^2+‖Q‖^2))
def pairHeat (k : ScalarMomentum) :=
  -t*seagull Q t k+t^2*∫ s in (0:ℝ)..1,separated Q u t k s

variable {K : Type} [Fintype K] [DecidableEq K] (p : K → ScalarMomentum)
local notation "U" => plane p Q u
local notation "V" => plane p (-Q) u
local notation "D" => slashGrid p
local notation "A" => thermalDiag (fun i => -t*‖p i‖^2)

theorem section_contact :
    spinTrace (cross U V*evolve A)=∑ i,∑ j,if p j=p i+Q then seagull Q t (p i) else 0 := by
  have he : evolve A=thermalDiag (fun i => Real.exp (-t*‖p i‖^2)) := by
    simpa only [one_smul,one_mul] using diagonal_flow (fun i => -t*‖p i‖^2) 1
  rw [he,contact_pair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [contact_value]
  split
  next h => rw [h,seagull]
  rw [mul_zero]

theorem section_ordered (hQ : ⟪u.val,Q⟫=0) (s : ℝ) :
    spinTrace (cross D V*along A A (cross D U) s)=
      ∑ i,∑ j,if p j=p i+Q then separated Q u t (p i) s else 0 := by
  rw [ordered_pair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [spin_value p Q u hQ]
  split
  next h =>
    rw [h,separated,portalHeatLeg]
    congr 2
    ring
  rw [mul_zero]

theorem section_jet (hQ : ⟪u.val,Q⟫=0) :
    response spinTrace D U V t=
      ∑ i,∑ j,if p j=p i+Q then pairHeat Q u t (p i) else 0 := by
  have hb := response_exact (spinTrace (K:=K)) spin_cyclic D U V t
  dsimp only at hb
  rw [hb,free_grid,section_contact,response_integrand]
  simp_rw [section_ordered Q u t p hQ]
  let f := fun i j s => if p j=p i+Q then separated Q u t (p i) s else 0
  have hc (i j : K) : Continuous (f i j) := by
    unfold f
    split
    · unfold separated portalHeatLeg;fun_prop
    exact continuous_const
  have he : (∫ s in (0:ℝ)..1,∑ i,∑ j,f i j s)=∑ i,∑ j,∫ s in (0:ℝ)..1,f i j s := by
    rw [intervalIntegral.integral_finset_sum (f:=fun i s => ∑ j,f i j s)
      (fun i _ => (continuous_finset_sum _ fun j _ => hc i j).intervalIntegrable ..)]
    exact Finset.sum_congr rfl fun i _ =>
      intervalIntegral.integral_finset_sum (fun j _ => (hc i j).intervalIntegrable ..)
  dsimp only [f] at he
  rw [he]
  simp only [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p j=p i+Q <;> simp [h,pairHeat]

end UV.ParityFinish
