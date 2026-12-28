import UV.ZeroKuboPhase

/-! Cauchy–Schwarz at a single link pays only the phase square. The two marked lines in the resolvent need no independence assumption. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {W : Type} {k : W → ℝ} {f : W → ℂ} {J : W → ℝ} 
    (hn : ∀ w,0≤k w) (hb : ∀ w,‖f w‖≤k w)

include hn hb
theorem difference_aux {g : W → ℂ} (hg : ∀ w,‖g w-1‖≤|J w|) (s : Finset W) :
    ‖(∑ w∈s,g w*f w) - (∑ w∈s,f w)‖^2 ≤ (∑ w∈s,k w)*(∑ w∈s,k w*J w^2) := by
  apply le_trans _ (Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r:=fun w => k w*|J w|) (fun w _ => hn w)
    (fun w _ => mul_nonneg (hn w) (sq_nonneg _))
    (fun w _ => by rw [mul_pow,sq_abs];ring))
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro w _
  rw [show g w*f w-f w=(g w-1)*f w by ring,norm_mul,mul_comm]
  exact mul_le_mul (hb w) (hg w) (norm_nonneg _) (hn w)

theorem combined_aux (J : W → ℝ) (s : Finset W) :
    ‖((∑ w∈s,unit (J w)*f w) - (∑ w∈s,f w))+
      ((∑ w∈s,unit (-J w)*f w) - (∑ w∈s,f w))‖ ≤ ∑ w∈s,k w*J w^2 := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro w _
  rw [show unit (J w)*f w-f w+(unit (-J w)*f w-f w)=
    f w*((unit (J w)-1)+(unit (-J w)-1)) by ring,norm_mul]
  exact mul_le_mul (hb w) (unit_second _) (norm_nonneg _) (hn w)

theorem winding_bounds {A B C : ℂ} (hk : Summable k) (hj : Summable (fun w => k w*J w^2))
    (ha : HasSum f A) (hp : HasSum (fun w => unit (J w)*f w) B)
    (hm : HasSum (fun w => unit (-J w)*f w) C) :
    let D := ∑' w,k w
    let L := ∑' w,k w*J w^2
    ‖B-A‖^2 ≤ D*L ∧ ‖C-A‖^2 ≤ D*L ∧ ‖(B-A)+(C-A)‖≤L := by
  intro D L
  have hu := Tendsto.mul hk.hasSum hj.hasSum
  have ht := Tendsto.sub hp ha
  have hs := Tendsto.sub hm ha
  exact ⟨le_of_tendsto_of_tendsto' (ht.norm.pow 2) hu
      (difference_aux (J:=J) hn hb (fun w => unit_lip (J w))),
    le_of_tendsto_of_tendsto' (hs.norm.pow 2) hu (difference_aux (J:=J) hn hb
      (fun w => (unit_lip (-J w)).trans_eq (abs_neg _))),
    le_of_tendsto_of_tendsto' (ht.add hs).norm hj.hasSum (combined_aux hn hb J)⟩

end UV.SlabPhoton.Periodic
