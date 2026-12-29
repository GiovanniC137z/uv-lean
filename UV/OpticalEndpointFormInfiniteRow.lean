import UV.OpticalEndpointFormBesselRow

/-! The infinite Hilbert–Schmidt pairing converges absolutely on the particle number form domain. Neither finite support of the state nor trace-class rows are required. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
variable {I K Γ:Type} [LinearOrder K]

variable {p h:I→K} (ih:Function.Injective h) (x y:Fock K Γ)
  (c:Summable fun i=>‖annihilator (p i) x‖^2)
include ih c

theorem finite_matrix (F:Finset (I×I)):
    (∑ z∈F,‖⟪annihilator (h z.2) (annihilator (p z.1) x),y⟫‖^2)≤
      (∑' i,‖annihilator (p i) x‖^2)*‖y‖^2:=by
  classical
  let A:=F.image Prod.fst
  let B:=F.image Prod.snd
  have s:F⊆A ×ˢ B:=fun z hz=>Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hz,Finset.mem_image_of_mem _ hz⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg s (fun _ _ _=>sq_nonneg _)).trans ?_
  rw [Finset.sum_product]
  refine le_trans (Finset.sum_le_sum fun i _=>matrix_row ih B (annihilator (p i) x) y) ?_
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (c.sum_le_tsum A (fun _ _=>sq_nonneg _)) (sq_nonneg _)

theorem infinite_pair (f:I×I→ℂ) (d:Summable fun z=>‖f z‖^2):
    let a:=fun z:I×I=>f z*⟪annihilator (h z.2) (annihilator (p z.1) x),y⟫
    Summable (fun z=>‖a z‖) ∧ ‖∑' z,a z‖≤
      √(∑' i,‖annihilator (p i) x‖^2)*√(∑' z,‖f z‖^2)*‖y‖:=by
  intro a
  let g:=fun z:I×I=>⟪annihilator (h z.2) (annihilator (p z.1) x),y⟫
  have u:0≤∑' i,‖annihilator (p i) x‖^2:=tsum_nonneg fun _=>sq_nonneg _
  have z (F:Finset (I×I)):(∑ i∈F,‖a i‖)≤
      √(∑' i,‖annihilator (p i) x‖^2)*√(∑' i,‖f i‖^2)*‖y‖:=by
    simp only [a,norm_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt F (fun i=>‖f i‖) (fun i=>‖g i‖)).trans ?_
    have t:=mul_le_mul (Real.sqrt_le_sqrt (d.sum_le_tsum F (fun _ _=>sq_nonneg _)))
      (Real.sqrt_le_sqrt (finite_matrix ih x y c F)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul u,Real.sqrt_sq (norm_nonneg _),mul_left_comm,←mul_assoc] at t
    exact t
  have l:=summable_of_sum_le (fun _=>norm_nonneg _) z
  exact ⟨l,(norm_tsum_le_tsum_norm l).trans (l.tsum_le_of_sum_le z)⟩

end Lowest

end UV.WilsonForm
