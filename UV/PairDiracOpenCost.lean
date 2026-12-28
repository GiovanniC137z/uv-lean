import UV.PairDiracOpenChain
import UV.PairDiracExtract

/-! The bound is independent of every photon transfer, the external
momentum, and the size of the finite section. The source-independent
term is excluded, just as in a marked open graph. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι]

def twice (k : Momentum) (w : ℝ) :=
  2*((1+(w-‖k‖)^2)⁻¹+(1+(w- -‖k‖)^2)⁻¹)

theorem square_cover (k : Momentum) (w : ℝ) :
    envelope w k ^2≤ twice k w := by
  rw [envelope,twice,←ray_sq,←ray_sq]
  nlinarith [sq_nonneg (ray (w-‖k‖)-ray (w- -‖k‖))]

theorem cover_pair (k p : Momentum) (w : ℝ) :
    envelope w k * envelope w p≤twice k w+twice p w := by
  nlinarith [sq_nonneg (envelope w k-envelope w p),square_cover k w,square_cover p w,
    sq_nonneg (envelope w k),sq_nonneg (envelope w p)]

theorem cover_mass (k : Momentum) :
    Integrable (twice k) ∧ (∫ w,twice k w)=4*Real.pi := by
  let f := fun w : ℝ => (1+w^2)⁻¹
  have hi : Integrable f := Integrable.of_integral_ne_zero
    (integral_univ_inv_one_add_sq.trans_ne Real.pi_ne_zero)
  have h := (hi.comp_sub_right ‖k‖).add (hi.comp_sub_right (-‖k‖))
  refine ⟨h.const_mul _,?_⟩
  rw [twice_def,integral_const_mul,
    integral_add (hi.comp_sub_right _) (hi.comp_sub_right _),
    integral_sub_right_eq_self f,integral_sub_right_eq_self f]
  change 2*((∫ w : ℝ,(1+w^2)⁻¹)+(∫ w : ℝ,(1+w^2)⁻¹))=_
  rw [integral_univ_inv_one_add_sq]
  ring
where
  twice_def : twice k = fun w => 2*((1+(w-‖k‖)^2)⁻¹+(1+(w- -‖k‖)^2)⁻¹) := rfl

theorem chain_uniform {f : ℂ → ℂ} (hf : Frame f) {S : Finset ι} (hs : S≠∅) :
    ∃ C : ℝ,0≤C ∧ ∀ u : ι → Momentum,(∀ i,‖u i‖≤1) → ∀ q k s,
    (∫ w,‖lineTerm (.charged f hf) u q S k s w‖)≤C := by
  obtain ⟨A,hA⟩ := hf.2
  have hn := (norm_nonneg _).trans (hA _ (rim_mem 0 false))
  let B := chainCost (S.card-1)
  have hb : 0≤B := chain_cost_pos _
  refine ⟨A*(S.card*(8*Real.pi*B)),by positivity,fun u hu q k s => ?_⟩
  let g := fun i w => (twice k w+twice (k+q i) w)*B
  have hi (i : ι) : Integrable (g i) :=
    ((cover_mass k).1.add (cover_mass (k+q i)).1).mul_const _
  have ht := (integrable_finset_sum S (fun i _ => hi i)).const_mul A
  apply le_trans (integral_mono (term_int (.charged f hf) u q hs k s).norm ht ?_) ?_
  swap
  · rw [integral_const_mul,integral_finset_sum S (fun i _ => hi i)]
    have he (i) : (∫ w,g i w)=8*Real.pi*B := by
      unfold g
      rw [integral_mul_const,integral_add (cover_mass _).1 (cover_mass _).1,
        (cover_mass _).2,(cover_mass _).2]
      ring
    simp only [he,Finset.sum_const,nsmul_eq_mul,le_refl]
  intro w
  change ‖lineTerm (.charged f hf) u q S k s w‖ ≤ A * ∑ i∈S,g i w
  rw [lineTerm,norm_smul]
  apply (mul_le_mul_of_nonneg_right (hA _ (rim_mem w s)) (norm_nonneg _)).trans
  refine mul_le_mul_of_nonneg_left ((open_two hu q (w,s) hs k).trans
    (Finset.sum_le_sum ?_)) hn
  intro i _
  exact mul_le_mul_of_nonneg_right (cover_pair _ _ _) hb

end UV.PairPlane.Diagonal
