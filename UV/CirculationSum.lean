import UV.CirculationForest
import UV.RectangularCauchyBinet

/-! Select labelled edges before collapsing parallel edges in the support
graph. The number of edges in a candidate tree is fixed to one less
than the number of vertices, even in the presence of loops. -/
noncomputable section
open Matrix
open scoped Matrix
namespace UV.Circulation
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

def selection (s t : E → Option (Fin n)) (T : RoutingRowSet E (Fin n)) :=
  let e := fun i => (routingRowEnum T i).val
  groundedSupportGraph (s ∘ e) (t ∘ e)

def trees (s t : E → Option (Fin n)) : Finset (RoutingRowSet E (Fin n)) := by
  classical
  exact Finset.univ.filter fun T => (selection s t T).IsTree

theorem incidence_sum (s t : E → Option (Fin n)) (w : E → ℝ) (hw : ∀ i,0<w i) :
    (weightedRoutingGram (groundedNetworkIncidence s t) (fun i => (w i)⁻¹)).det /
      (diagonal (fun i => (w i)⁻¹)).det =
      ∑ T ∈ trees s t, ∏ i ∈ T.1ᶜ,w i := by
  classical
  rw [weightedRoutingGram_cauchy_binet,Finset.sum_div,trees,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  let e := fun i => (routingRowEnum T i).val
  let A := groundedNetworkIncidence (s ∘ e) (t ∘ e)
  change A.det^2 * _ / _ = _
  by_cases h : (selection s t T).IsTree
  · have hh : (Aᵀ).det^2=1 := tree_minor _ _ h
    rw [det_transpose] at hh
    rw [hh,one_mul,if_pos h,det_diagonal,←Finset.prod_mul_prod_compl T.val,
      Finset.prod_inv_distrib,Finset.prod_inv_distrib]
    have a : (∏ i ∈ T.val, w i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hw i).ne'
    have b : (∏ i ∈ T.valᶜ, w i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hw i).ne'
    field_simp
  · have z : A.det=0 := by
      by_contra hn
      apply h
      exact (grounded_incidence_injective_iff_tree _ _ (by simp)).mp
        (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)))
    rw [if_neg h,z]
    simp

end UV.Circulation
