import UV.MovingGaussModes

/-! Resolve the charge square on every occupation sector into the ordered off-diagonal pairs and the self contraction. Coincident positions do not identify the slot indices. -/

noncomputable section
open Filter Set Real MeasureTheory UV.SectorPlane
open scoped Topology RealInnerProductSpace ComplexConjugate
namespace UV.MovingGauss
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ} {a d V q : ℝ} {δ : Fin 3 → ℝ}


def chargeSlot (s : ι → ℝ) (x : ι → Spatial) (p : Spatial) (i : ι) : ℂ :=
  (s i:ℂ) * phase (-⟪p,x i⟫)

def orderedPairs (s : ι → ℝ) (x : ι → Spatial) (p : Spatial) :=
  ∑ i,∑ j∈Finset.univ.erase i, (conj (chargeSlot s x p i)*chargeSlot s x p j).re

theorem charge_pairs (s : ι → ℝ) (x : ι → Spatial) (p : Spatial) :
    ‖chargeMode s x p‖^2 = orderedPairs s x p + ∑ i,(s i)^2 := by
  let v := chargeSlot s x p
  have H (i : ι) : (conj (v i)*v i).re=(s i)^2 := by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    simp [v,chargeSlot]
  change ‖∑ i,v i‖^2=_
  have he : ‖∑ i,v i‖^2 = (conj (∑ i,v i)*(∑ i,v i)).re := by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [he,map_sum,Finset.sum_mul,Complex.re_sum,orderedPairs,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Complex.re_sum,←H i]
  exact (Finset.sum_erase_add _ (fun j => (conj (v i)*v j).re) (Finset.mem_univ i)).symm

theorem numbered (hs : ∀ i,|s i|=1) (x : ι → Spatial) (p : Spatial) :
    ‖chargeMode s x p‖^2 = orderedPairs s x p + Fintype.card ι := by
  have h (i : ι) : (s i)^2=1 := by rw [←sq_abs,hs i,one_pow]
  simp [charge_pairs,h]

end UV.MovingGauss
