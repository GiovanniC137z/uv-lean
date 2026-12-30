import UV.PairPlaneMixedObserve

/-! Each independently subtracted label contributes exactly one sign if frozen. This derives the switched coefficient from the single coupled operator. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def remove (n : ℕ) : Finset (Fin n) ≃ Split n where
  toFun S i := decide (i ∉ S)
  invFun y := Finset.univ.filter fun i => y i = false
  left_inv S := by ext; simp
  right_inv y := by funext i; cases h : y i <;> simp [h]

theorem power_sign (S : Finset (Fin n)) : (parity (remove n S) : ℂ) = (-1 : ℂ)^S.card := by
  have h (i) : sign (remove n S i) = if i ∈ S then (-1:ℝ) else 1 := by
    by_cases hi : i ∈ S <;> simp [sign,remove,hi]
  unfold parity
  simp_rw [h]
  rw [Finset.prod_ite_mem Finset.univ S (fun _ => (-1:ℝ))]
  simp

def relative (a : Axes n) (q : Wave n) : Modes n :=
  modes a q - modes a 0

theorem patch_toggle (a : Axes n) (q : Wave n) (S : Finset (Fin n)) :
    patch (modes a q) (modes a 0) S = modes a (toggle q (remove n S)) := by
  ext1 i
  by_cases h : i ∈ S <;> simp [modes,patch,toggle,remove,h]

theorem relative_readout (a : Axes n) (q : Wave n) (u : Fin (j+1) → ℝ) (k : Momentum) :
    readout k (top (relative a q) u) =
      ∑ y : Split n, (parity y : ℂ) *
        MvPolynomial.coeff (order n) (series a (toggle q y) 1 u k (fun _ => 1)) := by
  have he : relative a q = diff (modes a q) (modes a 0) Finset.univ := by
    ext1 i; simp [relative,diff]
  rw [he,diff_formula,Finset.powerset_univ,map_sum,← (remove n).sum_comp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul,patch_toggle,readout_modes,smul_eq_mul,power_sign]

end UV.PairPlane.Rooted
