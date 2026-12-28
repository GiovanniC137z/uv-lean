import UV.ZeroTwistBudget
import UV.ZeroTwistDecay

/-! The three-resolvent remainder can be paired with the raw
interaction at a cost bounded by a constant times σ⁻⁴. There is
no differentiability cost on the background in this estimate. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

include hs in
theorem trace_young (X Y : DiracMatrix) :
    σ^4 * ‖(X*Y).trace‖ ≤ σ^6 * chargeInclusiveSquare X + 16*‖Y‖^2 := by
  have hp := hs.1
  have hj (i j : Fin 4) :
      σ^4 * ‖X i j * Y j i‖ ≤ σ^6 * ‖X i j‖^2 + ‖Y‖^2 := by
    rw [norm_mul,show σ^4 * (‖X i j‖ * ‖Y j i‖) = σ^3 * ‖X i j‖ * (σ*‖Y j i‖) by ring]
    refine (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        (wilson_matrix_entry_le_opnorm Y j i)) (by positivity : 0 ≤ σ^3*‖X i j‖)).trans ?_
    nlinarith [sq_nonneg (σ^3 * ‖X i j‖ - ‖Y‖),sq_nonneg (σ^3 * ‖X i j‖),sq_nonneg ‖Y‖]
  have h : ‖(X*Y).trace‖ ≤ ∑ i, ∑ j, ‖X i j * Y j i‖ := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ σ^4)).trans ?_
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hj i j))).trans_eq ?_
  simp only [Finset.sum_add_distrib,chargeInclusiveSquare,←Complex.sq_norm,Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

def totalTail (m : ℝ) := ∑' k, ‖tail m (D.mom k) a‖^2

def errorTerm (m : ℝ) (k : TorusMode) :=
  (block D hs a e ha k k * tail m (D.mom k) a).trace

theorem residual_budget {m C : ℝ} (hm : 0 < m) (hy : Budget (block D hs a e ha) (C/σ^6)) :
    Summable (errorTerm D hs a e ha m) ∧
    ‖∑' k, errorTerm D hs a e ha m k‖ ≤ (C+16*totalTail D a m)/σ^4 := by
  let Y := block D hs a e ha
  let raw := energy Y
  let diagE := fun k : TorusMode => raw (k,k)
  let t := fun k => ‖tail m (D.mom k) a‖^2
  have hinj : Function.Injective (fun k : TorusMode => (k,k)) := fun _ _ h => (Prod.mk.inj h).1
  have ed : Summable diagE := hy.1.comp_injective hinj
  have hd : ∑' k,diagE k ≤ C/σ^6 :=
    (Summable.tsum_le_tsum_of_inj _ hinj (fun p _ => energy_nn Y p)
      (fun _ => le_rfl) ed hy.1).trans hy.2
  have ht : Summable t := tail_summable D a hm
  let g := fun k => (σ^6*diagE k+16*t k)/σ^4
  have sg : Summable g := ((ed.mul_left _).add (ht.mul_left _)).div_const _
  have hp := hs.1
  have bound (k) : ‖errorTerm D hs a e ha m k‖ ≤ g k := by
    apply (le_div_iff₀ (by positivity : 0 < σ^4)).mpr
    rw [mul_comm]
    exact trace_young hs (Y k k) _
  have sr := sg.of_norm_bounded bound
  refine ⟨sr,(norm_tsum_le_tsum_norm sr.norm).trans ((sr.norm.tsum_le_tsum bound sg).trans ?_)⟩
  unfold g
  rw [tsum_div_const,Summable.tsum_add (ed.mul_left _) (ht.mul_left _),tsum_mul_left,tsum_mul_left]
  exact div_le_div_of_nonneg_right (add_le_add
    ((mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ σ^6)).trans_eq
      (by field_simp)) le_rfl) (by positivity)

end UV.RelativeSpectrum.Twist