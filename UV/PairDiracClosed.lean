import UV.PairDiracSource

/-! Complete scalar-time weight including the four-dimensional
Jacobian. The full absolute density is integrated jointly. The
unrooted density occurs only under the charged integral at fixed t. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L m : ℝ}

def paid (d N : ℕ) (L m t : ℝ) : ℂ := cost d N L m t

theorem paid_int (d : ℕ) {N : ℕ} (hN : 2≤N) (hL : 0<L) (hm : 0<m) :
    Integrable (paid d N L m) dt := (cost_int d hN hL hm).ofReal

theorem paid_meas (d N : ℕ) (L m : ℝ) : Measurable (paid d N L m) := by
  have hw := W_measurable d L
  unfold paid cost
  fun_prop

def charged (d : ℕ) (L m : ℝ) (S : Finset ι) (x : Data ι) (t : ℝ) :=
  physicalCost d L m t S.card • (∫ k,chargeRow S x t k)

def realized (d : ℕ) (L m : ℝ) (S : Finset ι)
    (A : Data ι → ℝ × ℝ × Momentum → Spin) :=
  Uniform closedMeasure A ∧ ∀ x,
    Integrable (charged d L m S x) dt ∧
    (∫ t,charged d L m S x t ∂dt) =
      (∏ i∈S,lengthAt x i) • (∫ p,A x p ∂closedMeasure)

theorem closed_vertex (d : ℕ) (hL : 0<L) (hm : 0<m) (S : Finset ι) (hS : 2≤S.card) :
    ∃ A,realized d L m S A := by
  obtain ⟨B,hB,eB⟩ := closed_rows S
  let A := layer (paid d S.card L m) B
  have h : Uniform closedMeasure A :=
    layer_uniform hB (paid_meas _ _ _ _) (paid_int d hS hL hm)
  refine ⟨A,h,fun x => ?_⟩
  let r := ∏ i∈S,lengthAt x i
  have ha : Integrable (A x) (dt.prod circulation) := fiber_int h x
  have e : (fun t => r • (∫ p,A x (t,p) ∂circulation)) =ᵐ[dt] charged d L m S x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [A,layer,integral_smul,paid,real_spin,charged,(eB x t).2,r,smul_smul]
    rw [mul_comm (∏ i∈S,lengthAt x i),←mul_assoc (physicalCost _ _ _ _ _),
      cost_eq d L m ht]
  refine ⟨(ha.integral_prod_left.smul r).congr e,?_⟩
  rw [← integral_congr_ae e,integral_smul,←integral_prod _ ha]
  rfl

theorem closed_density (d : ℕ) (hL : 0<L) (hm : 0<m) (S : Finset ι) (hS : 2≤S.card) :
    ∃ A,realized d L m S A ∧ ∃ C : ℝ,0≤C ∧ ∀ x : Data ι,
      (∫ p,‖(∏ i∈S,lengthAt x i) • A x p‖ ∂closedMeasure) ≤
        C*(∏ i∈S,‖transfers x i‖) := by
  obtain ⟨A,hA⟩ := closed_vertex d hL hm S hS
  obtain ⟨C,hc,ha⟩ := hA.1.2.1
  refine ⟨A,hA,C,hc,fun x => ?_⟩
  simp only [norm_smul,integral_const_mul,norm_prod,transfer_length,Real.norm_eq_abs]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (ha x).2 (Finset.prod_nonneg fun i _ => abs_nonneg _)

end UV.PairPlane.Diagonal
