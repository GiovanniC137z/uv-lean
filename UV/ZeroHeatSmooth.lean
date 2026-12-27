import UV.ZeroHeatEndpoint
import UV.ZeroHeatJets
import UV.WilsonChargeTaylorBound

/-! Smooth electric-charge dependence on an arbitrary positive-width
real Wilson family. Each nth derivative estimate has degree n in the
background bound, including the degree-zero sample-independent term. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge
open scoped ComplexInnerProductSpace ContDiff
namespace UV.BoundedHop

theorem iterated_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → ℝ → V) (h : ∀ n e, HasDerivAt (f n) (f (n+1) e) e) :
    ContDiff ℝ ∞ (f 0) ∧ ∀ n, iteratedDeriv n (f 0) = f n := by
  have he (n : ℕ) : iteratedDeriv n (f 0) = f n := by
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun e => (h n e).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv ?_,he⟩
  intro n _
  rw [he]
  exact fun e => (h n e).differentiableAt

variable (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0 < σ) (F : Field)

def jetOp (n : ℕ) (e : ℝ) := SlabKernel.operator (spinVolume b) (kernel b hs F n e)

theorem op_derivative (n : ℕ) (e : ℝ) :
    HasDerivAt (jetOp b hs F n) (jetOp b hs F (n+1) e) e :=
  differentiate (SlabKernel.operator (spinVolume b)) _ (operator_bound (spinVolume b))
    (op_difference (spinVolume b)) (kernel b hs F n) (kernel b hs F (n+1) e) e
    (3 * F.M^(n+2) * cost b hs (n+2))
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg F.hm _)) (cost_nonneg ..))
    (fun a x y => entry_error b hs F n e a x.1 y.1 x.2 y.2)

theorem op_bound (n : ℕ) (e : ℝ) :
    ‖jetOp b hs F n e‖ ≤ (cost b hs n * opCost (spinVolume b)) * F.M^n := by
  exact (operator_bound (spinVolume b) (kernel b hs F n e)).trans_eq
    (by simp only [kernel]; ring)

theorem op_zero (e : ℝ) : jetOp b hs F 0 e = fullHop b hs e F.ha := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [SlabKernel.operator_coe (spinVolume b) (kernel b hs F 0 e) f,
    SlabKernel.operator_coe (spinVolume b) (fullKernel b hs e F.ha) f] with x hx hy
  rw [jetOp,hx,fullHop,hy]
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (· * f y)
    (entry_zero b hs F e x.1 y.1 x.2 y.2))

theorem hopping_smooth :
    ContDiff ℝ ∞ (fun e => fullHop b hs e F.ha) ∧
      ∀ n, iteratedDeriv n (fun e => fullHop b hs e F.ha) = jetOp b hs F n := by
  rw [← show jetOp b hs F 0 = (fun e => fullHop b hs e F.ha) from funext (op_zero b hs F)]
  exact iterated_family (jetOp b hs F) (op_derivative b hs F)

variable {I : Type} [Countable I] (d : HilbertBasis I ℂ (SpinSpace b)) (m : ℝ)

def jetTable (n : ℕ) (e : ℝ) : TraceKernel I :=
  (0,(m:ℂ)⁻¹ • table (spinVolume b) d (kernel b hs F n e))

theorem table_derivative (n : ℕ) (e : ℝ) :
    HasDerivAt (jetTable b hs F d m n) (jetTable b hs F d m (n+1) e) e := by
  have ht := differentiate (table (spinVolume b) d) ((spinVolume b).real Set.univ)
    (fun K => table_bound (spinVolume b) d K)
    (table_difference (spinVolume b) d) (kernel b hs F n) (kernel b hs F (n+1) e) e
    (3 * F.M^(n+2) * cost b hs (n+2))
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg F.hm _)) (cost_nonneg ..))
    (fun a x y => entry_error b hs F n e a x.1 y.1 x.2 y.2)
  exact (hasDerivAt_const e (0:ℂ)).prodMk (ht.const_smul (m:ℂ)⁻¹)

def tableCost (n : ℕ) := ‖(m:ℂ)⁻¹‖ * cost b hs n * (spinVolume b).real Set.univ

theorem table_jet_bound (n : ℕ) (e : ℝ) :
    ‖jetTable b hs F d m n e‖ ≤ tableCost b hs m n * F.M^n := by
  rw [jetTable,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul]
  exact (mul_le_mul_of_nonneg_left (table_bound (spinVolume b) d (kernel b hs F n e))
    (norm_nonneg _)).trans_eq (by simp only [kernel,tableCost]; ring)

theorem table_smooth :
    ContDiff ℝ ∞ (jetTable b hs F d m 0) ∧
    ∀ n, iteratedDeriv n (jetTable b hs F d m 0) = jetTable b hs F d m n :=
  iterated_family _ (table_derivative b hs F d m)

omit [Countable I] in
theorem table_read (e : ℝ) (i j : I) :
    matrixEntry (jetTable b hs F d m 0 e).2 i j =
      ⟪d i, (m:ℂ)⁻¹ • fullHop b hs e F.ha (d j)⟫ := by
  rw [inner_smul_right,← op_zero b hs F]
  rfl

end UV.BoundedHop