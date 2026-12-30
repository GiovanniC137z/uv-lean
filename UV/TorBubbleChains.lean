import UV.TorBubbleMesh

/-! At fixed routing the spin contraction has a fixed sign through the
entire depth average. Each bubble has two visits but all share L. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace UV.SoftMass.Torus
open EuclideanLattice

def routed (m e : ℝ) (i : Fin 4) (Q : DiracMomentum) (k : Index 4) (L : ℝ) :=
  term L m e i Q (gridPoint 1 k)
def rate (Q : DiracMomentum) (k : Index 4) :=
  2*(‖gridPoint 1 k‖+‖gridPoint 1 k+Q‖)
def chain {n : ℕ} (m e : ℝ) (i : Fin 4) (Q : DiracMomentum)
    (ks : Fin n → Index 4) (L : ℝ) :=
  ∏ j, routed m e i Q (ks j) L

theorem common_exponential {n : ℕ} (m e : ℝ) (i : Fin 4) (Q : DiracMomentum)
    (ks : Fin n → Index 4) (L : ℝ) :
    chain m e i Q ks L = chain m e i Q ks 0 * exp (-L*∑ j, rate Q (ks j)) := by
  rw [chain,chain,Finset.mul_sum,exp_sum,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _
  unfold routed term rate
  rw [show -2*(0:ℝ)=0 by ring,zero_mul,exp_zero,mul_one,show
    -L*(2*(‖gridPoint 1 (ks j)‖+‖gridPoint 1 (ks j)+Q‖)) =
    -2*L*(‖gridPoint 1 (ks j)‖+‖gridPoint 1 (ks j)+Q‖) by ring]
  ring

theorem chain_continuous {n : ℕ} (m e : ℝ) (i : Fin 4) (Q : DiracMomentum)
    (ks : Fin n → Index 4) : Continuous (chain m e i Q ks) := by
  rw [show chain m e i Q ks = _ from funext (common_exponential m e i Q ks)]
  exact continuous_const.mul (by fun_prop)

theorem product_sum {α : Type} {f : α → ℝ} (hf : Summable f) (n : ℕ) :
    HasSum (fun ks : Fin n → α => ∏ j, f (ks j)) ((∑' k,f k)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) => α)).hasSum_iff.mp
    have H := (summable_mul_of_summable_norm hf.norm ih.summable.norm).hasSum
    rw [←tsum_mul_tsum_of_summable_norm hf.norm ih.summable.norm,ih.tsum_eq] at H
    rw [pow_succ']
    exact H.congr_fun (fun k => by simp [Fin.consEquiv,Fin.prod_univ_succ])

theorem chain_sum {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (e : ℝ) (i : Fin 4)
    (Q : DiracMomentum) (n : ℕ) :
    HasSum (fun ks : Fin n → Index 4 => chain m e i Q ks L) ((bubble L m e i Q)^n) :=
  product_sum (bubble_sum hL hm e i Q) n

theorem abs_after_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} (m e : ℝ)
    (i : Fin 4) (Q : DiracMomentum) (ks : Fin n → Index 4) :
    ENNReal.ofReal |∫ L in Ioc (0:ℝ) 1, chain m e i Q ks L ∂μ| =
      ∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal |chain m e i Q ks L| ∂μ := by
  let f := fun L : ℝ => exp (-L*∑ j, rate Q (ks j))
  have hf : IntegrableOn f (Ioc 0 1) μ :=
    ((show Continuous f by unfold f;fun_prop).integrableOn_Icc (μ:=μ)).mono_set Ioc_subset_Icc_self
  have he : chain m e i Q ks = fun L => chain m e i Q ks 0 * f L :=
    funext (common_exponential m e i Q ks)
  rw [he,integral_const_mul,abs_mul,abs_of_nonneg (integral_nonneg
      (show ∀ L, 0 ≤ f L from fun L => (exp_pos _).le)),←integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hf.const_mul _)
      (.of_forall fun L => mul_nonneg (abs_nonneg _) (exp_pos _).le)]
  simp only [abs_mul,show ∀ L, |f L| = f L from fun L => abs_of_pos (exp_pos _)]
