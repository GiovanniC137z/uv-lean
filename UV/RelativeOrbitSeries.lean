import UV.RelativeOrbit

/-! The two finite determinants take different perturbations: spatial
contacts are absent from the onsite determinant. Both take the same
scalar readout. The independent coefficients of contacts can later
be specialized to any finite polynomial of external fields. -/
noncomputable section
open Matrix MeasureTheory Finset Filter
open scoped Matrix.Norms.L2Operator Topology
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} [Fintype ι] (q : ι → P) (F G : ι → P → B) (S : Finset P)

theorem word_power (x : P) (n : ℕ) :
    (∑ i, edge q F S x i)^n =
    ∑ u : Fin n → ι, path q F S x (List.ofFn u) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [pow_succ',ih,←(Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp,Fintype.sum_prod_type,
      sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    simp [path,Fin.consEquiv,List.ofFn_succ]

def symbolCut (m g σ : ℝ) (x : P) := flatten S (diagOp S (symbol m g σ) x)
def perturb (x : P) := flatten S (∑ i, edge q F S x i)
def insert (m g σ : ℝ) (i : ι) (x : P) := R m g σ x * F i x

theorem power_trace {m : ℝ} (hm : 0<m) (g σ : ℝ) (x : P) (n : ℕ) :
    ((Ring.inverse (symbolCut S m g σ x) * perturb q F S x)^n).trace =
    ∑ u : Fin n → ι, (flatten S (path q (insert F m g σ) S x (List.ofFn u))).trace := by
  unfold symbolCut perturb
  rw [(inverse S hm g σ x).2,←map_mul,Finset.mul_sum]
  simp_rw [left q F]
  rw [←map_pow,word_power,map_sum,Matrix.trace_sum]
  rfl

def coeff (m g σ : ℝ) (n : ℕ) (x : P) :=
  ((Ring.inverse (symbolCut S m g σ x) * perturb q F S x)^n).trace -
  ((Ring.inverse (symbolCut S m 0 σ x) * perturb q G S x)^n).trace

def quotient (m g σ : ℝ) (x : P) (z : ℂ) :=
  let D := symbolCut S m g σ x
  let D₀ := symbolCut S m 0 σ x
  ((D + z • perturb q F S x).det / D.det) / ((D₀ + z • perturb q G S x).det / D₀.det)

private theorem factor {κ : Type} [Fintype κ] [DecidableEq κ] (D V : Matrix κ κ ℂ)
    (hu : IsUnit D) (z : ℂ) :
    (D+z • V).det / D.det = (1-(-z) • (Ring.inverse D*V)).det := by
  have h : D * (Ring.inverse D*V) = V := by rw [←mul_assoc,Ring.mul_inverse_cancel _ hu,one_mul]
  have hd : D.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp hu)
  rw [show D+z • V = D*(1-(-z) • (Ring.inverse D*V)) by
    rw [mul_sub,mul_one,mul_smul_comm,h,neg_smul,sub_neg_eq_add],Matrix.det_mul]
  field_simp

theorem relative_series (U V' : ℂ → ι → P → B)
    (hu : ∀ i y, Continuous (fun z => U z i y)) (hv : ∀ i y, Continuous (fun z => V' z i y))
    {m : ℝ} (hm : 0<m) (g σ : ℝ) (x : P) :
    ∀ᶠ z : ℂ in 𝓝 0,
      let c := fun n : ℕ => (-z)^(n+1)*coeff q (U z) (V' z) S m g σ (n+1) x/(n+1)
      Summable (fun n => ‖c n‖) ∧ quotient q (U z) (V' z) S m g σ x z = Complex.exp (-(∑' n,c n)) := by
  let D := symbolCut S m g σ x
  let E := symbolCut S m 0 σ x
  have hc (Y : ℂ → ι → P → B) (hy : ∀ i y, Continuous (fun z => Y z i y)) :
      Continuous (fun z => perturb q (Y z) S x) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun z => (∑ i, edge q (Y z) S x i) a.1 b.1 a.2 b.2)
    simp only [Matrix.sum_apply]
    apply continuous_finset_sum
    intro i _
    by_cases h : (a.1:P)+q i = b.1
    · simp only [edge,Matrix.of_apply,if_pos h]
      exact (continuous_apply b.2).comp ((continuous_apply a.2).comp (hy i _))
    · simp [edge,h]
      exact continuous_const
  have small (A : Matrix (S × Fin 2) (S × Fin 2) ℂ) (Y : ℂ → ι → P → B)
      (hy : ∀ i y, Continuous (fun z => Y z i y)) :
      ∀ᶠ z : ℂ in 𝓝 0, ‖(-z) • (Ring.inverse A * perturb q (Y z) S x)‖ < 1 := by
    have ht := (continuous_neg.smul (continuous_const (y:=Ring.inverse A) |>.mul (hc Y hy))).norm
    exact ht.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [small D U hu,small E V' hv] with z ha hb
  let V := perturb q (U z) S x
  let W := perturb q (V' z) S x
  let A := Ring.inverse D * V
  let H := Ring.inverse E * W
  have hD : IsUnit D := (inverse S hm _ _ _).1
  have hE : IsUnit E := (inverse S hm _ _ _).1
  change ‖(-z) • A‖ < 1 at ha
  change ‖(-z) • H‖ < 1 at hb
  intro c
  let t := fun K : Matrix (S × Fin 2) (S × Fin 2) ℂ =>
    fun n : ℕ => (((-z) • K)^(n+1)).trace/(n+1)
  have hs (K : Matrix (S × Fin 2) (S × Fin 2) ℂ) (hk : ‖(-z) • K‖ < 1) :
      Summable (fun n => ‖t K n‖) := by
    let M := (-z) • K
    rcases isEmpty_or_nonempty (S × Fin 2) with h | h
    · simpa [t,Matrix.trace] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
    let τ := (Matrix.traceLinearMap (S × Fin 2) ℂ ℂ).toContinuousLinearMap
    apply ((summable_geometric_of_lt_one (norm_nonneg M) hk).mul_left (‖τ‖*‖M‖)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro n
    unfold t
    rw [norm_div]
    have ho : (1:ℝ) ≤ ‖(n:ℂ)+1‖ := by
      rw [←Nat.cast_one (R := ℂ),←Nat.cast_add,Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 n
    apply (div_le_self (norm_nonneg _) ho).trans
    apply (τ.le_opNorm (M^(n+1))).trans
    apply (mul_le_mul_of_nonneg_left (norm_pow_le M (n+1)) (norm_nonneg τ)).trans_eq
    rw [pow_succ]
    ring
  have he (n : ℕ) : c n = t A n - t H n := by
    simp only [c,coeff,t,A,H,V,W,D,E,smul_pow,Matrix.trace_smul,smul_eq_mul,mul_sub,sub_div]
  constructor
  · exact ((hs A ha).add (hs H hb)).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => (he n) ▸ norm_sub_le _ _
  · change ((D+z • V).det / D.det) / ((E+z • W).det / E.det) = _
    rw [factor D V hD,factor E W hE,twoBand_contractive_det_series _ ha,
      twoBand_contractive_det_series _ hb,←Complex.exp_sub]
    simp_rw [he]
    rw [Summable.tsum_sub (hs A ha).of_norm (hs H hb).of_norm]
    apply congrArg Complex.exp
    abel
end UV.SectorPlane.RelativeOrbit
