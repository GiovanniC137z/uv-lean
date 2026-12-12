import UV.WindingDiracAbsolute

/-! Expansion at a fixed finite number of perturbations of the free
four-dimensional heat evolution. Each perturbation is the full squared
coupled slash minus its free part. We work before integrating the ordered
times, so the common factor (-t)^r lies outside this identity. -/
noncomputable section
open Real MeasureTheory UV.MarkedRoot.OrderedAction UV.ExtendNativeHolonomy
open scoped Matrix.Norms.L2Operator ENNReal
namespace UV.ChargedWord

variable {n r : ℕ}

theorem route_start (q : Wave n) (v : Fin r → Block n) : route q v 0 = 0 := by
  simp [route]

theorem route_tail (q : Wave n) (v : Fin (r+1) → Block n) (i : Fin (r+1)) :
    route q v i.succ = transfer q (v 0) + route q (Fin.tail v) i := by
  rw [route, Fin.sum_univ_succ, route]
  simp [Fin.tail]

theorem spin_tail (u : Axes n) (q : Wave n) (v : Fin (r+1) → Block n) (k : OSFourSpace) :
    spin u q v k = symbol u q k (v 0) *
      spin u q (Fin.tail v) (k + transfer q (v 0)) := by
  rw [spin, List.ofFn_succ, List.prod_cons, spin]
  simp only [Fin.castSucc_zero, route_start, add_zero, ← Fin.succ_castSucc, route_tail, ← add_assoc]
  rfl

def kernel (u : Axes n) (q : Wave n) (v : Fin r → Block n)
    (a : Fin (r+1) → ℝ) (t : ℝ) (k : OSFourSpace) : DiracMatrix :=
  ((exp (-t * ∑ i, a i * ‖k + route q v i‖ ^ 2) : ℝ) : ℂ) • spin u q v k

theorem kernel_step (u : Axes n) (q : Wave n) (v : Fin (r+1) → Block n)
    (a : Fin (r+2) → ℝ) (t : ℝ) (k : OSFourSpace) :
    kernel u q v a t k =
      (↑(exp (-t * (a 0 * ‖k‖ ^ 2))) : ℂ) •
        (symbol u q k (v 0) * kernel u q (Fin.tail v) (Fin.tail a) t (k + transfer q (v 0))) := by
  rw [kernel, Fin.sum_univ_succ, route_start, add_zero, mul_add, exp_add, Complex.ofReal_mul,
    spin_tail, kernel, Matrix.mul_smul, smul_smul]
  simp only [route_tail, ← add_assoc]
  rfl

/-- Insert the entire difference of squares between free heat multipliers. -/
def evolve (u : Axes n) (q : Wave n) (z : Fin n → ℂ) (t : ℝ)
    (f : OSFourSpace → DiracMatrix) :
    (r : ℕ) → (Fin (r+1) → ℝ) → OSFourSpace → DiracMatrix
  | 0, a, k => (↑(exp (-t * (a 0 * ‖k‖ ^ 2))) : ℂ) • f k
  | r+1, a, k =>
    let g := evolve u q z t f r (Fin.tail a)
    (↑(exp (-t * (a 0 * ‖k‖ ^ 2))) : ℂ) •
      (coupled u q z (coupled u q z g) k - ((‖k‖ ^ 2 : ℝ) : ℂ) • g k)

def term (u : Axes n) (q : Wave n) (z : Fin n → ℂ) (t : ℝ)
    (f : OSFourSpace → DiracMatrix) (a : Fin (r+1) → ℝ) (k : OSFourSpace) (v : Fin r → Block n) :=
  (∏ i, weight z (v i)) • (kernel u q v a t k * f (k + route q v (Fin.last r)))

set_option maxHeartbeats 600000 in
theorem expansion (u : Axes n) (q : Wave n) (z : Fin n → ℂ) (t : ℝ)
    (f : OSFourSpace → DiracMatrix) (r : ℕ) (a : Fin (r+1) → ℝ) (k : OSFourSpace) :
    evolve u q z t f r a k = ∑ v, term u q z t f a k v := by
  induction r generalizing k with
  | zero =>
    rw [Fintype.sum_unique]
    simp [evolve, term, kernel, route, spin]
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r+1) => Block n)
    rw [evolve, ← e.sum_comp, Fintype.sum_prod_type]
    rw [coupled_square, add_sub_cancel_left, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change _ = term u q z t f a k (Fin.cons b v)
    rw [term, term, Fin.prod_univ_succ (f := fun i => weight z (Fin.cons (α := fun _ : Fin (r+1) => Block n) b v i)),
      kernel_step, ← Fin.succ_last, route_tail]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_assoc, add_assoc]
    congr 1
    ring

theorem trace_identification (u : Axes (n+1)) (x : Wave n) (f : Profiles (n+1))
    {v : Fin r → Block (n+1)} (hv : multilinear v)
    (a : Fin (r+1) → ℝ) (t : ℝ) (k : OSFourSpace) (F : OSFourSpace → DiracMatrix) :
    let q := momentumExteriorTransfers x
    term u q (fun i => f i (q i)) t F a k v =
      fields f q • (kernel u q v a t k * F k) := by
  dsimp only
  rw [term, source_factor hv, trace_closure hv, momentum_exterior_conserved, add_zero]
  rfl

theorem kernel_trace (u : Axes n) (q : Wave n) (v : Fin r → Block n)
    (a : Fin (r+1) → ℝ) (t : ℝ) (k : OSFourSpace) :
    (kernel u q v a t k).trace = heat u q v a t k := by
  rw [kernel, Matrix.trace_smul, smul_eq_mul, heat]

end UV.ChargedWord
