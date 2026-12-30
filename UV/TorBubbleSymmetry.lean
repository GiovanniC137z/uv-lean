import UV.TorBubbleTensor

/-! Reflection removes cross terms exactly on the lattice. Permutations
identify all three transverse diagonal entries at axial momentum. -/
noncomputable section
open Real Filter
namespace UV.SoftMass.Torus
open EuclideanLattice

def flip (i : Fin 4) : Equiv.Perm (Index 4) where
  toFun k a := if a=i then -k a else k a
  invFun k a := if a=i then -k a else k a
  left_inv k := by ext a;by_cases h : a=i <;> simp [h]
  right_inv k := by ext a;by_cases h : a=i <;> simp [h]

theorem flip_apply (i a : Fin 4) (k : Index 4) :
    gridPoint 1 (flip i k) a = if a=i then -gridPoint 1 k a else gridPoint 1 k a := by
  by_cases h : a=i <;> simp [gridPoint,flip,h]

theorem flip_norm (i : Fin 4) (k : Index 4) {Q : DiracMomentum} (hi : Q i = 0) :
    ‖gridPoint 1 (flip i k)+Q‖ = ‖gridPoint 1 k+Q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl ?_
  intro a _
  simp only [PiLp.add_apply,flip_apply]
  by_cases h : a=i
  · subst a
    simp [hi]
  simp [h]

theorem flip_tensor {i j : Fin 4} (h : i ≠ j) {Q : DiracMomentum} (hi : Q i=0)
    (k : Index 4) (L m e : ℝ) :
    tensor L m e Q (flip i k) i j = -tensor L m e Q k i j := by
  have n : ‖gridPoint 1 (flip i k)‖ = ‖gridPoint 1 k‖ :=
    by simpa using flip_norm i k (Q:=0) (by simp)
  simp only [tensor,spin,if_neg h,cross,flip_norm i k hi,n,PiLp.add_apply,flip_apply,
    if_true,if_neg h.symm,hi]
  ring

theorem off_sum {i j : Fin 4} (h : i ≠ j) {Q : DiracMomentum} (hi : Q i=0)
    {m L : ℝ} (hm : 0<m) (hL : 0<L) (e : ℝ) :
    HasSum (fun k => tensor L m e Q k i j) 0 := by
  have eq := (flip i).tsum_eq (fun k => tensor L m e Q k i j)
  simp_rw [flip_tensor h hi,tsum_neg] at eq
  simpa only [show (∑' k, tensor L m e Q k i j) = 0 by linarith] using
    (tensor_summable hm hL e Q i j).hasSum

def exchange (i j : Fin 4) : Equiv.Perm (Index 4) where
  toFun k a := k (Equiv.swap i j a)
  invFun k a := k (Equiv.swap i j a)
  left_inv k := by ext a;simp
  right_inv k := by ext a;simp

theorem exchange_apply (i j a : Fin 4) (k : Index 4) :
    gridPoint 1 (exchange i j k) a = gridPoint 1 k (Equiv.swap i j a) := rfl

theorem exchange_norm (i j : Fin 4) (k : Index 4) {Q : DiracMomentum}
    (hi : Q i=0) (hj : Q j=0) :
    ‖gridPoint 1 (exchange i j k)+Q‖ = ‖gridPoint 1 k+Q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  conv_rhs => rw [←Equiv.sum_comp (Equiv.swap i j)]
  refine Finset.sum_congr rfl ?_
  intro a _
  have h : Q (Equiv.swap i j a) = Q a := by
    by_cases h : a=i
    · subst a;rw [Equiv.swap_apply_left,hi,hj]
    by_cases l : a=j
    · subst a;rw [Equiv.swap_apply_right,hi,hj]
    rw [Equiv.swap_apply_of_ne_of_ne h l]
  simp only [PiLp.add_apply,exchange_apply,h]

theorem exchange_diagonal (i j : Fin 4) {Q : DiracMomentum}
    (hi : Q i=0) (hj : Q j=0) (k : Index 4) (L m e : ℝ) :
    term L m e i Q (gridPoint 1 (exchange i j k)) = term L m e j Q (gridPoint 1 k) := by
  have n : ‖gridPoint 1 (exchange i j k)‖ = ‖gridPoint 1 k‖ :=
    by simpa using exchange_norm i j k (Q:=0) (by simp) (by simp)
  have h (x : DiracMomentum) :
      inner ℝ x (x+Q) = (‖x‖^2+‖x+Q‖^2-‖Q‖^2)/2 := by
    rw [inner_add_right,real_inner_self_eq_norm_sq,norm_add_sq_real]
    ring
  simp only [term,pair,h,n,exchange_norm i j k hi hj,PiLp.add_apply,
    exchange_apply,hi,hj]
  rw [Equiv.swap_apply_left]

theorem transverse_scalar (i j : Fin 4) {Q : DiracMomentum}
    (hi : Q i=0) (hj : Q j=0) (L m e : ℝ) :
    bubble L m e i Q = bubble L m e j Q := by
  rw [bubble,←(exchange i j).tsum_eq]
  simp_rw [exchange_diagonal i j hi hj]
  rfl

end UV.SoftMass.Torus
