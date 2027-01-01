import UV.EditionNormalLoop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Strong UV limit for the square root of a positive normal resolvent.
Work directly on the dense domain. No normal eigenbasis, bounded
Hamiltonian or discrete spectrum is required. -/
noncomputable section
namespace UV.NormalLoop
open Filter Set ContinuousLinearMap UV.ExpandedHilbertSchmidt
open scoped Topology ComplexInnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E]

/-- G is M² + H⊥ on D. Only its values on D are used. The fields
record positivity and the two defining equations of the resolvent at
nonzero momentum, so a singular zero slot is harmless. -/
structure Normal (C : E → (H →L[ℂ] H)) where
  D : Set H
  dense : Dense D
  G : H → H
  positive : ∀ x ∈ D, 0 ≤ ⟪x,G x⟫.re
  ran : ∀ k, 0 < ‖k‖ → ∀ x, C k x ∈ D
  right : ∀ k, 0 < ‖k‖ → ∀ x, ‖k‖^2 • C k x + G (C k x) = x
  left : ∀ k, 0 < ‖k‖ → ∀ x ∈ D, C k (‖k‖^2 • x + G x) = x
  pos : ∀ k, 0 < ‖k‖ → (C k).IsPositive

omit [CompleteSpace H] in
private theorem nonneg_mul {u v : H} (h : 0 ≤ ⟪u,v⟫.re) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ⟪u,t • v⟫.re ∧ 0 ≤ ⟪t • u,v⟫.re := by
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) t v,RCLike.real_smul_eq_coe_smul (K:=ℂ) t u,
    inner_smul_real_right,inner_smul_real_left]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact ⟨mul_nonneg ht h,mul_nonneg ht h⟩

omit [CompleteSpace H] in
private theorem inc (u v : H) (h : 0 ≤ ⟪u,v⟫.re) : ‖u‖ ≤ ‖u+v‖ := by
  have e : ‖u+v‖^2 = ‖u‖^2 + 2*⟪u,v⟫.re + ‖v‖^2 := norm_add_sq (𝕜:=ℂ) _ _
  nlinarith [norm_nonneg (u+v),sq_nonneg ‖v‖]

variable {C : E → (H →L[ℂ] H)} (N : Normal C)
include N

theorem contraction {k : E} (hk : 0 < ‖k‖) (x : H) : ‖k‖^2 * ‖C k x‖ ≤ ‖x‖ := by
  have h := inc _ _ (nonneg_mul (N.positive _ (N.ran _ hk x)) (sq_nonneg ‖k‖)).2
  rwa [N.right k hk,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at h

theorem strong {α : Type*} {l : Filter α} {k : α → E} (hk : Tendsto (fun i => ‖k i‖) l atTop)
    (x : H) : Tendsto (fun i => ‖k i‖^2 • C (k i) x) l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,hy,hd⟩ := N.dense.exists_dist_lt x (by positivity : 0 < ε/3)
  rw [dist_eq_norm] at hd
  have ht := ((hk.eventually (eventually_gt_atTop 0)).and
    ((((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hk).inv_tendsto_atTop.mul_const
      ‖N.G y‖).eventually (gt_mem_nhds (by rw [zero_mul]; positivity : 0*‖N.G y‖ < ε/3))))
  filter_upwards [ht] with i hi
  obtain ⟨ha,hb⟩ := hi
  have b : ‖C (k i) (N.G y)‖ < ε/3 :=
    lt_of_le_of_lt ((le_inv_mul_iff₀ (by positivity : 0 < ‖k i‖^2)).mpr
      (contraction N ha _)) hb
  have h := N.left _ ha y hy
  rw [map_add,(C (k i)).map_smul_of_tower] at h
  rw [dist_eq_norm]
  calc
    _ = ‖‖k i‖^2 • C (k i) (x-y) - C (k i) (N.G y) - (x-y)‖ := by
      rw [map_sub,smul_sub, sub_sub (‖k i‖^2 • C (k i) x) (‖k i‖^2 • C (k i) y),h]
      abel_nf
    _ ≤ ‖‖k i‖^2 • C (k i) (x-y)‖ + ‖C (k i) (N.G y)‖ + ‖x-y‖ :=
      (norm_sub_le ..).trans (add_le_add_right (norm_sub_le ..) _)
    _ < ε := by
      rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
      linarith [contraction N ha (x-y)]

def root (C : E → (H →L[ℂ] H)) (k : E) : (H →L[ℂ] H) := ‖k‖ • CFC.sqrt (C k)

theorem root_bound {k : E} (hk : 0 < ‖k‖) : ‖root C k‖ ≤ 1 := by
  have h : ‖C k‖ ≤ (‖k‖^2)⁻¹ := by
    apply opNorm_le_bound _ (by positivity)
    intro x
    exact (le_inv_mul_iff₀ (by positivity)).mpr (contraction N hk x)
  have e : ‖root C k‖^2 ≤ 1 := by
    rw [root,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow,
      (positive_square_root _ (N.pos _ hk)).2.2]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (mul_inv_cancel₀ (by positivity))
  nlinarith

theorem root_strong {α : Type*} {l : Filter α} {k : α → E}
    (hk : Tendsto (fun i => ‖k i‖) l atTop) (x : H) :
    Tendsto (fun i => root C (k i) x) l (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_iff_norm_sub_tendsto_zero.mp (strong N hk x))
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  let A := CFC.sqrt (C (k i))
  have p : A.IsPositive := (nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg _)
  have e : A.comp A = C (k i) := by
    obtain ⟨h,t,_⟩ := positive_square_root _ (N.pos _ hi)
    rwa [h] at t
  have he : A (A x) = C (k i) x := congrArg (fun B : (H →L[ℂ] H) => B x) e
  let y := ‖k i‖ • A x - x
  have h := inc _ _ (nonneg_mul (p.re_inner_nonneg_right y) (norm_nonneg (k i))).1
  change ‖y‖ ≤ ‖‖k i‖^2 • C (k i) x - x‖
  convert h using 2
  unfold y
  rw [map_sub,A.map_smul_of_tower,he,smul_sub,smul_smul,sq]
  abel

end UV.NormalLoop
