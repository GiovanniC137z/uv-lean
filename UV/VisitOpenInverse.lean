import UV.VisitExhaustion

/-! The joint inverse on the product of slots. A maximum norm is convenient
on this finite product; the input and output Hilbert norms are unchanged. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {X : Type*} {l : Filter X} {o : X} {r : ℝ} {w : Budget V}

variable [Fintype V] {A : Table H} {S : X → ∀ i, SectionSpace (H i)}

def joint (A : Table H) : (∀ i, H i) →L[ℂ] (∀ i, H i) :=
  ContinuousLinearMap.pi fun i => ∑ j, (A i j).comp (ContinuousLinearMap.proj j)

omit [∀ i, CompleteSpace (H i)] in
theorem joint_apply (A : Table H) (y : ∀ i,H i) (i : V) :
    joint A y i = ∑ j, A i j (y j) := by
  simp [joint,ContinuousLinearMap.sum_apply]

omit [∀ i, CompleteSpace (H i)] in
theorem Rows.joint_le (a : Rows A Finset.univ r) (nn : 0 ≤ r) : ‖joint A‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ nn ?_
  intro y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [joint_apply]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ j, ‖A i j‖ * ‖y‖ := Finset.sum_le_sum fun j _ => ((A i j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (norm_nonneg _))
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (a i) (norm_nonneg _)

/-- No division by a regularized determinant. -/
def green (A : Table H) := Ring.inverse (1 - joint A)

theorem green_right (small : ‖joint A‖ < 1) (u : ∀ i,H i) :
    green A u - joint A (green A u) = u :=
  congrArg (fun T : (∀ i,H i) →L[ℂ] (∀ i,H i) => T u)
    (Ring.mul_inverse_cancel (1 - joint A) (isUnit_one_sub_of_norm_lt_one (x:=joint A) small))

omit [∀ i, CompleteSpace (H i)] in
theorem residual_bound {r : ℝ} (small : r < 1) (h : ‖joint A‖ ≤ r) (y : ∀ i,H i) :
    ‖y‖ ≤ (1-r)⁻¹ * ‖y - joint A y‖ := by
  rw [le_inv_mul_iff₀ (sub_pos.mpr small)]
  have d := norm_sub_norm_le y (joint A y)
  have e := ((joint A).le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  linarith

theorem Ready.green_bound (a : Ready w A r) (nn : 0 ≤ r) :
    IsUnit (1 - joint A) ∧ (1 - joint A) * green A = 1 ∧ green A * (1 - joint A) = 1 ∧
      ‖green A‖ ≤ (1-r)⁻¹ := by
  have h := a.rows.joint_le nn
  have p := h.trans_lt a.small
  have unit : IsUnit (1 - joint A) := isUnit_one_sub_of_norm_lt_one (x:=joint A) p
  refine ⟨unit,Ring.mul_inverse_cancel _ unit,Ring.inverse_mul_cancel _ unit,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr a.small.le))
  intro u
  simpa only [green_right p] using residual_bound a.small h (green A u)

omit [∀ i, CompleteSpace (H i)] in
theorem Exhausts.joint (h : Exhausts l S) (A : Table H) (y : ∀ i,H i) :
    Tendsto (fun x => VisitCycle.joint (cut (S x) A) y) l (𝓝 (VisitCycle.joint A y)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [joint_apply]
  apply tendsto_finset_sum
  intro j _
  have t := (A i j).continuous.continuousAt.tendsto.comp (h j (y j))
  have d : Tendsto (fun x => (S x i).P (A i j ((S x j).P (y j)) - A i j (y j))) l (𝓝 0) := by
    apply squeeze_zero_norm (fun x => (S x i).space.norm_starProjection_apply_le _)
    simpa using (t.sub_const (A i j (y j))).norm
  simpa only [map_sub,sub_add_cancel,zero_add] using d.add (h i (A i j (y j)))

omit [∀ i, CompleteSpace (H i)] in
theorem cut_rows (a : Rows A Finset.univ r) (S : ∀ i, SectionSpace (H i)) :
    Rows (cut S A) Finset.univ r := family_rows a (fun _ : Unit => S) (some ())

/-- Strong convergence of the actual full inverse, also for moving sources. -/
theorem Ready.green_limit (a : Ready w A r) (nn : 0 ≤ r) (h : Exhausts l S)
    {u : X → ∀ i,H i} {u₀ : ∀ i,H i} (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun x => green (cut (S x) A) (u x)) l (𝓝 (green A u₀)) := by
  have p := (a.rows.joint_le nn).trans_lt a.small
  let z := green A u₀
  have t := hu.sub ((tendsto_const_nhds (x:=z)).sub (h.joint A z))
  rw [show z - joint A z = u₀ from green_right p u₀,sub_self] at t
  have f := t.norm.const_mul ((1-r)⁻¹)
  rw [norm_zero,mul_zero] at f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) f
  have g := (cut_rows a.rows (S x)).joint_le nn
  have c := residual_bound a.small g (green (cut (S x) A) (u x) - z)
  rw [map_sub,sub_sub_sub_comm,green_right (g.trans_lt a.small)] at c
  exact c

end UV.VisitCycle
