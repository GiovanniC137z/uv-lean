import UV.VisitPivotLimit

/-! Solving a contraction pivot with no dimension or nontriviality assumption. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {X H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {l : Filter X} {o : X}

variable {A : X → Op H} {T : Op H} {r : ℝ}

/-- Inverse of the actual Schur pivot I − T, used only on the unit chart. -/
def solve (T : Op H) := Ring.inverse (1 - T)

theorem solve_left (h : ‖T‖ < 1) (u : H) : solve T (u - T u) = u :=
  congrArg (fun F : Op H => F u) (Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one h))

theorem solve_right (h : ‖T‖ < 1) (u : H) : solve T u - T (solve T u) = u :=
  congrArg (fun F : Op H => F u) (Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one h))

theorem solve_bound (small : r < 1) (h : ‖T‖ ≤ r) : ‖solve T‖ ≤ (1-r)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr small.le))
  intro u
  have d := norm_sub_norm_le (solve T u) (T (solve T u))
  rw [solve_right (h.trans_lt small)] at d
  have e := (T.le_opNorm (solve T u)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [le_inv_mul_iff₀ (by linarith : 0 < 1-r)]
  linarith

private theorem solve_tendsto (small : r < 1) (h : ∀ x, ‖A x‖ ≤ r)
    (a : StrongPair l o A) (u : X → H) (hu : Tendsto u l (𝓝 (u o))) :
    Tendsto (fun x => solve (A x) (u x)) l (𝓝 (solve (A o) (u o))) := by
  let y := solve (A o) (u o)
  have err := hu.sub ((tendsto_const_nhds (x:=y)).sub (a.left (fun _ => y) tendsto_const_nhds))
  rw [show y - A o y = u o from solve_right ((h o).trans_lt small) _ ,sub_self] at err
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := err.norm.const_mul ((1-r)⁻¹)
  rw [norm_zero,mul_zero] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) t
  have v := (solve (A x)).le_opNorm (u x - (y - A x y))
  rw [map_sub,solve_left ((h x).trans_lt small)] at v
  exact v.trans (mul_le_mul_of_nonneg_right (solve_bound small (h x)) (norm_nonneg _))

theorem solve_adjoint (h : ‖T‖ < 1) : (solve T).adjoint = solve T.adjoint := by
  have h' : ‖T.adjoint‖ < 1 := by simpa using h
  have eq : (solve T).adjoint * (1 - T.adjoint) = 1 := by
    have e := congrArg ContinuousLinearMap.adjoint
      (show (1-T).comp (solve T) = 1 from Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one h))
    have one : (1:Op H).adjoint = 1 := ContinuousLinearMap.adjoint_id
    simpa only [ContinuousLinearMap.adjoint_comp,map_sub,one] using e
  ext u
  have a := congrArg (fun F : Op H => F (solve T.adjoint u)) eq
  change (solve T).adjoint (solve T.adjoint u - T.adjoint (solve T.adjoint u)) = _ at a
  rw [solve_right h'] at a
  exact a

theorem StrongPair.solve (a : StrongPair l o A) (small : r < 1) (h : ∀ x, ‖A x‖ ≤ r) :
    StrongPair l o (fun x => VisitCycle.solve (A x)) := by
  refine ⟨solve_tendsto small h a,fun v hv => ?_⟩
  have adj : StrongPair l o (fun x => (A x).adjoint) := by
    refine ⟨a.right,?_⟩
    simpa only [ContinuousLinearMap.adjoint_adjoint] using a.left
  simp_rw [show ∀ x, (VisitCycle.solve (A x)).adjoint = VisitCycle.solve (A x).adjoint from
    fun x => solve_adjoint ((h x).trans_lt small)]
  exact solve_tendsto small (fun x => by simpa using h x) adj v hv

end UV.VisitCycle
