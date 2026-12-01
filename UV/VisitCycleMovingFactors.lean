import UV.VisitCycleNuclearPivot

/-! A trace-class charged path with moving bounded insertions. Nuclear
costs tending to zero certify convergence in trace norm. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel UV.SectorPlane
open scoped ComplexInnerProductSpace Topology
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Push a rank-one representation through both bounded factors. -/
theorem sandwiched_rank_series (u v : I → H) (T : Op H)
    (h : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T) (L R : Op H) :
    HasSum (fun i => (innerSL ℂ (R.adjoint (u i))).smulRight (L (v i))) (L*T*R) := by
  have a := (h.mapL (ContinuousLinearMap.mul ℂ (Op H) L)).mapL ((ContinuousLinearMap.mul ℂ (Op H)).flip R)
  convert a using 1
  funext i
  ext x
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- Left and right factors may move with the same parameter. Only the
left factor and the adjoint of the right factor need converge strongly. -/
theorem moving_nuclear_sandwich {T : Op H} {K : ℝ} (nuc : NuclearCost I T K)
    {l : Filter J} (L R : J → Op H) (L₀ R₀ : Op H) (C : ℝ)
    (bd : ∀ j, ‖L j‖≤C ∧ ‖R j‖≤C)
    (left : ∀ x, Tendsto (fun j => L j x) l (𝓝 (L₀ x)))
    (right : ∀ x, Tendsto (fun j => (R j).adjoint x) l (𝓝 (R₀.adjoint x))) :
    ∃ c : J → ℝ, Tendsto c l (𝓝 0) ∧
      ∀ j, NuclearCost (I ⊕ I) (L j*T*R j-L₀*T*R₀) (c j) := by
  obtain ⟨u,v,sc,_,ser⟩ := nuc
  let a := fun j i => ‖(R j).adjoint (u i)‖*‖(L j-L₀) (v i)‖
  let b := fun j i => ‖(R j-R₀).adjoint (u i)‖*‖L₀ (v i)‖
  let D := (C+‖R₀‖)*(C+‖L₀‖)
  have cost (j i) : a j i ≤ D*(‖u i‖*‖v i‖) ∧ b j i ≤ D*(‖u i‖*‖v i‖) := by
    have c0 := (norm_nonneg (L j)).trans (bd j).1
    have aux (P Q : Op H) (hP : ‖P‖≤C+‖R₀‖) (hQ : ‖Q‖≤C+‖L₀‖) :
        ‖P.adjoint (u i)‖*‖Q (v i)‖ ≤ D*(‖u i‖*‖v i‖) := by
      have hp := P.adjoint.le_opNorm (u i)
      rw [ContinuousLinearMap.adjoint.norm_map] at hp
      apply (mul_le_mul (hp.trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
        ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq
      dsimp [D]; ring
    exact ⟨aux _ _ ((bd j).2.trans (le_add_of_nonneg_right (norm_nonneg _)))
      ((norm_sub_le ..).trans (add_le_add_right (bd j).1 _)),
      aux _ _ ((norm_sub_le ..).trans (add_le_add_right (bd j).2 _)) (le_add_of_nonneg_left c0)⟩
  have sa j := (sc.mul_left D).of_nonneg_of_le (fun i => show 0≤a j i from by dsimp [a]; positivity) (fun i => (cost j i).1)
  have sb j := (sc.mul_left D).of_nonneg_of_le (fun i => show 0≤b j i from by dsimp [b]; positivity) (fun i => (cost j i).2)
  have la i : Tendsto (fun j => a j i) l (𝓝 0) := by
    simpa [a] using (right (u i)).norm.mul (((left (v i)).sub_const (L₀ (v i))).norm)
  have lb i : Tendsto (fun j => b j i) l (𝓝 0) := by
    simpa [b] using (((right (u i)).sub_const (R₀.adjoint (u i))).norm).mul_const ‖L₀ (v i)‖
  have ca := tendsto_tsum_of_dominated_convergence (sc.mul_left D) la (.of_forall fun j i => by
    simpa [a,Real.norm_eq_abs,abs_of_nonneg] using (cost j i).1)
  have cb := tendsto_tsum_of_dominated_convergence (sc.mul_left D) lb (.of_forall fun j i => by
    simpa [b,Real.norm_eq_abs,abs_of_nonneg] using (cost j i).2)
  refine ⟨fun j => (∑' i,a j i)+(∑' i,b j i),by simpa using ca.add cb,?_⟩
  intro j
  let U := Sum.elim (fun i => (R j).adjoint (u i)) (fun i => (R j-R₀).adjoint (u i))
  let V := Sum.elim (fun i => (L j-L₀) (v i)) (fun i => L₀ (v i))
  have hcost := HasSum.sum (f := Sum.elim (a j) (b j)) (sa j).hasSum (sb j).hasSum
  have eqc (i : I⊕I) : ‖U i‖*‖V i‖=Sum.elim (a j) (b j) i := by cases i <;> rfl
  have csum : HasSum (fun i => ‖U i‖*‖V i‖) _ := (funext eqc) ▸ hcost
  refine ⟨U,V,csum.summable,csum.tsum_eq.le,?_⟩
  have s := HasSum.sum (f := fun i => (innerSL ℂ (U i)).smulRight (V i))
    (sandwiched_rank_series u v T ser (L j-L₀) (R j)) (sandwiched_rank_series u v T ser L₀ (R j-R₀))
  rw [sub_mul,sub_mul,mul_sub,sub_add_sub_cancel] at s
  exact s

end UV.VisitCycle
