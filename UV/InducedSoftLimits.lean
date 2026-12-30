import UV.InducedVertexSymbol

/-! Joint soft charge momenta and a photon-only soft limit are
different limits of the same continuous-momentum symbol. -/
noncomputable section
open Filter Real
open scoped RealInnerProductSpace Topology Matrix.Norms.Frobenius
namespace UV.SoftMass.Vertex

theorem orthogonal (q u : DiracMomentum) (h : ⟪q,u⟫=0) (k : DiracMomentum) (L : ℝ) :
    symbol L k q u = (attenuation L k q:ℂ) • diracSlash u := by
  have h0 : along q u = 0 := by simp [along,coeff,h]
  rw [symbol,current,across,h0,sub_zero,zero_add,diracSlash_real_smul]

theorem current_error (k q u : DiracMomentum) (L : ℝ) :
    ‖current L k q u-u‖ ≤ |attenuation L k q-1| * ‖u‖ := by
  have hp : ⟪along q u,across q u⟫=0 := by
    rw [along,real_inner_smul_left,projected,mul_zero]
  have he : along q u + across q u = u := by rw [across,add_sub_cancel]
  have hv : ‖across q u‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := norm_add_sq_real (along q u) (across q u)
    rw [he,hp] at h
    linarith [sq_nonneg ‖along q u‖]
  rw [show current L k q u-u = (attenuation L k q-1) • across q u by
    rw [current,sub_smul,one_smul,across]
    abel,
    norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

theorem joint_soft (u : DiracMomentum) (L : ℝ) :
    Tendsto (fun z : DiracMomentum × DiracMomentum => symbol L z.1 (z.2-z.1) u)
      (𝓝 (0,0)) (𝓝 (diracSlash u)) := by
  have h : Continuous diracSlash := by unfold diracSlash;fun_prop
  have g : Continuous (fun z : DiracMomentum × DiracMomentum =>
      |attenuation L z.1 (z.2-z.1)-1| * ‖u‖) := by
    unfold attenuation;fun_prop
  have b := g.tendsto (0,0)
  simp only [show |attenuation L 0 (0-0)-1| * ‖u‖ = 0 by simp [attenuation]] at b
  suffices he : Tendsto (fun z : DiracMomentum × DiracMomentum => current L z.1 (z.2-z.1) u)
      (𝓝 (0,0)) (𝓝 u) from (h.tendsto _).comp he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun z => current_error _ _ _ _)

theorem fixed_charge (k : DiracMomentum) (L : ℝ) :
    Tendsto (attenuation L k) (𝓝 0) (𝓝 (exp (-2*L*‖k‖))) := by
  have h : Continuous (attenuation L k) := by unfold attenuation;fun_prop
  convert h.tendsto 0 using 2
  rw [attenuation,add_zero]
  ring_nf

theorem soft_ray (k u : DiracMomentum) (L : ℝ) (q : SectorPlane.UnitVector DiracMomentum) :
    Tendsto (fun t : ℝ => symbol L k (t • q.val) u) (𝓝[>] 0)
      (𝓝 (diracSlash (along q.val u + exp (-2*L*‖k‖) • across q.val u))) := by
  have hc : Continuous diracSlash := by unfold diracSlash;fun_prop
  have ht : Tendsto (fun t : ℝ => t • q.val) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).smul_const q.val
  have h := (fixed_charge k L).comp ht
  refine ((hc.tendsto _).comp ((h.smul_const (across q.val u)).const_add (along q.val u))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have e : along (t • q.val) u = along q.val u := by
    simp only [along,coeff,norm_smul,q.property,mul_one,Real.norm_of_nonneg hp.le,one_pow,
      div_one,real_inner_smul_left,smul_smul]
    field_simp
  simp only [Function.comp_apply,symbol,current,across,e]

end UV.SoftMass.Vertex
