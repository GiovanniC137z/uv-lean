import UV.HeatLinkSoftNovSewing
import UV.HeatLinkVacuumProduct
import UV.ContinueNormalPhotonEnvelope

/-! Uniform domination of a singular reciprocal Riemann sum on every fixed lattice shape. Only the central cell is omitted. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



theorem sample_tendsto (b : NormalReciprocalBasis) (x : V) :
    Tendsto (fun δ => sample b δ x) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨R,_,h⟩ := sample_displacement b
  have hlim : Tendsto (fun δ : ℝ => δ*R) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const R)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ using h δ hδ x

theorem mesh_radius (b : NormalReciprocalBasis) :
    ∃ C : ℝ, 0<C ∧ ∀ δ : ℝ, 0<δ → ∀ x, sample b δ x ≠ 0 → ‖x‖ ≤ C*‖sample b δ x‖ := by
  obtain ⟨R,hR,h⟩ := sample_displacement b
  obtain ⟨ρ,hρ,hg⟩ := normal_lattice_mode_gap b
  refine ⟨1+R/ρ,by positivity,fun δ hd x hx => ?_⟩
  let k : NormalReciprocalLattice b := ZSpan.floor b (δ⁻¹ • x)
  have hk : k ≠ 0 := by
    intro hk
    apply hx
    change δ • (k:V) = 0
    simp [hk]
  have bd : δ*ρ ≤ ‖sample b δ x‖ := by
    unfold sample
    rw [norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (hg _ hk) hd.le
  have hr : δ*R ≤ R/ρ * ‖sample b δ x‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
    linarith only [mul_le_mul_of_nonneg_left bd hR]
  have H := norm_sub_norm_le x (sample b δ x)
  rw [norm_sub_rev] at H
  linarith only [h δ hd x,H,hr]

theorem singular_majorant (b : NormalReciprocalBasis) (ha : 0<a) :
    ∃ W : V → ℝ, Integrable W ∧ ∀ δ, 0<δ → ∀ᵐ x ∂volume, photon a (sample b δ x) ≤ W x := by
  obtain ⟨C,hC,H⟩ := mesh_radius b
  refine ⟨fun x => C^2 * photon (a/C) x,
    (continuum_soft_edge_budgets (div_pos ha hC)).1.const_mul _,fun δ hd => ?_⟩
  filter_upwards [show ∀ᵐ x : V ∂volume, x≠0 by simp [ae_iff]] with x hx
  by_cases hy : sample b δ x = 0
  · rw [hy]
    simp only [photon,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero]
    positivity
  have h := H δ hd x hy
  have e : exp (-(2*a*‖sample b δ x‖)) ≤ exp (-(2*(a/C)*‖x‖)) := by
    apply exp_le_exp.mpr
    rw [neg_le_neg_iff]
    field_simp
    exact h
  have hx0 := norm_pos_iff.mpr hx
  have hy0 := norm_pos_iff.mpr hy
  unfold photon
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc (C^2),mul_left_comm (C^2),←mul_pow]
  exact mul_le_mul e (pow_le_pow_left₀ hx0.le h _) (sq_nonneg _) (exp_pos _).le

end UV.FixedShape
