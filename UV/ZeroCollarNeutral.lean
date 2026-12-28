import UV.ZeroCollarCharged
import UV.ExpandedNeutralRadialConstruction

/-! The neutral channel has a quadratic tip estimate. This removes the apparent endpoint singularity of the second derivative for each mode. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ExpandedNeutralRadial UV.ExpandedNormalWord

theorem neutral_solution {e : ℝ} (he : 0<e) {f : RealRadialL2} (hf : ‖f‖=1)
    (hef : neutralGreenOperator f=e • f) :
    Nonempty (Solution 0 e⁻¹ f) := by
  let u := neutralEigenmode e f
  let g := fun r => neutralGreenGradient u r/e
  have h := neutralEigenmode_continuous e f
  obtain ⟨hl,hr⟩ := neutralEigenmode_dirichlet e f
  obtain ⟨B,hB,hb⟩ := neutralEigenmode_quadratic_bound
  let A := B*(e⁻¹)^2
  have hA : 0≤A := mul_nonneg hB (sq_nonneg _)
  refine regularize (u:=u) (g:=g) h hl hr (neutralEigenmode_coe he.ne' f hef) ?_ ?_
    (C:=(2+e⁻¹)*A) (by positivity) ?_
  · intro r ha
    apply ((neutralGreen_solves u h ha).1.div_const e).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with y hy
    exact neutralEigenmode_green he.ne' f hef hy
  · intro r ha
    have h₁ := (neutralGreen_solves u h ha).2.div_const e
    simp only [wall,zero_div,add_zero]
    convert h₁ using 1
    have hu : u r=neutralGreenApplied u r/e := neutralEigenmode_green he.ne' f hef ha
    rw [eq_div_iff he.ne'] at hu
    rw [←hu]
    change (2/r^2-e⁻¹)*u r=(2/r^2*(u r*e)-u r)/e
    field_simp
  intro r ha
  have hp := ha.1
  have ht : r^2≤1 := by nlinarith [ha.2]
  simp only [wall,zero_div,add_zero,abs_mul]
  have hm : |2/r^2-e⁻¹|≤2/r^2+e⁻¹ := by
    simpa only [abs_of_pos (show 0<(2:ℝ)/r^2 by positivity),abs_of_pos (inv_pos.mpr he)]
      using abs_sub (2/r^2) e⁻¹
  calc
    _ ≤ (2/r^2+e⁻¹)*(A*r^2) := mul_le_mul hm (hb e f he hf hef r ha)
      (abs_nonneg _) (by positivity)
    _ = (2+e⁻¹*r^2)*A := by field_simp
    _ ≤ (2+e⁻¹)*A := mul_le_mul_of_nonneg_right (by gcongr;exact mul_le_of_le_one_right
      (inv_pos.mpr he).le ht) hA

theorem neutral_tower {ι : Type} (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (hp : ∀ i,0<e i) (he : ∀ i,neutralGreenOperator (b i)=e i • b i) :
    ∃ B : Tower 0,∃ j : ι ≃ B.index,
      (∀ i,B.rate (j i)=(e i)⁻¹) ∧ ∀ i,B.basis (j i)=b i := by
  exact ⟨⟨ι,b,fun i => (e i)⁻¹,fun i => inv_pos.mpr (hp i),
    fun i => (neutral_solution (hp i) (b.orthonormal.norm_eq_one i) (he i)).some⟩,
    Equiv.refl ι,fun _ => rfl,fun _ => rfl⟩

theorem tower_nonempty {x : ℝ} (hx : 0≤x) : Nonempty (Tower x) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    obtain ⟨ι,b,e,hp,he,_⟩ := neutralOperator_eigenbasis
    exact ⟨(neutral_tower b e hp he).choose⟩
  have hc : 0<Real.sqrt x/3 := by positivity
  obtain ⟨ι,b,e,he⟩ := greenOperator_eigenbasis hc
  have hE : (3*(Real.sqrt x/3))^2=x := by rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ)≠0),Real.sq_sqrt hx]
  rw [←hE]
  exact ⟨(charged_tower hc b e he).choose⟩

end UV.QuarticTrace