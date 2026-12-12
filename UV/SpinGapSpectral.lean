import UV.SpinGapProjection

/-! The unit resolvent produces a complete spectral representation.
The formula for the resolvent at arbitrary t > 0 follows by changing
the forcing in the unit variational problem. This supplies all limits
in the Euler definition of the heat for the given smooth core. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open scoped InnerProductSpace
namespace Potential

variable (p : Potential)

theorem projection_minimum {t : ℝ} (ht : 0 < t) (f g : RealRadialL2)
    (hfg : (p.proj g).fst - f = t • ((p.proj g).fst - g))
    {x : State} (hx : x ∈ p.graph) :
    objective t f (p.proj g) ≤ objective t f x := by
  let z := p.proj g
  let y := x-z
  have hy : y ∈ p.graph := p.graph.sub_mem hx (p.proj_mem g)
  have he : ⟪z.fst,y.fst⟫_ℝ + ⟪z.snd,y.snd⟫_ℝ = ⟪g,y.fst⟫_ℝ :=
    (WithLp.prod_inner_apply z y).symm.trans (p.proj_inner g hy)
  have hz : ⟪z.fst-f,y.fst⟫_ℝ = t * (⟪z.fst,y.fst⟫_ℝ-⟪g,y.fst⟫_ℝ) := by
    rw [show z.fst-f = t • (z.fst-g) from hfg,real_inner_smul_left,inner_sub_left]
  change objective t f z ≤ objective t f x
  rw [show x = z+y by unfold y;abel]
  unfold objective
  rw [WithLp.add_fst,WithLp.add_snd,add_sub_right_comm,
    norm_add_sq_real,norm_add_sq_real]
  linarith only [congrArg (t * ·) he,hz,sq_nonneg ‖y.fst‖,mul_nonneg ht.le (sq_nonneg ‖y.snd‖)]

theorem spectral_projection {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, p.resolvent (b i) = e i • b i) (he₀ : ∀ i, 0 < e i)
    (hrate : ∀ i, 0 ≤ (e i)⁻¹-1) {t : ℝ} (ht : 0 < t) (f : RealRadialL2) :
    let v := spectralResolvent b (fun i => (e i)⁻¹-1) hrate t f
    p.resolvent (v+t⁻¹ • (f-v)) = v := by
  intro v
  apply b.repr.injective
  apply lp.ext
  funext i
  change b.repr (p.resolvent _) i = b.repr v i
  rw [symmetric_real_basis_coeff _ p.resolvent_symmetric b e he]
  simp only [map_add,map_smul,map_sub,lp.coeFn_add,lp.coeFn_sub,lp.coeFn_smul,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hD : 0 < 1 + t * ((e i)⁻¹-1) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le (hrate i))
  have hi := he₀ i
  unfold v
  rw [spectralResolvent_repr,resolventCoefficient,max_eq_left ht.le]
  field_simp at hD
  rw [zero_mul] at hD
  field_simp
  ring

theorem spectral_friedrichs {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, p.resolvent (b i) = e i • b i) (he₀ : ∀ i, 0 < e i)
    (hrate : ∀ i, 0 ≤ (e i)⁻¹-1) :
    FriedrichsHeat p.V (spectralHeat b (fun i => (e i)⁻¹-1) hrate) := by
  let rate := fun i => (e i)⁻¹-1
  refine ⟨spectralResolvent b rate hrate,?_,fun _ ht f =>
    spectralHeat_euler_limit b rate hrate ht.le f⟩
  intro t ht f hf
  let F := regularRadial f hf
  let v := spectralResolvent b rate hrate t F
  let g := v+t⁻¹ • (F-v)
  have hg : (p.proj g).fst = v := p.spectral_projection b e he he₀ hrate ht F
  have hfg : (p.proj g).fst-F = t • ((p.proj g).fst-g) := by
    rw [hg,show v-g = -(t⁻¹ • (F-v)) by unfold g;abel,smul_neg,smul_inv_smul₀ ht.ne',neg_sub]
  obtain ⟨u,hu⟩ := p.approx (p.proj_mem g)
  have h₁ : Tendsto (fun n => (p.lift (u n)).fst) atTop (𝓝 (p.proj g).fst) :=
    first.continuous.continuousAt.tendsto.comp hu
  have h₂ : Tendsto (fun n => (p.lift (u n)).snd) atTop (𝓝 (p.proj g).snd) :=
    second.continuous.continuousAt.tendsto.comp hu
  have hlim : Tendsto (fun n => objective t F (p.lift (u n))) atTop
      (𝓝 (objective t F (p.proj g))) :=
    ((h₁.sub_const F).norm.pow 2).add ((h₂.norm.pow 2).const_mul t)
  rw [hg] at h₁
  refine ⟨u,h₁,?_⟩
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn
  intro w
  rw [←p.objective_lift _ f hf,←p.objective_lift _ f hf]
  exact hn.le.trans (add_le_add_right (p.projection_minimum ht F g hfg (p.lift_mem w)) _)

theorem heat_exists : ∃ H, FriedrichsHeat p.V H := by
  obtain ⟨ι,b,e,he,h⟩ := p.resolvent_basis
  have hrate (i) : 0 ≤ (e i)⁻¹-1 := sub_nonneg.mpr (one_le_inv₀ (h i).1 |>.mpr (h i).2)
  exact ⟨_,p.spectral_friedrichs b e he (fun i => (h i).1) hrate⟩

end Potential
end UV.SpinGap
