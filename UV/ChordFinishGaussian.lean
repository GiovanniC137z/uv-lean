import UV.ChordFinishPhase

/-! Translation differentiation of the Gaussian displacement integral,
with an explicit dominating function for shifts of norm at most one. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open Set Real MeasureTheory Filter UV.HeatLinkMarks UV.FurtherCurvatureShell UV.SectorPlane
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {I : Type} [TopologicalSpace I] {u : I → V}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {σ : ℝ} {f g : I → V → ℂ}

def amp (σ : ℝ) (f : I → V → ℂ) (i : I) (z : V) := (density σ z:ℂ)*f i z

theorem ampCont (hf : Poly f) (σ : ℝ) (i : I) : Continuous (amp σ f i) := by
  exact (show Continuous (fun z => (density σ z:ℂ)) by unfold density wilsonHeatWindow; fun_prop).mul
    (hf.1.comp (show Continuous (fun z : V => (i,z)) by fun_prop))

theorem envelope (hσ : 0<σ) (hf : Poly f) :
    ∃ M : V → ℝ, Integrable M ∧ ∀ i z w, ‖w‖ ≤ 1 → ‖amp σ f i (z+w)‖ ≤ M z := by
  obtain ⟨_,C,hC,p,h⟩ := hf
  let a := (4*σ^2)⁻¹
  have ha : 0<a := by unfold a; positivity
  let K := ((4*π*σ^2)^2)⁻¹
  have hk : 0<K := by unfold K; positivity
  let D := K*exp a*C*3^p
  have hi := (integrable_real_degree_gaussian (μ := (volume : Measure V)) (D := (p:ℝ))
    (show 0<a/2 by positivity) (by positivity)).const_mul D
  simp only [rpow_natCast] at hi
  refine ⟨_,hi,fun i z w hw => ?_⟩
  have e : -a*‖z+w‖^2 ≤ a+ -(a/2*‖z‖^2) := by
    have hs : ‖z‖ ≤ ‖z+w‖+1 := by
      simpa using (norm_sub_le (z+w) w).trans (add_le_add_left hw _)
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hs 2
    have hsq' : ‖z‖^2 - 2 ≤ 2 * ‖z+w‖^2 := by nlinarith [sq_nonneg (‖z+w‖-1)]
    nlinarith [mul_le_mul_of_nonneg_left hsq' ha.le]
  have b : (1+‖z+w‖)^p ≤ 3^p * (1+‖z‖^p) := by
    by_cases hz : ‖z‖≤1
    · exact (pow_le_pow_left₀ (by positivity) (show 1+‖z+w‖ ≤ 3 by linarith [norm_add_le z w]) p).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    · apply (pow_le_pow_left₀ (by positivity) (show 1+‖z+w‖ ≤ 3*‖z‖ by linarith [norm_add_le z w]) p).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [amp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (density_pos hσ _).le]
  change K*exp (-a*‖z+w‖^2)*‖f i (z+w)‖ ≤ D*((1+‖z‖^p)*exp (-(a/2*‖z‖^2)))
  have ee := exp_le_exp.mpr e
  rw [exp_add] at ee
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ee hk.le)
    ((h i _).trans (mul_le_mul_of_nonneg_left b hC)) (norm_nonneg _) (by positivity)).trans_eq
      (by unfold D; ring)

def transform (σ : ℝ) (f : I → V → ℂ) (i : I) (q : V) :=
  ∫ z, phase q z * amp σ f i z

theorem transform_bound (hσ : 0<σ) (hf : Poly f) :
    ∃ C : ℝ, 0≤C ∧ ∀ i q, ‖transform σ f i q‖ ≤ C := by
  obtain ⟨M,hM,h⟩ := envelope hσ hf
  refine ⟨max 0 (∫ z,M z),le_max_left ..,fun i q => le_trans ?_ (le_max_right ..)⟩
  apply norm_integral_le_of_norm_le hM
  exact ae_of_all _ fun z => by simpa [norm_mul,phase_norm] using h i z 0 (by simp)

omit [TopologicalSpace I] in
theorem weighted_along (hσ : 0<σ) (d : Along u f g) :
    Along u (amp σ f) (amp σ (fun i z =>
      (-(⟪z,u i⟫/(2*σ^2)):ℝ) * f i z + g i z)) := by
  intro i z s
  have cd : Differentiable ℝ (density σ) := fun x => ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(4*σ^2)⁻¹)).exp).const_mul (((4*π*σ^2)^2)⁻¹)).differentiableAt
  have dd := (cd _).hasFDerivAt.comp_hasDerivAt s (velocity z (u i) s)
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s dd).mul (d i z s)
  convert h using 1
  simp only [amp,Complex.ofRealCLM_apply,density_gradient hσ,Complex.ofReal_mul,Function.comp_apply]
  ring

theorem transfer (hσ : 0<σ) (hu : ∀ i, ‖u i‖≤1) (hf : Poly f) (hg : Poly g)
    (d : Along u (amp σ f) (amp σ g)) (i : I) (q : V) :
    ‖transform σ g i q‖ = |⟪u i,q⟫| * ‖transform σ f i q‖ := by
  let F := fun (s : ℝ) (z : V) => phase q z * amp σ f i (z+s • u i)
  let G := fun (s : ℝ) (z : V) => phase q z * amp σ g i (z+s • u i)
  have cp : Continuous (phase q) := by unfold phase; fun_prop
  have cf s : Continuous (F s) := cp.mul ((ampCont hf σ i).comp (by fun_prop))
  have cg s : Continuous (G s) := cp.mul ((ampCont hg σ i).comp (by fun_prop))
  obtain ⟨M,hM,b⟩ := envelope hσ hf
  obtain ⟨N,hN,c⟩ := envelope hσ hg
  have fi : Integrable (F 0) := hM.mono' (cf 0).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa [F,norm_mul,phase_norm] using b i z 0 (by simp))
  have dg := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (x₀:=0)
    (F:=F) (F':=G) (bound:=N) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall fun s => (cf s).aestronglyMeasurable) fi (cg 0).aestronglyMeasurable
    (ae_of_all _ fun z s hs => by
      rw [Metric.mem_ball,dist_zero_right] at hs
      simpa only [G,norm_mul,phase_norm,one_mul] using c i z (s • u i)
        (by rw [norm_smul]; exact mul_le_one₀ hs.le (norm_nonneg _) (hu i)))
    hN (ae_of_all _ fun z s _ => (d i z s).const_mul _)).2
  have eq s : (∫ z,F s z) = Complex.exp ((-s*⟪u i,q⟫:ℝ)*Complex.I) * transform σ f i q := by
    unfold transform
    rw [←integral_add_right_eq_self (fun z => phase q z * amp σ f i z) (s • u i),←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [F,phase,inner_add_left,real_inner_smul_left,←mul_assoc,←Complex.exp_add]
      congr 2; push_cast; ring
  have hd := (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).neg.mul_const ⟪u i,q⟫)).mul_const Complex.I).cexp).mul_const (transform σ f i q)
  simp_rw [eq] at dg
  have hv := dg.unique hd
  simpa [G,transform,Function.comp_def,norm_mul] using congrArg norm hv

end UV.RelativeSoft.Chord
