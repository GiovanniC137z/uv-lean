import UV.HeatLinkWardInsertionSum
import UV.ContinueWilsonTraceClosure

/-! The rooted continuum inverse-resolvent word has one ordinary marked
kernel and may have atomic or continuous tail steps. Angular Fourier
inversion fixes the four-dimensional charged-loop normalization. -/

noncomputable section
open Filter MeasureTheory Real Set UV.SectorPlane
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatLinkMarks

local instance instMeasurableSpaceHeatLinkContinuumFourierReturn : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkContinuumFourierReturn : BorelSpace DiracMatrix := ⟨rfl⟩

private def weightedStep (μ : Measure OSFourSpace) (f : OSFourSpace → ℂ)
    (p : OSFourSpace) := ∫ x, thinPlaneWave p x * f x ∂μ

private theorem wave_add_position (p x y : OSFourSpace) :
    thinPlaneWave p (x+y) = thinPlaneWave p x * thinPlaneWave p y := by
  simp [thinPlaneWave,inner_add_right,mul_add,Complex.exp_add]

private theorem wave_sum {J : Type*} [Fintype J] (p : OSFourSpace) (d : J → OSFourSpace) :
    thinPlaneWave p (∑ j, d j) = ∏ j, thinPlaneWave p (d j) := by
  classical
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simp [thinPlaneWave]
  | insert j s hj ih => simp only [Finset.sum_insert hj,Finset.prod_insert hj,wave_add_position,ih]

private theorem shifted_return {f : OSFourSpace → ℂ} (hc : Continuous f) (hi : Integrable f)
    (ht : Integrable (wilsonAngularTransform f)) (b S : OSFourSpace) :
    (((2*π)^4)⁻¹ : ℝ) • (∫ p, wilsonAngularTransform f (p+b) * thinPlaneWave p S) =
      thinPlaneWave b (-S) * f (-S) := by
  have H (p : OSFourSpace) : wilsonAngularTransform f (p+b) * thinPlaneWave p S =
      thinPlaneWave b (-S) * (thinPlaneWave (p+b) S * wilsonAngularTransform f (p+b)) := by
    have h := wilson_wave_add b p S
    rw [←h]
    have hp : thinPlaneWave b (-S)*thinPlaneWave b S = 1 := by
      rw [←wave_add_position,neg_add_cancel]
      simp [thinPlaneWave]
    linear_combination -(thinPlaneWave p S * wilsonAngularTransform f (p+b))*hp
  simp_rw [H]
  rw [integral_const_mul,(measurePreserving_add_right volume b).integral_comp
    (Homeomorph.addRight b).measurableEmbedding (fun p => thinPlaneWave p S * wilsonAngularTransform f p),
    ←mul_smul_comm]
  exact congrArg (thinPlaneWave b (-S) * ·) (by simpa only [neg_neg] using wilson_angular_inversion hc hi ht (-S))

/-- Continuous marked anchor with a Lebesgue-integrable Fourier transform;
independent step measures on the remaining links allow literal identity atoms. -/
private theorem entry_return {J : Type*} [Fintype J] (μ : J → Measure OSFourSpace) [∀j, SigmaFinite (μ j)]
    (f : OSFourSpace → ℂ) (g : J → OSFourSpace → ℂ) (b : OSFourSpace) (q : J → OSFourSpace)
    (fc : Continuous f) (fi : Integrable f) (ft : Integrable (wilsonAngularTransform f))
    (gm : ∀j, Measurable (g j)) (gi : ∀j, Integrable (g j) (μ j)) :
    (((2*π)^4)⁻¹ : ℝ) • (∫ p, wilsonAngularTransform f (p+b) * ∏ j,weightedStep (μ j) (g j) (p+q j)) =
        ∫ d, (thinPlaneWave b (-∑ j,d j) * f (-∑ j,d j)) *
          ∏ j, thinPlaneWave (q j) (d j) * g j (d j) ∂Measure.pi μ := by
  let ν := Measure.pi μ
  let H := fun p => wilsonAngularTransform f (p+b)
  let G := fun (d : J → OSFourSpace) => ∏ j,thinPlaneWave (q j) (d j) * g j (d j)
  let W := fun (p : OSFourSpace) (d : J→OSFourSpace) => thinPlaneWave p (∑ j,d j)
  have hw (s : OSFourSpace) : Continuous (thinPlaneWave s) := by unfold thinPlaneWave; fun_prop
  have mg (j) : Measurable (fun z => thinPlaneWave (q j) z*g j z) := (hw _).measurable.mul (gm j)
  have hg : Integrable G ν := Integrable.fintype_prod (f := fun j z => thinPlaneWave (q j) z*g j z)
    fun j => (gi j).norm.mono' (mg j).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [norm_mul,wilson_wave_norm,one_mul])
  have hc : Continuous (Function.uncurry W) := by unfold W Function.uncurry thinPlaneWave; fun_prop
  have hH : Integrable H := ft.comp_add_right b
  have mH : Measurable H := by
    let U := fun x : OSFourSpace × OSFourSpace => thinPlaneWave (x.1+b) x.2*f x.2
    have u : Continuous U := by unfold U thinPlaneWave; fun_prop
    exact u.stronglyMeasurable.integral_prod_right'.measurable
  have mG : Measurable G := Finset.measurable_prod _ fun j _ => (mg j).comp (measurable_pi_apply j)
  have hi : Integrable (fun z : OSFourSpace × (J → OSFourSpace) => H z.1 * W z.1 z.2 * G z.2) (volume.prod ν) :=
    (hH.norm.mul_prod hg.norm).mono' (((mH.comp measurable_fst).mul hc.measurable).mul
      (mG.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun z => by
        simp only [W,norm_mul,wilson_wave_norm,mul_one,le_refl])
  have hT (p : OSFourSpace) : (∏ j, weightedStep (μ j) (g j) (p+q j)) = ∫ d,W p d*G d ∂ν := by
    simp only [W,G,wave_sum,←Finset.prod_mul_distrib]
    rw [integral_fintype_prod_eq_prod (fun j x => thinPlaneWave p x * (thinPlaneWave (q j) x * g j x))]
    apply Finset.prod_congr rfl
    intro j _
    unfold weightedStep
    congr 1
    funext x
    rw [←wilson_wave_add]
    ring
  simp_rw [hT,←integral_const_mul]
  change _ • (∫ p, ∫ d, H p*(W p d*G d) ∂ν) = _
  simp_rw [←mul_assoc]
  rw [integral_integral_swap hi,←integral_smul]
  apply integral_congr_ae <| ae_of_all _ fun d => ?_
  dsimp only
  rw [integral_mul_const, ←smul_mul_assoc]
  exact congrArg (·*G d) (shifted_return fc fi ft b (∑ j,d j))

/-- Angular Fourier symbol of a matrix-valued displacement kernel, including
measures with an identity atom at zero. -/
def continuumStepSymbol (μ : Measure OSFourSpace) (K : OSFourSpace → DiracMatrix)
    (p : OSFourSpace) := ∫ z, thinPlaneWave p z • K z ∂μ

private def entry (i j : Fin 4) := (Matrix.entryLinearMap ℂ ℂ i j : DiracMatrix →ₗ[ℂ] ℂ).toContinuousLinearMap

private theorem entry_symbol {μ : Measure OSFourSpace} {K : OSFourSpace → DiracMatrix}
    (hm : Measurable K) (hi : Integrable K μ) (i j : Fin 4) (p : OSFourSpace) :
    continuumStepSymbol μ K p i j = weightedStep μ (fun x => K x i j) p := by
  let h := fun z => thinPlaneWave p z • K z
  have hI : Integrable h μ := hi.norm.mono'
    (((show Continuous (thinPlaneWave p) by unfold thinPlaneWave; fun_prop).measurable.smul hm).aestronglyMeasurable)
    (ae_of_all _ fun z => by simp [h,norm_smul,wilson_wave_norm])
  exact ((entry i j).integral_comp_comm hI).symm

/-- The matrix trace of a complete continuum polygon equals the integral of
its rooted position-space convolution. Tail kernels can carry different
measures; the distinguished marked closing step carries Lebesgue measure. -/
theorem continuum_rooted_spin_return {n : ℕ} (A : OSFourSpace → DiracMatrix) (K : Fin n → OSFourSpace → DiracMatrix)
    (μ : Fin n → Measure OSFourSpace) [∀ i, SigmaFinite (μ i)]
    (ac : Continuous A) (ai : Integrable A) (atf : Integrable (continuumStepSymbol volume A))
    (km : ∀ i, Measurable (K i))
    (ki : ∀ i, Integrable (K i) (μ i)) (b : OSFourSpace) (q : Fin n → OSFourSpace) :
    (((2*π)^4)⁻¹ : ℝ) • (∫ p, (continuumStepSymbol volume A (p+b) *
      normalOrderedWord (fun i => continuumStepSymbol (μ i) (K i) (p+q i))).trace) =
      ∫ d, thinPlaneWave b (-(∑ j,d j)) * (∏ j,thinPlaneWave (q j) (d j)) *
        (A (-(∑ j,d j)) * normalOrderedWord (fun i => K i (d i))).trace ∂Measure.pi μ := by
  classical
  let E := fun (i : Fin 4) (s : Fin n → Fin 4) (j : Fin (n+1)) =>
    entry (Fin.cons (α := fun _ => Fin 4) i s j) (Fin.snoc (α := fun _ => Fin 4) s i j)
  let a := fun i s => (E i s 0) ∘ A
  let k := fun i s (j : Fin n) => (E i s j.succ) ∘ K j
  have ac' (i s) : Continuous (a i s) := (E i s 0).continuous.comp ac
  have ai' (i s) : Integrable (a i s) := (E i s 0).integrable_comp ai
  have km' (i s j) : Measurable (k i s j) := (E i s j.succ).continuous.measurable.comp (km j)
  have ki' (i s j) : Integrable (k i s j) (μ j) := (E i s j.succ).integrable_comp (ki j)
  have first (i s p) : (E i s 0) (continuumStepSymbol volume A p) = wilsonAngularTransform (a i s) p :=
    entry_symbol ac.measurable ai _ _ p
  have later (i s j p) : (E i s j.succ) (continuumStepSymbol (μ j) (K j) p) =
      weightedStep (μ j) (k i s j) p := entry_symbol (km j) (ki j) _ _ p
  have at' (i s) : Integrable (wilsonAngularTransform (a i s)) := by
    exact ((E i s 0).integrable_comp atf).congr (ae_of_all _ <| first i s)
  let F := fun i s p => wilsonAngularTransform (a i s) (p+b) * ∏ j, weightedStep (μ j) (k i s j) (p+q j)
  let G := fun i s (d : Fin n→OSFourSpace) => (thinPlaneWave b (-∑ j,d j) * a i s (-∑ j,d j)) *
      ∏ j,thinPlaneWave (q j) (d j) * k i s j (d j)
  have momentum (p : OSFourSpace) : (continuumStepSymbol volume A (p+b) *
      normalOrderedWord (fun i => continuumStepSymbol (μ i) (K i) (p+q i))).trace = ∑ i,∑ s, F i s p := by
    let B := Fin.cons (α := fun _ => DiracMatrix) (continuumStepSymbol volume A (p+b)) (fun i => continuumStepSymbol (μ i) (K i) (p+q i))
    have H := wilson_spin_trace_expand B
    rw [List.ofFn_succ] at H
    change _ = _ at H
    refine H.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_)
    unfold wilsonSpinPath
    rw [Fin.prod_univ_succ]
    change (E i s 0) (continuumStepSymbol volume A (p+b)) * ∏ j,(E i s j.succ) (continuumStepSymbol (μ j) (K j) (p+q j)) = _
    simp only [first,later,F]
  have position (d : Fin n→OSFourSpace) : thinPlaneWave b (-∑ j,d j) * (∏ j,thinPlaneWave (q j) (d j)) *
      (A (-∑ j,d j) * normalOrderedWord (fun i => K i (d i))).trace = ∑ i,∑ s,G i s d := by
    let B := Fin.cons (α := fun _ => DiracMatrix) (A (-∑ j,d j)) (fun i => K i (d i))
    have H := wilson_spin_trace_expand B
    rw [List.ofFn_succ] at H
    change (A (-∑ j,d j) * normalOrderedWord (fun i => K i (d i))).trace = _ at H
    rw [H,Finset.mul_sum]
    apply Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl fun s _ => ?_
    simp only [wilsonSpinPath, Fin.prod_univ_succ, G, Finset.prod_mul_distrib]
    change _ * (a i s (-∑ j,d j) * ∏ j,k i s j (d j)) = _
    ring
  have Fint (i s) : Integrable (F i s) := by
    have M (j : Fin n) : Measurable (weightedStep (μ j) (k i s j)) := by
      have h : Measurable (fun x : OSFourSpace × OSFourSpace => thinPlaneWave x.1 x.2*k i s j x.2) :=
        (show Continuous (fun x : OSFourSpace × OSFourSpace => thinPlaneWave x.1 x.2) by unfold thinPlaneWave; fun_prop).measurable.mul
          ((km' i s j).comp measurable_snd)
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    have H (p) : ‖∏ j,weightedStep (μ j) (k i s j) (p+q j)‖ ≤ ∏ j,∫ z,‖k i s j z‖ ∂μ j := by
      rw [norm_prod]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_)
      exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul,wilson_wave_norm,one_mul])
    exact ((at' i s).comp_add_right b).mul_of_top_left (memLp_top_of_bound
      (Finset.measurable_prod _ (fun j _ => (M j).comp (measurable_id.add_const _))).aestronglyMeasurable _ (ae_of_all _ H))
  have Gint (i s) : Integrable (G i s) (Measure.pi μ) := by
    let C := ‖(((2*π)^4)⁻¹ : ℝ)‖ * ∫ p, ‖wilsonAngularTransform (a i s) p‖
    have hC (x) : ‖a i s x‖ ≤ C := by
      rw [←wilson_angular_inversion (ac' i s) (ai' i s) (at' i s) x,norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul,wilson_wave_norm,one_mul])
    have H : MemLp (fun d : Fin n→OSFourSpace => thinPlaneWave b (-∑ j,d j)*a i s (-∑ j,d j)) ⊤ (Measure.pi μ) := by
      have hS : Continuous (fun d : Fin n→OSFourSpace => -∑ j,d j) := by fun_prop
      have hW : Continuous (thinPlaneWave b) := by unfold thinPlaneWave; fun_prop
      refine memLp_top_of_bound (((hW.comp hS).mul ((ac' i s).comp hS)).aestronglyMeasurable) C (ae_of_all _ fun d => ?_)
      rw [norm_mul,wilson_wave_norm,one_mul]
      exact hC _
    apply Integrable.mul_of_top_right _ H
    apply Integrable.fintype_prod (f := fun j z => thinPlaneWave (q j) z*k i s j z)
    intro j
    exact (ki' i s j).norm.mono' (((show Continuous (thinPlaneWave (q j)) by unfold thinPlaneWave; fun_prop).measurable.mul
      (km' i s j)).aestronglyMeasurable) (ae_of_all _ fun z => by rw [norm_mul,wilson_wave_norm,one_mul])
  simp_rw [momentum,position]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun s _ => Fint i s)),
      integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun s _ => Gint i s)),Finset.smul_sum]
  apply Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun s _ => Fint i s), integral_finset_sum _ (fun s _ => Gint i s),Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => entry_return μ _ _ b q (ac' i s) (ai' i s) (at' i s) (km' i s) (ki' i s)

end UV.HeatLinkMarks
