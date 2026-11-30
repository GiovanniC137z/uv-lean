import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Temporal convolution on the normalized thermal circle. Pairing two
square-integrable lines produces an absolutely summable Fourier series.
Each further integrable line can then be sewn at an independent vertex. -/
noncomputable section
namespace UV.ThermalPair.Graph
open MeasureTheory AddCircle
open scoped ComplexConjugate ComplexInnerProductSpace

variable {β : ℝ} [Fact (0 < β)]
local notation "μ" => (haarAddCircle (T := β))

omit [Fact (0 < β)] in
private theorem phase_norm (n : ℤ) (x : AddCircle β) : ‖fourier n x‖ = 1 :=
  Circle.norm_coe _

omit [Fact (0 < β)] in
private theorem phase_sub (n : ℤ) (x y : AddCircle β) :
    fourier n (x-y) = fourier n x * fourier (-n) y := by
  simp only [fourier_apply,sub_eq_add_neg,zsmul_add,zsmul_neg,neg_zsmul,toCircle_add,Circle.coe_mul]

private theorem repr_of_line (f : AddCircle β → ℂ) (hf : MemLp f 2 μ) (n : ℤ) :
    fourierBasis.repr (hf.toLp f) n = fourierCoeff f n := by
  rw [fourierBasis_repr,fourierCoeff,fourierCoeff]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h => by dsimp only; rw [h])

private theorem reflected_coeff (f : AddCircle β → ℂ) (x : AddCircle β) (n : ℤ) :
    fourierCoeff (fun y => conj (f (x-y))) n = fourier (-n) x * conj (fourierCoeff f n) := by
  unfold fourierCoeff
  simp only [smul_eq_mul,←integral_conj,←integral_const_mul]
  rw [←integral_sub_left_eq_self (fun t => fourier (-n) x * conj (fourier (-n) t * f t)) μ x]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  have phase := phase_sub (-n) x (x-t)
  simp only [sub_sub_cancel,neg_neg] at phase
  rw [map_mul,←fourier_neg,neg_neg,←mul_assoc,←phase]

/-- Time differences use the same circle orientation at every sewing. -/
def circleSew (f g : AddCircle β → ℂ) (x : AddCircle β) : ℂ :=
  ∫ t, f (x-t) * g t ∂μ

/-- Parseval evaluates the two-line sewing at every displacement, even
when both individual Matsubara series fail to converge absolutely. -/
theorem circle_sew_two {f g : AddCircle β → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Summable (fun n => ‖fourierCoeff f n * fourierCoeff g n‖) ∧
      ∀ x, circleSew f g x = ∑' n, (fourierCoeff f n * fourierCoeff g n) * fourier n x := by
  have calcAt (x : AddCircle β) :
      Summable (fun n => ‖fourierCoeff f n * fourierCoeff g n‖) ∧
        circleSew f g x = ∑' n, (fourierCoeff f n * fourierCoeff g n) * fourier n x := by
    let F (y : AddCircle β) := conj (f (x-y))
    have hF : MemLp F 2 μ :=
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf).comp_measurePreserving
        (Measure.measurePreserving_sub_left μ x)
    let U := hF.toLp F
    let V := hg.toLp g
    have row (n : ℤ) : inner ℂ (fourierBasis.repr U n) (fourierBasis.repr V n) =
        (fourierCoeff f n * fourierCoeff g n) * fourier n x := by
      rw [repr_of_line F hF,repr_of_line g hg,reflected_coeff f x]
      simp only [RCLike.inner_apply,map_mul,←fourier_neg,neg_neg,Complex.conj_conj]
      ring
    have sm := (lp.summable_inner (𝕜 := ℂ) (fourierBasis.repr U) (fourierBasis.repr V)).norm
    have p := lp.inner_eq_tsum (𝕜 := ℂ) (fourierBasis.repr U) (fourierBasis.repr V)
    rw [LinearIsometryEquiv.inner_map_map,MeasureTheory.L2.inner_def] at p
    simp only [row] at p sm
    refine ⟨by simpa only [norm_mul,phase_norm,mul_one] using sm,?_⟩
    rw [←p]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp,hg.coeFn_toLp] with t h k
    change _ = inner ℂ ((hF.toLp F) t) ((hg.toLp g) t)
    rw [h,k]
    simp only [RCLike.inner_apply,F,Complex.conj_conj,mul_comm]
  exact ⟨(calcAt 0).1,fun x => (calcAt x).2⟩

private theorem kernel_coeff_bound (f : AddCircle β → ℂ) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ∫ t, ‖f t‖ ∂μ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [smul_eq_mul,norm_mul,phase_norm,one_mul]

/-- An already absolutely summable line product can be sewn with a further
integrable kernel. Only its integral norm enters the exchange of series and integral. -/
theorem circle_sew_series {a : ℤ → ℂ} (ha : Summable (fun n => ‖a n‖))
    {g : AddCircle β → ℂ} (hg : Integrable g μ) :
    Summable (fun n => ‖a n * fourierCoeff g n‖) ∧ ∀ x : AddCircle β,
      circleSew (fun y => ∑' n, a n * fourier n y) g x =
        ∑' n, (a n * fourierCoeff g n) * fourier n x := by
  refine ⟨(ha.mul_right (∫ t, ‖g t‖ ∂μ)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_),?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (kernel_coeff_bound g n) (norm_nonneg _)
  intro x
  let F (n : ℤ) (t : AddCircle β) := (a n * fourier n (x-t)) * g t
  have integr (n : ℤ) : Integrable (F n) μ := by
    apply hg.bdd_mul
    · exact (continuous_const.mul ((fourier n).continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · exact ⟨‖a n‖,fun t => by simp only [norm_mul,phase_norm,mul_one,le_refl]⟩
  have normEq (n : ℤ) (t : AddCircle β) : ‖F n t‖ = ‖a n‖ * ‖g t‖ := by
    simp only [F,norm_mul,phase_norm,mul_one]
  have sm : Summable (fun n => ∫ t, ‖F n t‖ ∂μ) := by
    simpa only [normEq,integral_const_mul] using ha.mul_right (∫ t, ‖g t‖ ∂μ)
  have term (n : ℤ) : (∫ t, F n t ∂μ) = a n * fourierCoeff g n * fourier n x := by
    simp only [F,phase_sub,fourierCoeff,smul_eq_mul]
    rw [←integral_const_mul,←integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  unfold circleSew
  simp_rw [←tsum_mul_right]
  exact (integral_tsum_of_summable_integral_norm integr sm).symm.trans (tsum_congr term)

def circleChain (f g : AddCircle β → ℂ) (tail : List (AddCircle β → ℂ)) : AddCircle β → ℂ :=
  tail.foldl circleSew (circleSew f g)

def chainCoeff (f g : AddCircle β → ℂ) (tail : List (AddCircle β → ℂ)) (n : ℤ) : ℂ :=
  fourierCoeff f n * fourierCoeff g n * (tail.map (fun k => fourierCoeff k n)).prod

/-- Closing at zero evaluates the routed time cycle. The stronger
pointwise identity allows an arbitrary separation of the two outer ends. -/
theorem circle_chain_fourier {f g : AddCircle β → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (tail : List (AddCircle β → ℂ)) (ht : ∀ k ∈ tail, Integrable k μ) :
    Summable (fun n => ‖chainCoeff f g tail n‖) ∧ ∀ x,
      circleChain f g tail x = ∑' n, chainCoeff f g tail n * fourier n x := by
  induction tail using List.reverseRecOn with
  | nil => simpa [circleChain,chainCoeff] using circle_sew_two hf hg
  | append_singleton tail k ih =>
    have old := ih (fun v hv => ht v (List.mem_append_left _ hv))
    have next := circle_sew_series old.1 (ht k (by simp))
    have coeff (n : ℤ) : chainCoeff f g (tail++[k]) n = chainCoeff f g tail n * fourierCoeff k n := by
      simp [chainCoeff,mul_assoc]
    simp only [coeff]
    refine ⟨next.1,fun x => ?_⟩
    change (tail++[k]).foldl circleSew (circleSew f g) x = _
    rw [List.foldl_append]
    change circleSew (circleChain f g tail) k x = _
    rw [funext old.2]
    exact next.2 x

end UV.ThermalPair.Graph
