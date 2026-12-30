import UV.ConservationPerturbative

/-! One physical spin and adjoint resolution, with both attachments evaluated in the same fibre. The modes may vary measurably with the routed covector. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



variable {ι : Type*} [Countable ι] {f g : K → F} (b : K → HilbertBasis ι ℂ F)

def modePair (f g : K → F) (i : ι) (q : K) :=
  (InnerProductSpace.toDual ℂ F (f q)) (b q i) * (InnerProductSpace.toDual ℂ F (b q i)) (g q)

omit [Countable ι] [MeasurableSpace K] in
theorem modePair_value (f g : K → F) (i : ι) (q : K) :
    modePair b f g i q = conj (inner ℂ (b q i) (f q)) * inner ℂ (b q i) (g q) := by
  rw [inner_conj_symm]
  rfl

omit [Countable ι] [MeasurableSpace K] in
theorem modePair_reversal (f g : K → F) (i : ι) (q : K) :
    modePair b g f i q = conj (modePair b f g i q) := by
  rw [modePair_value,modePair_value,map_mul,starRingEnd_self_apply,mul_comm]

omit [Countable ι] [MeasurableSpace K] in
theorem modePair_sum (f g : K → F) (q : K) :
    HasSum (fun i => modePair b f g i q) (inner ℂ (f q) (g q)) :=
  (b q).hasSum_inner_mul_inner _ _

omit [CompleteSpace F] [Countable ι] [MeasurableSpace K] in
theorem shell_parseval (x : F) (q : K) :
    HasSum (fun i => ‖inner ℂ (b q i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have he : HasSum (fun i => ‖(b q).repr x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, (b q).repr.norm_map] using
      lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ((b q).repr x)
  simpa only [HilbertBasis.repr_apply_apply] using he

theorem physical_mode_sum (hb : ∀ i, AEStronglyMeasurable (fun q => b q i) μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasSum (fun i => ∫ q, modePair b f g i q ∂μ) (∫ q, inner ℂ (f q) (g q) ∂μ) := by
  let w := fun i q => ‖inner ℂ (b q i) (f q)‖^2 + ‖inner ℂ (b q i) (g q)‖^2
  have hw (q) : HasSum (fun i => w i q) (‖f q‖^2+‖g q‖^2) :=
    (shell_parseval b (f q) q).add (shell_parseval b (g q) q)
  apply hasSum_integral_of_dominated_convergence w _ _ (Eventually.of_forall fun q =>
    (hw q).summable) _ (Eventually.of_forall (modePair_sum b f g))
  · intro i
    exact (hf.1.inner (𝕜:=ℂ) (hb i)).mul ((hb i).inner hg.1)
  · intro i
    refine Eventually.of_forall fun q => ?_
    rw [modePair_value,norm_mul,RCLike.norm_conj]
    unfold w
    nlinarith [sq_nonneg (‖inner ℂ (b q i) (f q)‖-‖inner ℂ (b q i) (g q)‖)]
  · simp_rw [(hw _).tsum_eq]
    exact ((memLp_two_iff_integrable_sq_norm hf.1).mp hf).add
      ((memLp_two_iff_integrable_sq_norm hg.1).mp hg)

end UV.SectorPlane
