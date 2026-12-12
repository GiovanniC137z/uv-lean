import UV.RigidFinish

/-!
# Deriving the differential of the Fock exponential vectors from their Gram kernel

The only inputs are the defining exponential Gram matrix and totality. We
construct the one-particle creation map on each exponential vector as an
actual Hilbert space limit, then prove Fréchet differentiability.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal RealInnerProductSpace Topology

namespace UV.RigidFinish

structure Kernel (V F : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  E : V → F
  gram : ∀ f g, ⟪E f, E g⟫ = exp ⟪f,g⟫
  total : ∀ u v : F, (∀ f, ⟪E f,u⟫ = ⟪E f,v⟫) → u = v

namespace Kernel

variable {V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (K : Kernel V F)

def centered (f h : V) : F := exp (-⟪f,h⟫) • K.E (f+h)

@[simp] theorem centered_zero (f : V) : K.centered f 0 = K.E f := by
  simp [centered]

theorem centered_gram (f h k : V) :
    ⟪K.centered f h, K.centered f k⟫ = exp ⟪f,f⟫ * exp ⟪h,k⟫ := by
  rw [centered, centered, real_inner_smul_left, real_inner_smul_right, K.gram,
    ← exp_add, ← exp_add, ← exp_add, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm h f]
  congr 1
  ring

def quot (f h : V) (t : ℝ) : F := t⁻¹ • (K.centered f (t • h) - K.centered f 0)

private theorem quot_gram (f h : V) (s t : ℝ) :
    ⟪K.quot f h s, K.quot f h t⟫ =
      exp ⟪f,f⟫ * ((s*t)⁻¹ * (exp (s*t*⟪h,h⟫) - 1)) := by
  simp only [quot, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    centered_gram, inner_zero_left, inner_zero_right, exp_zero, mul_inv_rev]
  ring_nf

private theorem quot_gram_lim (f h : V) {ι : Type} {l : Filter ι} {s t : ι → ℝ}
    (hs : Tendsto s l (𝓝[≠] 0)) (ht : Tendsto t l (𝓝[≠] 0)) :
    Tendsto (fun i => ⟪K.quot f h (s i), K.quot f h (t i)⟫) l
      (𝓝 (exp ⟪f,f⟫ * ⟪h,h⟫)) := by
  obtain ⟨hs₀, hs₁⟩ := tendsto_nhdsWithin_iff.mp hs
  obtain ⟨ht₀, ht₁⟩ := tendsto_nhdsWithin_iff.mp ht
  have hm : Tendsto (fun i => s i*t i) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hs₀.mul ht₀, ?_⟩
    filter_upwards [hs₁, ht₁] with i hi hj
    exact mul_ne_zero hi hj
  have hder := (((hasDerivAt_id' (0:ℝ)).mul_const ⟪h,h⟫).exp.tendsto_slope_zero).comp hm
  simpa [K.quot_gram, Function.comp_def] using hder.const_mul (exp ⟪f,f⟫)

private theorem quot_cauchy (f h : V) : Cauchy (map (K.quot f h) (𝓝[≠] 0)) := by
  let l := 𝓝[≠] (0:ℝ)
  have hs : Tendsto Prod.fst (l ×ˢ l) l := tendsto_fst
  have ht : Tendsto Prod.snd (l ×ˢ l) l := tendsto_snd
  have hlim := (((K.quot_gram_lim f h hs hs).sub (K.quot_gram_lim f h hs ht)).sub
    ((K.quot_gram_lim f h ht hs).sub (K.quot_gram_lim f h ht ht))).sqrt
  simp only [sub_self, sqrt_zero] at hlim
  refine cauchy_map_iff.mpr ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  apply hlim.congr'
  apply Eventually.of_forall
  intro p
  dsimp only
  rw [← inner_sub_right, ← inner_sub_right, ← inner_sub_left, real_inner_self_eq_norm_sq,
    sqrt_sq (norm_nonneg _), dist_eq_norm]

variable [CompleteSpace F]

def linearPart (f h : V) : F := limUnder (𝓝[≠] 0) (K.quot f h)

theorem quot_tends (f h : V) :
    Tendsto (K.quot f h) (𝓝[≠] 0) (𝓝 (K.linearPart f h)) :=
  tendsto_nhds_limUnder (CompleteSpace.complete (K.quot_cauchy f h))

theorem linearPart_norm (f h : V) :
    ‖K.linearPart f h‖ ^ 2 = exp ⟪f,f⟫ * ‖h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact tendsto_nhds_unique ((K.quot_tends f h).inner (𝕜 := ℝ) (K.quot_tends f h))
    (K.quot_gram_lim f h tendsto_id tendsto_id)

theorem centered_linearPart (f h k : V) :
    ⟪K.centered f h, K.linearPart f k⟫ = exp ⟪f,f⟫ * ⟪h,k⟫ := by
  have hlim := (tendsto_const_nhds (x := K.centered f h)).inner (𝕜 := ℝ) (K.quot_tends f k)
  have hd := (((hasDerivAt_id' (0:ℝ)).mul_const ⟪h,k⟫).exp.tendsto_slope_zero)
  apply tendsto_nhds_unique hlim
  have h₀ := hd.const_mul (exp ⟪f,f⟫)
  simp only [zero_add, zero_mul, exp_zero, one_mul, smul_eq_mul] at h₀
  apply h₀.congr'
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [quot, real_inner_smul_right, inner_sub_right, centered_gram, centered_gram, inner_zero_right,
    real_inner_smul_right, exp_zero]
  ring

omit [CompleteSpace F] in
theorem centered_total (f : V) (u v : F)
    (h : ∀ k, ⟪K.centered f k, u⟫ = ⟪K.centered f k, v⟫) : u = v := by
  apply K.total
  intro x
  have hh := h (x-f)
  rw [centered, add_sub_cancel, real_inner_smul_left, real_inner_smul_left] at hh
  exact mul_left_cancel₀ (exp_pos _).ne' hh

def differential (f : V) : V →L[ℝ] F :=
  let L : V →ₗ[ℝ] F :=
    { toFun := K.linearPart f
      map_add' := by
        intro u v
        apply K.centered_total f
        intro h
        rw [inner_add_right, centered_linearPart, centered_linearPart, centered_linearPart,
          inner_add_right, mul_add]
      map_smul' := by
        intro c u
        apply K.centered_total f
        intro h
        simp only [RingHom.id_apply, real_inner_smul_right, centered_linearPart]
        ring }
  L.mkContinuous (√(exp ⟪f,f⟫)) fun h => by
    change ‖K.linearPart f h‖ ≤ _
    rw [← Real.sqrt_sq (norm_nonneg _), K.linearPart_norm,
      Real.sqrt_mul (exp_pos _).le, Real.sqrt_sq (norm_nonneg _)]

private theorem remainder_sq (f h : V) :
    ‖K.centered f h - K.centered f 0 - K.differential f h‖ ^ 2 =
      exp ⟪f,f⟫ * (exp (‖h‖^2) - 1 - ‖h‖^2) := by
  change ‖K.centered f h - K.centered f 0 - K.linearPart f h‖ ^ 2 = _
  rw [norm_sub_sq_real, K.linearPart_norm, inner_sub_left, centered_linearPart, centered_linearPart,
    ← real_inner_self_eq_norm_sq (K.centered f h - K.centered f 0), inner_sub_left,
    inner_sub_right, inner_sub_right]
  simp only [centered_gram, inner_zero_left, inner_zero_right, exp_zero, real_inner_self_eq_norm_sq h]
  ring

theorem centered_deriv (f : V) : HasFDerivAt (K.centered f) (K.differential f) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hp := exp_pos ⟪f,f⟫
  filter_upwards [Metric.ball_mem_nhds (0:V) (show 0 < min 1 (ε / √(exp ⟪f,f⟫)) by positivity)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hh
  rw [zero_add]
  have h₁ : |‖h‖^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hh.1, norm_nonneg h]
  have h₂ := (lt_div_iff₀ (sqrt_pos_of_pos hp)).mp hh.2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [K.remainder_sq, mul_pow]
  calc
    _ ≤ exp ⟪f,f⟫ * (‖h‖^2)^2 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h₁)) hp.le
    _ = (‖h‖ * √(exp ⟪f,f⟫))^2 * ‖h‖^2 := by rw [mul_pow, sq_sqrt hp.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h₂.le 2) (sq_nonneg _)

theorem differentiable (f : V) : DifferentiableAt ℝ K.E f := by
  have hc₀ : DifferentiableAt ℝ (K.centered f) (f-f) := by
    rw [sub_self]; exact (K.centered_deriv f).differentiableAt
  have hc := hc₀.comp f (f := fun x => x-f)
    (show DifferentiableAt ℝ (fun x : V => x-f) f by fun_prop)
  have hd : DifferentiableAt ℝ (fun x : V => exp ⟪f,x-f⟫) f := by
    change DifferentiableAt ℝ (fun x : V => exp (innerSL ℝ f (x-f))) f
    fun_prop
  convert hd.smul hc using 1
  funext x
  change K.E x = exp ⟪f,x-f⟫ • K.centered f (x-f)
  simp only [centered, add_sub_cancel, smul_smul,
    ← exp_add, add_neg_cancel, exp_zero, one_smul]



/-- The creation operator at an exponential vector is determined by the
one-particle pairing on the exponential test family. -/
theorem create_matrix (f k h : V) :
    ⟪K.E h, fderiv ℝ K.E f k⟫ = ⟪h,k⟫ * ⟪K.E h,K.E f⟫ := by
  have hs : HasDerivAt (fun t : ℝ => f + t • k) k 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const k).const_add f
  have h₁ := HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (K.E h))
    ((K.differentiable _).hasFDerivAt.comp_hasDerivAt 0 hs)
  have h₂ := (HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) h) hs).exp
  simp only [Function.comp_def, K.gram, zero_smul, add_zero, inner_zero_left] at h₁ h₂
  rw [K.gram, mul_comm]
  exact h₁.unique h₂

def vectors {X : Type} [MeasurableSpace X] {μ : Measure X}
    (B : Kernel (Lp ℝ 2 μ) F) : Exponentials μ F where
  E := B.E
  gram := B.gram
  create := fderiv ℝ B.E
  derivative f := (B.differentiable f).hasFDerivAt

end Kernel
end UV.RigidFinish
