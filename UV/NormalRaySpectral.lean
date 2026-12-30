import UV.NormalRayUnique

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction RealInnerProductSpace
namespace UV.NormalRay
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-- The usual cyclic spectral data at a fixed boundary vector. The graph
rule applies only when the product multiplier is bounded and continuous. -/
structure Data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E → Prop) (M : ℝ) (χ : E) where
  V : (ℝ →ᵇ ℝ) →ₗ[ℝ] E
  μ : Measure ℝ
  fin : IsFiniteMeasure μ
  datum : V 1=χ
  resolution : ∀ f, ‖V f‖^2 = ∫ x, (f x)^2 ∂μ
  graph : ∀ (f g : ℝ →ᵇ ℝ), (∀ x≥0,g x=(x+M^2)*f x) → G (V f) (V g)

variable {G : E → E → Prop} {M : ℝ} {χ : E}

theorem strong (S : Data E G M χ) {l : Filter ℝ} [l.IsCountablyGenerated]
    {f : ℝ → ℝ →ᵇ ℝ} {g : ℝ →ᵇ ℝ} {B : ℝ}
    (hb : ∀ᶠ t in l,∀ x, ‖f t x -g x‖ ≤ B)
    (ht : ∀ x,Tendsto (fun t => f t x) l (𝓝 (g x))) :
    Tendsto (fun t => S.V (f t)) l (𝓝 (S.V g)) := by
  letI := S.fin
  let F := fun t x => ((f t -g) x)^2
  have lim : Tendsto (fun t => ∫ x,F t x ∂S.μ) l (𝓝 (∫ _ : ℝ,(0:ℝ) ∂S.μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B^2)
    · exact Eventually.of_forall fun t => (((f t-g).continuous).pow 2).aestronglyMeasurable
    · filter_upwards [hb] with t h
      filter_upwards with x
      unfold F
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h x) _
    · exact integrable_const _
    · filter_upwards with x
      simpa using ((ht x).sub_const (g x)).pow 2
  rw [integral_zero] at lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := lim.sqrt
  simp only [Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards with t
  rw [←map_sub,←Real.sqrt_sq (norm_nonneg (S.V (f t-g))),S.resolution]

theorem strong_jet (S : Data E G M χ) (n : ℕ) {r : ℝ} (hr : 0<r) :
    HasDerivAt (fun t => S.V (jet M n t)) (S.V (jet M (n+1) r)) r := by
  have hp : 0<r/2 := by positivity
  let B := ((n+1).factorial:ℝ)/(r/2)^(n+1)
  have hn : ∀ᶠ h : ℝ in 𝓝[≠] 0,r/2<r+h :=
    (eventually_gt_nhds (show -(r/2)<0 by linarith)).filter_mono nhdsWithin_le_nhds |>.mono
      fun h hh => by linarith
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp_rw [←map_sub,←map_smul]
  apply strong S (B:=B+B)
  · filter_upwards [hn,self_mem_nhdsWithin] with h hh h0
    have nz : h≠0 := h0
    intro x
    have hl := (convex_Ici (r/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun t => symbol M n t x) (f':=fun t => symbol M (n+1) t x)
      (fun t _ => (der M n t x).hasDerivWithinAt)
      (fun t ht => envelope M (n+1) hp ht x) (show r∈Ici (r/2) by simp;linarith) hh.le
    rw [add_sub_cancel_left] at hl
    apply (norm_sub_le _ _).trans
    change ‖h⁻¹ • (jet M n (r+h) x-jet M n r x)‖ + _ ≤ _
    rw [jet_apply _ _ (hp.trans hh),jet_apply _ _ hr,jet_apply _ _ hr,norm_smul,norm_inv]
    apply add_le_add _ (envelope M (n+1) hp (by linarith : r/2≤r) x)
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr nz),mul_comm]
    exact hl
  · intro x
    rw [jet_apply _ _ hr]
    apply (der M n r x).tendsto_slope_zero.congr'
    filter_upwards [hn] with h hh
    change _=h⁻¹ • (jet M n (r+h) x-jet M n r x)
    rw [jet_apply _ _ (hp.trans hh),jet_apply _ _ hr]

end UV.NormalRay
