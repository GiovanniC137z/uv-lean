import UV.NormalRaySpectral

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction RealInnerProductSpace
namespace UV.NormalRay
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable {G : E → E → Prop} {M : ℝ} {χ : E}

theorem exp_jet (M : ℝ) {r : ℝ} (hr : 0≤r) (x : ℝ) :
    jet M 0 r x=exp (-r*rate M x) := by
  rcases hr.eq_or_lt with e|h
  · simp [←e,jet]
  · simp [jet_apply _ _ h,symbol]

theorem bounded (M : ℝ) {r : ℝ} (hr : 0≤r) (x : ℝ) :
    ‖jet M 0 r x‖ ≤ 1 := by
  rw [exp_jet M hr,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sqrt_nonneg _))

theorem extend (S : Data E G M χ) :
    solution G χ (fun r => S.V (jet M 0 r)) := by
  have eq : jet M 0 0=1 := by simp [jet]
  refine ⟨?_,by dsimp;rw [eq,S.datum],⟨‖S.V 1‖,?_⟩,fun r => S.V (jet M 1 r),fun r => S.V (jet M 2 r),?_⟩
  · intro r hr
    apply strong S (B:=1+1)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro x
      exact (norm_sub_le _ _).trans (add_le_add (bounded M ht x) (bounded M hr x))
    · intro x
      rw [exp_jet M hr x]
      have ct : Continuous (fun t => exp (-t*rate M x)) := by fun_prop
      apply (ct.continuousWithinAt (x:=r) (s:=Ici 0)).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht using (exp_jet M ht x).symm
  · intro r hr
    letI := S.fin
    dsimp only
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [S.resolution,S.resolution]
    have h (x : ℝ) : (jet M 0 r x)^2 ≤ (1 : ℝ)^2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (bounded M hr x) 2
      simpa [Real.norm_eq_abs] using this
    apply integral_mono _ (integrable_const ((1:ℝ)^2)) h
    apply (integrable_const ((1:ℝ)^2)).mono'
      (((jet M 0 r).continuous.pow 2).aestronglyMeasurable)
    exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)];exact h x
  · intro r hr
    refine ⟨strong_jet S 0 hr,strong_jet S 1 hr,S.graph _ _ ?_⟩
    intro x hx
    simp only [jet_apply _ _ hr,symbol,neg_sq,pow_zero,one_mul,rate,
      Real.sq_sqrt (by positivity : 0≤x+M^2),abs_of_nonneg hx]

def transfer (M r : ℝ) := exp (r*M) • jet M 0 r

theorem normal_equation (S : Data E G M χ)
    (pos : ∀ x y z w,G x y → G z w → 0≤⟪x-z,y-w⟫) :
    let U := fun r => S.V (jet M 0 r)
    solution G χ U ∧ (∀ w,solution G χ w → EqOn w U (Ici 0)) ∧
      ∀ r≥0, exp (r*M) • U r = S.V (transfer M r) ∧
      ∀ x≥0,jet M 0 r x=exp (-r*sqrt (x+M^2)) ∧
        transfer M r x=exp (-r*(sqrt (x+M^2)-M)) := by
  refine ⟨extend S,fun _ hw => unique pos hw (extend S),?_⟩
  intro r hr
  refine ⟨(map_smul S.V _ _).symm,?_⟩
  intro x hx
  have h := exp_jet M hr x
  rw [rate,abs_of_nonneg hx] at h
  refine ⟨h,?_⟩
  change exp (r*M)*jet M 0 r x=_
  rw [h,←exp_add]
  congr 1
  ring

end UV.NormalRay
