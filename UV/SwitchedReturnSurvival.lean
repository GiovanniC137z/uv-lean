import UV.SwitchedReturnExcursion
import UV.SwitchedReturnKilling

/-! Angular survival over the first b⁵/2 units of a long dwell. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory ProbabilityTheory UV.OpticalPairVolume
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrate the angular weight on any measurable surviving histories. It
may be multiplied by a continuation kernel bounded by M. In the Dirichlet
heat comparison M can be taken from the remaining free time. -/
theorem switched_initial_survival {ℓ : ℤ} (hl : ℓ≠0) {b : ℝ} (hb : 0<b)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→ℝ→ℝ)
    (mx : ∀ t, Measurable (fun ω => X ω t)) :
    let T := b^5/2
    let μ := volume.restrict (Ioc 0 T)
    (∀ ω, ContinuousOn (X ω) (Icc 0 T)) →
    P.map (fun ω => X ω T)=gaussianReal 0 (2*T).toNNReal →
    (∀ n>0, ∀ j<n,
      let past := fun ω (i : Fin (j+1)) => X ω (sampleTime T n i)
      let Δ := fun ω => X ω T-X ω (sampleTime T n j)
      IndepFun past Δ P ∧ P.map Δ=gaussianReal 0 (2*(T-sampleTime T n j)).toNNReal) →
    ∀ (E : Set Ω), MeasurableSet E →
    (∀ ω∈E, (∀ᵐ q ∂μ, 0<b+X ω q) ∧ Integrable (fun q => (b+X ω q)⁻¹^8) μ) →
    ∀ (K : Ω→ℝ) {M : ℝ}, 0≤M → (∀ ω∈E, 0≤K ω ∧ K ω≤M) →
    let weight := fun ω => K ω*exp (-((ℓ:ℝ)^2/2)*(∫ q,(b+X ω q)⁻¹^8 ∂μ))
    AEStronglyMeasurable weight (P.restrict E) →
    IntegrableOn weight E P ∧ ∫ ω in E, weight ω ∂P ≤ 3*M*exp (-(1/(1024*b^3))) := by
  intro T μ paths term inc E mE survive K M hm kernel W mW
  have hT : 0<T := by dsimp [T]; positivity
  let A := {ω | ∃ q∈Icc 0 T, b<X ω q}
  have tail := gaussian_upcrossing P X mx hT hb paths term inc
  let L := exp (-(1/(1024*b^3)))
  have tail' : P.real A ≤ 2*L := by
    apply tail.trans
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply exp_le_exp.mpr
    have e : b^2/(4*T)=1/(2*b^3) := by dsimp [T]; field_simp; norm_num
    rw [e,neg_le_neg_iff]
    apply one_div_le_one_div_of_le (by positivity); nlinarith [pow_pos hb 3]
  let F := fun ω t => b+max 0 (X ω t)
  have mm := (sampled_mass_limit P (X:=F) (fun t => measurable_const.add (measurable_const.max (mx t)))
    hT (fun ω => continuousOn_const.add (continuousOn_const.sup (paths ω))) b).1
  have mA : MeasurableSet A := by
    have eq : A=(confinedEvent F T b)ᶜ := by
      ext ω
      change (∃ q∈Icc 0 T, b<X ω q) ↔ ¬∀ q∈Icc 0 T, b+max 0 (X ω q)∈Icc b (2*b)
      simp only [mem_Icc,le_add_iff_nonneg_right,le_max_iff,le_refl,true_or,true_and,
        show ∀ v : ℝ,b+max 0 v≤2*b ↔ v≤b by intro v; rw [show 2*b=b+b by ring,add_le_add_iff_left,max_le_iff]; simp [hb.le]]
      push_neg; rfl
    exact eq ▸ mm.compl
  let G := fun ω => M*L + M*A.indicator (fun _ => (1:ℝ)) ω
  have gI : Integrable G P := (integrable_const _).add (((integrable_const (1:ℝ)).indicator mA).const_mul M)
  have nonG (ω) : 0≤G ω := by by_cases h : ω∈A <;> simp [G,h,L] <;> positivity
  have cap : ∀ᵐ ω ∂P.restrict E, ‖W ω‖≤G ω := by
    filter_upwards [ae_restrict_mem mE] with ω h
    rw [Real.norm_of_nonneg (mul_nonneg (kernel ω h).1 (exp_pos _).le)]
    by_cases hit : ω∈A
    · have nn : 0≤∫ q,(b+X ω q)⁻¹^8 ∂μ := integral_nonneg fun _ => by positivity
      have w := mul_le_of_le_one_right (kernel ω h).1 (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (sq_nonneg (ℓ:ℝ)) zero_le_two)) nn))
      change _ ≤ M*L+M*A.indicator _ ω
      rw [indicator_of_mem hit,mul_one]
      exact w.trans ((kernel ω h).2.trans (le_add_of_nonneg_left (mul_nonneg hm (exp_pos _).le)))
    · have stay : ∀ q∈Icc 0 T, X ω q≤b := by simpa [A,not_lt] using hit
      have low := (survive ω h).1
      have band : ∀ᵐ q ∂μ, 0<b+X ω q ∧ b+X ω q≤2*b := by
        filter_upwards [low,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with q lo hq
        exact ⟨lo,by linarith [stay q ⟨hq.1.le,hq.2⟩]⟩
      have kill := confined_angular_decay hl hb 0 (fun q => b+X ω q)
      simp only [zero_add] at kill
      have bound := kill band (survive ω h).2
      simpa only [G,indicator_of_notMem hit,mul_zero,add_zero] using
        mul_le_mul (kernel ω h).2 bound (exp_pos _).le hm
  have iw := gI.integrableOn.mono' mW cap
  refine ⟨iw,?_⟩
  have bd := integral_mono_ae iw gI.integrableOn (cap.mono fun ω h => le_trans (le_abs_self (W ω)) h)
  apply (bd.trans (setIntegral_le_integral gI (ae_of_all _ nonG))).trans
  dsimp only [G]
  rw [integral_add (integrable_const _) (((integrable_const (1:ℝ)).indicator mA).const_mul M),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,integral_indicator mA,setIntegral_const,smul_eq_mul,mul_one]
  change _ ≤ 3*M*L
  linarith only [mul_le_mul_of_nonneg_left tail' hm]

end UV.ClosedReturn
