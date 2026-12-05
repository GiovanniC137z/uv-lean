import UV.ConformalRadialComparison
import UV.PowerRadialLaw

/-! Exact asymptotic of the normalized charged ground density for every
admissible curvature profile, at any fixed interior reference radius. -/
noncomputable section
open Filter MeasureTheory Set Real UV.WeightedRadial UV.WeightedRadialSource
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology
namespace UV.FreeSlopeTip

private theorem ratio_limit {F ψ : ℝ→ℝ} {q b R : ℝ}
    (fp : ∀ r : ℝ,0<r→0<F r) (bp : 0<b) (rp : 0<R) (ru : R<1)
    (hp : ∀ r∈Ioo (0:ℝ) 1, 0<ψ r)
    (h : ∀ x∈Ioc (0:ℝ) R, ∀ r∈Ioc (0:ℝ) x,
      ψ x/leftSolution F q x ≤ ψ r/leftSolution F q r ∧
      ψ r/tipBarrier F q b r ≤ ψ x/tipBarrier F q b x) :
    ∃ c : ℝ, 0<c ∧ Tendsto (fun r => ψ r/leftSolution F q r) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  let v := fun r => ψ r/leftSolution F q r
  let s := Ioo (0:ℝ) R
  have anti : AntitoneOn v s := fun x _ y hy hxy => (h y ⟨hy.1,hy.2.le⟩ x ⟨‹x∈s›.1,hxy⟩).1
  have hb : BddAbove (v '' s) := by
    refine ⟨ψ R/tipBarrier F q b R,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    have B := (h R ⟨rp,le_rfl⟩ r ⟨hr.1,hr.2.le⟩).2
    have pos : 0≤∫ t in (0:ℝ)..r,F t := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict hr.1.le
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (fp _ ht.1).le
    have le : tipBarrier F q b r ≤ leftSolution F q r := by
      exact mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bp.le) pos))
    exact (div_le_div_of_nonneg_left (hp _ ⟨hr.1,hr.2.trans ru⟩).le (mul_pos (exp_pos _) (exp_pos _)) le).trans B
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr rp
  refine ⟨sSup (v '' s),?_,anti.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr rp) hb⟩
  exact (div_pos (hp x ⟨hx.1,hx.2.trans ru⟩) (exp_pos _)).trans_le (le_csSup hb (mem_image_of_mem v hx))

/-- The metric ground mode divided by the decaying angular solution has
a finite, strictly positive limit. This comparison also applies to any
positive Dirichlet mode of the same radial equation with nonnegative energy. -/
theorem optical_mode_limit {f g ψ η : ℝ→ℝ} (D : SourceFiniteCurvatureProfile f g)
    {q E : ℝ} (hq : 0<q) (hE : 0≤E) (hψ : Continuous ψ) (zψ : ψ 0=0)
    (hp : ∀ r∈Ioo (0:ℝ) 1, 0<ψ r)
    (dψ : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt ψ ((profileExtension f r)⁻¹*η r) r)
    (dη : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt η ((q^2*(profileExtension f r)⁻¹-E*profileExtension f r)*ψ r) r) :
    ∃ c : ℝ, 0<c ∧ Tendsto (fun r => ψ r/leftSolution (profileExtension f) q r) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  let F := profileExtension f
  have hf := extension_continuous D
  have fp := extension_positive D
  have dg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H₀ := D.slope_continuous 0 (left_mem_Icc.mpr zero_le_one)
    rw [ContinuousWithinAt,D.slope_zero] at H₀
    apply H₀.mono_left
    rw [nhdsWithin]
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT zero_lt_one))
  have df : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt F (g r) r := by
    intro r hr
    apply (D.profile_derivative r hr).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact profileExtension_eq _ ⟨hx.1.le,hx.2.le⟩
  obtain ⟨b,R,bp,rp,ru,bind⟩ := conformal_ratio_comparison hf fp
    (by simpa only [F,profileExtension_eq _ (left_mem_Icc.mpr zero_le_one)] using D.profile_zero)
    dg df hq hE
    (leftSolution_tip_tendsto F hf fp (action_positive D) hq (extension_cubic_bound D)) hψ zψ hp dψ dη
  exact ratio_limit fp bp rp ru hp bind

/-- Equation geom-new-conformal-uv. The radial representative is normalized
in the metric measure. Its squared modulus times the physical metric is
the probability density in proper radius. -/
theorem conformal_ground_density {f g : ℝ→ℝ} (D : SourceFiniteCurvatureProfile f g)
    (J : UV.ChargedBridge.AngularCharge) :
    let q := UV.HeatLinkGround.charge J
    let H := radialOperator D q (zero_lt_one.trans_le (UV.HeatLinkGround.charge_ge_one J))
    let G := green D q (zero_lt_one.trans_le (UV.HeatLinkGround.charge_ge_one J))
    ∃ (ψ : ℝ→ℝ) (w : H.domain), ‖(w:RealRadialL2)‖=1 ∧ H w=‖G‖⁻¹ • (w:RealRadialL2) ∧
      (∀ z : H.domain, ‖G‖⁻¹*‖(z:RealRadialL2)‖^2 ≤ inner ℝ (H z) (z:RealRadialL2)) ∧
      (∀ᵐ r ∂radialMeasure,(w:RealRadialL2) r=sqrt (f r)*ψ r) ∧
      (∫ r,f r*ψ r^2 ∂radialMeasure)=1 ∧
      ∀ a∈Ioo (0:ℝ) 1, ∃ C : ℝ, 0<C ∧ Tendsto
        (fun r => (f r*ψ r^2)/(f r*exp (-2*q*(∫ t in r..a,(f t)⁻¹)))) (𝓝[>] (0:ℝ)) (𝓝 C) := by
  intro q H G
  let F := profileExtension f
  have hf := extension_continuous D
  have fp := extension_positive D
  have qp := zero_lt_one.trans_le (UV.HeatLinkGround.charge_ge_one J)
  obtain ⟨ψ,η,hψ,zψ,_,hp,nψ,dψ,dη,⟨w,hw,we,wr⟩,least⟩ := positive_ground_flux F hf fp qp
    (action_positive D).le (extension_action_bound D) (extension_C1_interior D) (extension_clock_tip D)
  obtain ⟨c,cp,limit⟩ := optical_mode_limit D qp (inv_nonneg.mpr (norm_nonneg _)) hψ zψ hp dψ dη
  have same : ∀ᵐ r ∂radialMeasure,F r=f r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact profileExtension_eq _ ⟨hr.1.le,hr.2⟩
  refine ⟨ψ,w,hw,we,least,?_,?_,?_⟩
  · filter_upwards [wr,same] with r hr hs
    simpa only [←hs] using hr
  · rw [←nψ]
    apply integral_congr_ae
    filter_upwards [same] with r hr
    rw [hr]
  · intro a ha
    let k := exp (-2*q*profileClock F a)
    refine ⟨c^2*k,mul_pos (sq_pos_of_pos cp) (exp_pos _),?_⟩
    apply ((limit.pow 2).mul_const k).congr'
    filter_upwards [Ioo_mem_nhdsGT ha.1] with r hr
    have clk : (∫ t in r..a,(f t)⁻¹)=profileClock F r-profileClock F a := by
      rw [profileClock_sub F hf fp hr.1 ha.1]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hr.2.le] at ht
      exact congrArg Inv.inv (profileExtension_eq f ⟨hr.1.le.trans ht.1,ht.2.trans ha.2.le⟩).symm
    rw [clk, mul_div_mul_left _ _ (D.profile_positive r ⟨hr.1,hr.2.trans ha.2⟩).ne']
    change (ψ r/exp (-q*profileClock F r))^2*k=ψ r^2/exp (-2*q*(profileClock F r-profileClock F a))
    have e : k*exp (-2*q*(profileClock F r-profileClock F a))=(exp (-q*profileClock F r))^2 := by
      dsimp only [k]
      rw [←exp_add,←exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [div_pow,eq_div_iff (exp_pos _).ne',mul_assoc,e,div_mul_cancel₀ _ (pow_ne_zero 2 (exp_pos _).ne')]

end UV.FreeSlopeTip
