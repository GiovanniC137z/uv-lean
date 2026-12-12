import UV.WilsonFinishOrders

/-! Pair the physical displaced first trace with the other length factors
before summing the undamped one-visit circulation. The heat parameter is
kept positive while interchanging the charged Fourier series and length
integral. The length Wiener bound permits its removal afterwards. -/
noncomputable section
namespace UV.WilsonCharge
open Real MeasureTheory Set Finset UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
  UV.ExtendCurvaturePotential UV.SectorPlane
open scoped ENNReal ComplexConjugate Matrix.Norms.L2Operator
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def heatMode (t : ℝ) (p : Frequency) := exp (-t*(∑ i,(p i:ℝ)^2))

private theorem norm_mark (q : ℤ) (h : ℝ) : ‖wilsonMarkCharacter q h‖=1 := by
  unfold wilsonMarkCharacter
  rw [←Complex.ofReal_intCast,←Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

private theorem heat_characters {t : ℝ} (ht : 0<t) (j : Fin 4) (h : ℝ) :
    HasSum (fun p : Frequency => (heatMode t p:ℂ)*wilsonMarkCharacter (p j) h)
      (wilsonAxisHeat t h:ℂ) := by
  let f := fun p : Frequency => (heatMode t p:ℂ)*wilsonMarkCharacter (p j) h
  have summ : Summable f := (contact_gaussian_sum ht).1.of_norm_bounded (fun p => by
    dsimp only [f,heatMode]
    rw [norm_mul,norm_mark,mul_one,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le])
  have eq := wilson_charged_heat_trace ht (fun _ => 1) j h
  have co : (∫ _ : Torus,(1:ℂ) ∂normalizedTorusVolume)=1 := by simp
  simp only [wilsonShiftedHeatTrace,wilson_shift_diagonal,co,mul_one,
    Complex.ofReal_mul,Complex.ofReal_intCast] at eq
  rw [←eq]
  exact summ.hasSum

private theorem cell_wave (j : Fin 4) (n : ℤ) (x : LengthTorus) :
    wilsonMarkCharacter n (cellLength x j) = mFourier (Pi.single j n) x := by
  rw [length_axis_character]
  conv_rhs => rw [←(cell_read x).2]
  rw [wave_on_lengthPoint,wilsonMarkCharacter,Complex.ofReal_mul,Complex.ofReal_intCast]

private def pairing (V : Symbol) (j : Fin 4) (p : Frequency) :=
  ∫ x,wilsonMarkCharacter (p j) (cellLength x j) • V x

private theorem pairing_summable {B : ℝ} {V : Symbol} (v : Represents B V) (j : Fin 4) :
    Summable (fun k => ‖wilsonChargedFactor k • pairing V j k‖) := by
  let W := fun a : ℤ => ENNReal.ofReal ‖mFourierCoeff V (Pi.single j (-a))‖
  have inj : Function.Injective (fun a : ℤ => (Pi.single j (-a) : Frequency)) := by
    intro a b he
    simpa using congrFun he j
  have cost := (ENNReal.tsum_comp_le_tsum_of_injective inj
    (fun q => ENNReal.ofReal ‖mFourierCoeff V q‖)).trans v.mass
  have coeff (k : Frequency) :
      ENNReal.ofReal ‖wilsonChargedFactor k • pairing V j k‖ =
        W (k j)*ENNReal.ofReal (wilsonChargedFactor k) := by
    rw [norm_smul,Real.norm_of_nonneg (wilson_charged_factor_range k).1.le,
      ENNReal.ofReal_mul (wilson_charged_factor_range k).1.le,mul_comm]
    simp only [W,pairing,cell_wave,mFourierCoeff,←Pi.single_neg,neg_neg]
  have fin : (∑' k : Frequency, ENNReal.ofReal ‖wilsonChargedFactor k • pairing V j k‖)<⊤ := by
    simp_rw [coeff]
    refine lt_of_le_of_lt (b:=106*∑' a,W a) ?_ (ENNReal.mul_lt_top (by finiteness)
      (cost.trans_lt ENNReal.ofReal_lt_top))
    rw [←(Fin.insertNthEquiv (fun _ : Fin 4 => ℤ) j).tsum_eq,ENNReal.tsum_prod',
      ←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro a
    change (∑' k : OrderedHopWinding,W ((j.insertNth a k : Frequency) j)*
      ENNReal.ofReal (wilsonChargedFactor (j.insertNth a k)))≤_
    simp_rw [Fin.insertNth_apply_same]
    rw [ENNReal.tsum_mul_left,mul_comm (106:ℝ≥0∞)]
    apply mul_le_mul_left'
    apply (wilson_charged_perpendicular_sum j a).trans
    have h : (106:ℝ)/(1+|(a:ℝ)|)≤106 :=
      div_le_self (by norm_num) (by linarith [abs_nonneg (a:ℝ)])
    simpa using ENNReal.ofReal_le_ofReal h
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal fin.ne

private theorem heated_pairing {B : ℝ} {V : Symbol} (v : Represents B V) (j : Fin 4)
    {t : ℝ} (ht : 0<t) :
    HasSum (fun p => heatMode t p • pairing V j p)
      (∫ x,wilsonAxisHeat t (cellLength x j) • V x) := by
  let f := fun p : Frequency => fun x => heatMode t p •
    (wilsonMarkCharacter (p j) (cellLength x j) • V x)
  have fi (p) : Integrable (f p) := by
    have ct : Continuous (f p) := by
      simp only [f,cell_wave]
      exact continuous_const.smul ((mFourier _).continuous.smul v.continuous)
    exact ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cost : Summable (fun p => ∫ x,‖f p x‖) := by
    have hn (p : Frequency) : 0≤heatMode t p := (exp_pos _).le
    simp only [f,norm_smul,norm_mark,one_mul,Real.norm_of_nonneg (hn _),integral_const_mul]
    exact (contact_gaussian_sum ht).1.mul_right _
  have he (x : LengthTorus) : (∑' p,f p x) = wilsonAxisHeat t (cellLength x j) • V x := by
    have h := ((heat_characters ht j (cellLength x j)).smul_const (V x)).tsum_eq
    simpa only [f,mul_smul,Complex.coe_smul] using h
  have result := hasSum_integral_of_summable_integral_norm fi cost
  simp_rw [he] at result
  simpa only [f,pairing,integral_smul] using result

set_option maxHeartbeats 550000 in
private theorem displaced_swap {B : ℝ} {V : Symbol} (v : Represents B V) (j : Fin 4)
    (box : ∀ x,V x ≠ 0 → cellLength x j ∈ Icc (1:ℝ) 2) :
    (∫ t in Ioi (0:ℝ),∫ x,(t*exp (-t)*wilsonAxisHeat t (cellLength x j)) • V x) =
      ∫ x,wilsonDisplacedKernel (cellLength x j) • V x := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let a := fun x t => t*exp (-t)*wilsonAxisHeat t (cellLength x j)
  let f := fun x t => a x t • V x
  have meas : StronglyMeasurable (Function.uncurry f) := by
    have m : Measurable (fun x => cellLength x j) :=
      measurable_const.mul ((measurable_pi_apply j).comp chart_rep_measurable)
    have heat := wilson_axis_heat_measurable.comp
      (measurable_snd.prodMk (m.comp (measurable_fst (β:=ℝ))))
    have ma : Measurable (Function.uncurry a) :=
      (measurable_snd.mul (measurable_snd.neg.exp)).mul heat
    exact ma.stronglyMeasurable.smul (v.continuous.comp continuous_fst).stronglyMeasurable
  have integr : Integrable (Function.uncurry f) (volume.prod μ) := by
    apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro x
      by_cases hx : V x=0
      · simp [Function.uncurry,f,hx]
      have ia : Integrable (a x) μ := wilson_displaced_integrable (box x hx)
      change Integrable (fun t => a x t • V x) μ
      exact ia.smul_const (V x)
    · obtain ⟨C,hC⟩ := wilson_displaced_bounded
      apply (integrable_const (μ:=volume) (C*B)).mono'
      · apply StronglyMeasurable.aestronglyMeasurable
        apply StronglyMeasurable.integral_prod_right
        exact meas.norm
      apply ae_of_all
      intro x
      by_cases hx : V x=0
      · have hC0 := (norm_nonneg _).trans (hC 1 ⟨le_rfl,by norm_num⟩)
        have hB := (norm_nonneg _).trans (v.bound x)
        simpa [Function.uncurry,f,hx] using mul_nonneg hC0 hB
      have ea : (∫ t,‖f x t‖ ∂μ)=wilsonDisplacedKernel (cellLength x j)*‖V x‖ := by
        rw [wilsonDisplacedKernel,←integral_mul_const]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have pos : 0≤a x t :=
          mul_nonneg (mul_nonneg (le_of_lt ht) (exp_pos _).le) (wilson_axis_heat_pos ht _).le
        dsimp only [f]
        rw [norm_smul,Real.norm_of_nonneg pos]
      change ‖∫ t,‖f x t‖ ∂μ‖ ≤ _
      rw [ea,norm_mul,Real.norm_of_nonneg (norm_nonneg (V x))]
      exact mul_le_mul (hC _ (box x hx)) (v.bound x) (norm_nonneg _)
        ((norm_nonneg _).trans (hC _ (box x hx)))
  have eq := (integral_integral_swap integr).symm
  simp only [f,integral_smul_const] at eq
  exact eq

private theorem trace_pairing {B : ℝ} {V : Symbol} (v : Represents B V) (j : Fin 4)
    (box : ∀ x,V x≠0 → cellLength x j ∈ Icc (1:ℝ) 2) :
    HasSum (fun k => wilsonChargedFactor k • pairing V j k)
      (∫ x,wilsonDisplacedKernel (cellLength x j) • V x) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let a := fun k t => t*exp (-t)*heatMode t k
  have inv (k : Frequency) : (∫ t,a k t ∂μ)=wilsonChargedFactor k :=
    wilson_charged_inverse_multiplier _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hi (k : Frequency) : Integrable (a k) μ := by
    by_contra h
    exact (wilson_charged_factor_range k).1.ne' ((inv k).symm.trans (integral_undef h))
  let f := fun k t => a k t • pairing V j k
  have fi (k) : Integrable (f k) μ := (hi k).smul_const _
  have hs : Summable (fun k => ∫ t,‖f k t‖ ∂μ) := by
    have eq (k) : (∫ t,‖f k t‖ ∂μ)=‖wilsonChargedFactor k • pairing V j k‖ := by
      rw [norm_smul,Real.norm_of_nonneg (wilson_charged_factor_range k).1.le,←inv,
        ←integral_mul_const]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [f]
      rw [norm_smul,Real.norm_of_nonneg
        (show 0≤a k t from mul_nonneg (mul_nonneg (le_of_lt ht) (exp_pos _).le) (exp_pos _).le)]
    simp_rw [eq]
    exact pairing_summable v j
  have res := hasSum_integral_of_summable_integral_norm fi hs
  have he (t : ℝ) (ht : 0<t) : (∑' k,f k t)=
      ∫ x,(t*exp (-t)*wilsonAxisHeat t (cellLength x j)) • V x := by
    have eq := ((heated_pairing v j ht).const_smul (t*exp (-t))).tsum_eq
    simpa only [f,a,mul_smul,integral_smul] using eq
  have ee : (∫ t,∑' k,f k t ∂μ)=∫ x,wilsonDisplacedKernel (cellLength x j) • V x := by
    rw [←displaced_swap v j box]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono he)
  rw [ee] at res
  simpa only [f,integral_smul_const,inv] using res

/-- Both orientations of a principal one-visit loop give the physical
displaced heat kernel. The spectator V can contain any other length
Wiener symbols. The zero Fourier mode is included. -/
theorem displaced_principal_pairing (m w : ℝ) {B : ℝ} {V : Symbol} (v : Represents B V)
    (j : Fin 4) (s : Bool) (box : ∀ x,V x≠0 → cellLength x j ∈ Icc (1:ℝ) 2) :
    let F := fun p : Frequency => (wilsonPrincipal m w p)⁻¹ •
      ∫ x,wilsonMarkCharacter (wilsonHopSign s * p j) (cellLength x j) • V x
    Summable (fun p => ‖F p‖) ∧
      HasSum F ((m+4*w)⁻¹ • ∫ x,wilsonDisplacedKernel (cellLength x j) • V x) := by
  intro F
  have hs : HasSum F ((m+4*w)⁻¹ • ∫ x,wilsonDisplacedKernel (cellLength x j) • V x) := by
    have h := (trace_pairing v j box).const_smul ((m+4*w)⁻¹)
    cases s
    · apply ((Equiv.neg Frequency).hasSum_iff.mpr h).congr_fun
      intro p
      simp only [Function.comp_def,Equiv.neg_apply,smul_smul,F,wilsonPrincipal,
        wilsonChargedFactor,wilsonHopSign,pairing,Pi.neg_apply,Int.cast_neg,neg_sq,
        Bool.false_eq_true,if_false,mul_neg_one,mul_inv_rev,one_div,mul_comm]
    · apply h.congr_fun
      intro p
      simp only [smul_smul,F,wilsonPrincipal,wilsonChargedFactor,wilsonHopSign,pairing,
        if_true,mul_one,mul_inv_rev,one_div,mul_comm]
  exact ⟨hs.summable.norm,hs⟩

/-- Apply the trace identity with the same actual zero-charge Wilson
determinant, smooth shared length law and spin-trace multiplier as the
electromagnetic series. -/
theorem prepared_displaced_single_visit {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ i,ContDiff ℝ (⊤:ℕ∞) (ρ i))
    (hs : ∀ i,Function.support (ρ i) ⊆ Icc (1:ℝ) 2)
    {B : ℝ} {G : Symbol} (g : Represents B G) (j : Fin 4) (s : Bool) :
    let V := fun x => (-2*(w:ℂ)) • (realSpin (preparedVacuum m w ρ x)*G x)
    let F := fun p : Frequency => (wilsonPrincipal m w p)⁻¹ •
      ∫ x,wilsonMarkCharacter (wilsonHopSign s * p j) (cellLength x j) • V x
    Summable (fun p => ‖F p‖) ∧
      HasSum F ((m+4*w)⁻¹ • ∫ x,wilsonDisplacedKernel (cellLength x j) • V x) := by
  intro V F
  obtain ⟨_,vac⟩ := prepared_vacuum_symbol hm hw ρ sm hs
  apply displaced_principal_pairing m w ((vac.product g).scale (-2*(w:ℂ))) j s
  intro x hx
  by_contra hbox
  have hz : ρ j (cellLength x j)=0 := not_ne_iff.mp (fun h => hbox (hs j h))
  have hv : preparedVacuum m w ρ x=0 := by rw [preparedVacuum,prod_eq_zero (mem_univ j) hz,zero_mul]
  exact hx (by simp [hv,realSpin])

end UV.WilsonCharge
