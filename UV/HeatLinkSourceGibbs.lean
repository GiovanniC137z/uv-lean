import UV.HeatLinkSourceJointCollar

/-! Fixed positive-time traces before graph normalization. On each actual
Friedrichs mode the square of the half-temperature heat factor is the Gibbs
weight. Positivity of the vacuum trace applies to arbitrary bounded positive
nonzero incoming operators, including the identity. -/
noncomputable section
open MeasureTheory Set Real UV.ChargedBridge UV.HeatLinkDeterminant UV.CollarEigenmode
open UV.ExpandedRadialOperator UV.ContinueCollarHSIdentity UV.ExpandedHilbertSchmidt
open scoped ENNReal
namespace UV.HeatLinkMarks.ChordGraph

private theorem weighted_bare (J : AngularCharge) {a t : ℝ} (ha : 0<a) (ht : 0<t)
    (F : ℝ→ℝ) (hF : AEStronglyMeasurable F radialMeasure) (hn : ∀ r,0≤F r)
    (bound : ∀ r∈Ioc (0:ℝ) 1,F r≤exp (logWeight a r)) :
    ∃ A : RadialL2→L[ℂ]RadialL2,
    (∀ f,∀ᵐ r ∂radialMeasure,A f r=(sqrt (F r):ℂ)*heat J t f r) ∧ Summable (fun i => ‖A (basis J i)‖^2) := by
  let M := fun r => (sqrt (F r):ℂ)
  have meas := Complex.continuous_ofReal.comp_aestronglyMeasurable (continuous_sqrt.comp_aestronglyMeasurable hF)
  obtain ⟨A,hA,hS,_,_⟩ := exists_log_growth_weighted_complexRadialHeat (angularScale_pos J) ha ht
    (chargedBasis J).basis _ (chargedBasis J).eigen M meas (by
      intro r hr
      simpa only [M,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (hn r)] using bound r hr)
  exact ⟨A,hA,hS⟩

theorem fixed_vacuum (J : AngularCharge) (b : NormalReciprocalBasis) {m κ N t : ℝ}
    (hm : 0<m) (hκ : 0<κ) (hN : 0≤N) (ht : 0<t) :
    ∃ A : RadialL2→L[ℂ]RadialL2,
      (∀ f,∀ᵐ r ∂radialMeasure,A f r=(sqrt (bareWeight b m κ N r):ℂ)*heat J t f r) ∧
      Summable (fun i => ‖A (basis J i)‖^2) ∧ ∀ P : RadialL2→L[ℂ]RadialL2, P.IsPositive → P≠0 →
        0<preparedRadialTrace (basis J) A P ∧ preparedRadialTrace (basis J) A P≠⊤ := by
  obtain ⟨a,_,ha,_,bd⟩ := bareWeight_envelopes b hm hκ hN
  obtain ⟨A,rep,hS⟩ := weighted_bare J ha ht _ (weight_meas b m κ N).aestronglyMeasurable
    (fun _ => (exp_pos _).le) (fun r hr => (bd r hr).2)
  have inj : Function.Injective A := by
    apply weighted_heat_injective (angularScale_pos J) (chargedBasis J).basis _ (chargedBasis J).eigen t
      (fun r => (sqrt (bareWeight b m κ N r):ℂ)) _ A rep
    exact ae_of_all _ fun _ => Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (exp_pos _)).ne'
  refine ⟨A,rep,hS,fun P hp hn => ?_⟩
  have H := preparedRadialTrace_pos_le (basis J) A P hS inj hp hn
  exact ⟨H.1,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.tsum_ofReal_ne_top) H.2⟩

/-- The literal Gibbs vacuum is a finite, strictly positive series at every
inverse temperature. Positivity follows from the normalized mode density
and the determinant bound Z₀ ≥ 1 on the radial interval. -/
theorem gibbs_vacuum (J : AngularCharge) (b : NormalReciprocalBasis) {m κ β : ℝ}
    (hm : 0<m) (hκ : 0<κ) (hβ : 0<β) :
    let B := chargedBasis J
    let V := fun i => exp (-β*B.energy i)*weightedMode B (bareWeight b m κ 0) i
    Summable V ∧ 0<∑' i,V i := by
  intro B V
  obtain ⟨a,_,ha,_,bd⟩ := bareWeight_envelopes b hm hκ (le_refl (0:ℝ))
  have H := charged_weighted_trace J B ha (bareWeight b m κ 0) (weight_meas b m κ 0)
    (fun _ => (exp_pos _).le) (fun r hr => (bd r hr).2)
  have S : Summable V := by
    have h := H.2.1 (β/2) (half_pos hβ)
    simpa only [V,show -2*(β/2)= -β by ring] using h
  have weight (r) (hr : r∈Ioc (0:ℝ) 1) : 1≤bareWeight b m κ 0 r := by
    simpa only [bareWeight_eq b hm hκ hr.1,neg_zero,rpow_zero,one_mul] using
      (one_le_exp_iff.mpr (freeLog_pos b hm (sqrt_pos.mpr (mul_pos hκ hr.1))).le)
  have mass (i : B.index) : 1≤weightedMode B (bareWeight b m κ 0) i := by
    have h := B.classicalMode i
    rw [←h.normalized]
    apply setIntegral_mono_on (((h.cont.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (H.1 i) measurableSet_Ioc
    intro r hr
    exact le_mul_of_one_le_left (sq_nonneg _) (weight r hr)
  have idx : Nonempty B.index := by
    by_contra! h
    letI : IsEmpty B.index := h
    have hz := (single_heat_preparation J B hβ).1
    simp [heatMidpoints] at hz
  have hp i : 0<V i := mul_pos (exp_pos _) (zero_lt_one.trans_le (mass i))
  exact ⟨S,S.tsum_pos (fun i => (hp i).le) idx.some (hp _)⟩

variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

theorem gibbs_graph (J : AngularCharge) {m κ β : ℝ} (hm : 0<m) (hκ : 0<κ) (hβ : 0<β) :
    let E := (chargedBasis J).energy
    Summable (fun i => exp (-β*E i)*
      ∫ r,D.collarDensity m κ r*‖basis J i r‖^2 ∂radialMeasure) := by
  intro E
  obtain ⟨N,C,hC,H⟩ := D.collar_majorant hm hκ
  obtain ⟨a,_,ha,_,H'⟩ := bareWeight_envelopes b hm hκ (Nat.cast_nonneg N)
  have upper r (hr : r∈Ioc (0:ℝ) 1) := (H r hr).trans
    ((mul_le_mul_of_nonneg_left (H' r hr).2 hC).trans (envelope_scales hC hr))
  have hn (r) : 0≤D.collarDensity m κ r := mul_nonneg (exp_pos _).le (tsum_nonneg fun _ => norm_nonneg _)
  have ht : 0<β/2 := by positivity
  obtain ⟨A,rep,hs⟩ := weighted_bare J (add_pos_of_pos_of_nonneg ha hC) ht _
    (D.measurable_collar hm hκ) hn upper
  apply hs.congr
  intro i
  let v := basis J i
  have mode : heat J (β/2) v=(exp (-(β/2*E i)):ℂ) • v := by
    simpa only [heat,basis,v,E,complexRadialBasis_apply,inv_inv] using
      complexRadialHeat_on_mode (angularScale_pos J) (chargedBasis J).basis _
        (chargedBasis J).eigen ht.le i
  have scale := Lp.coeFn_smul (exp (-(β/2*E i)):ℂ) v
  have ex : exp (-(β/2*E i))^2 = exp (-β*E i) := by rw [sq,←exp_add]; congr 1; ring
  rw [radial_l2_norm_sq_integral,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [rep v,scale] with r h hr
  rw [mode,hr] at h
  change ‖A v r‖^2=exp (-β*E i)*(D.collarDensity m κ r*‖v r‖^2)
  simp only [h,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg (exp_pos _).le,sq_sqrt (hn r),ex]
  ring

end UV.HeatLinkMarks.ChordGraph
