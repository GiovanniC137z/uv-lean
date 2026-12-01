import UV.SwitchedExchangeWindow
import UV.SwitchedReturnExcursion
import UV.ClosedReturnEndpointLaw

/-! Probability of the short radial window and its ground-wave weight in
the one-dimensional free comparison with variance-two Gaussian increments. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory ProbabilityTheory Filter UV.OpticalPairVolume UV.OpticalCurrentCone UV.NeutralTipCharge
open scoped Topology ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The free one-dimensional comparison during the occupied time window.
Independence is required only at the deterministic grid cuts used by the
maximal inequality. -/
structure ExchangeGaussianWindow (P : Measure Ω) (W : Ω→ℝ→ℝ) (T : ℝ) : Prop where
  measurable (t : ℝ) : Measurable (fun ω => W ω t)
  paths (ω : Ω) : ContinuousOn (W ω) (Icc 0 T)
  terminal : P.map (fun ω => W ω T)=gaussianReal 0 (2*T).toNNReal
  increments : ∀ n>0, ∀ j<n,
    let past := fun ω (i : Fin (j+1)) => W ω (sampleTime T n i)
    let step := fun ω => W ω T-W ω (sampleTime T n j)
    IndepFun past step P ∧ P.map step=gaussianReal 0 (2*(T-sampleTime T n j)).toNNReal

private theorem reflect_window {P : Measure Ω} {W : Ω→ℝ→ℝ} {T : ℝ} (law : ExchangeGaussianWindow P W T) :
    ExchangeGaussianWindow P (fun ω t => -W ω t) T := by
  have neg {f : Ω→ℝ} (mf : Measurable f) {v : NNReal} (eqn : P.map f=gaussianReal 0 v) :
      P.map (fun ω => -f ω)=gaussianReal 0 v := by
    rw [show (fun ω => -f ω) = Neg.neg ∘ f from rfl,←Measure.map_map measurable_neg mf,eqn]
    simpa only [neg_zero] using (gaussianReal_map_neg (μ:=(0:ℝ)) (v:=v))
  refine ⟨fun t => (law.measurable t).neg,fun ω => (law.paths ω).neg,neg (law.measurable _) law.terminal,?_⟩
  intro n hn j hj past step
  let old := fun ω (i : Fin (j+1)) => W ω (sampleTime T n i)
  let D := fun ω => W ω T-W ω (sampleTime T n j)
  obtain ⟨ind,gl⟩ := law.increments n hn j hj
  have eqn : step=fun ω => -D ω := by funext ω; dsimp [step,D]; ring
  rw [eqn]
  exact ⟨ind.comp (φ:=fun v : Fin (j+1)→ℝ => -v) (ψ:=Neg.neg) measurable_neg measurable_neg,
    neg ((law.measurable _).sub (law.measurable _)) gl⟩

def exchangeTube (W : Ω→ℝ→ℝ) (T r : ℝ) := {ω | ∀ t∈Icc 0 T, |W ω t|≤r^3}

/-- The event is a continuous-time tube, uniformly in all three short
dwells. For r≤1/16 each tail is already small enough for a mass of 1/2. -/
theorem exchange_tube_probability (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω→ℝ→ℝ)
    {r T : ℝ} (hr : 0<r) (small : r≤1/16) (ht : 0<T) (time : T≤6*r^8)
    (law : ExchangeGaussianWindow P W T) :
    MeasurableSet (exchangeTube W T r) ∧ 1/2≤P.real (exchangeTube W T r) := by
  let b := r^3
  have hb : 0<b := pow_pos hr _
  let up := {ω | ∃ t∈Icc 0 T, b<W ω t}
  let down := {ω | ∃ t∈Icc 0 T, b< -W ω t}
  let tail := exp (-(b^2/(4*T)))
  have hi : P.real up≤2*tail := gaussian_upcrossing P W law.measurable ht hb law.paths law.terminal law.increments
  have refl := reflect_window law
  have lo : P.real down≤2*tail := gaussian_upcrossing P _ refl.measurable ht hb refl.paths refl.terminal refl.increments
  have eqn : (exchangeTube W T r)ᶜ=up ∪ down := by
    ext ω
    change (¬∀ t∈Icc 0 T, |W ω t|≤b) ↔ (∃ t∈Icc 0 T,b<W ω t) ∨ (∃ t∈Icc 0 T,b< -W ω t)
    push_neg
    constructor
    · rintro ⟨t,mem,h⟩
      rcases lt_abs.mp h with pos|neg
      · exact Or.inl ⟨t,mem,pos⟩
      · exact Or.inr ⟨t,mem,by linarith⟩
    · rintro (⟨t,mem,h⟩|⟨t,mem,h⟩)
      · exact ⟨t,mem,h.trans_le (le_abs_self _)⟩
      · exact ⟨t,mem,h.trans_le (neg_le_abs _)⟩
  have meas : MeasurableSet (exchangeTube W T r) := by
    let F := fun ω t => b+|W ω t|
    have m := (sampled_mass_limit P (X:=F) (fun t => measurable_const.add (law.measurable t).abs)
      ht (fun ω => continuousOn_const.add (law.paths ω).abs) b).1
    have eq : exchangeTube W T r=confinedEvent F T b := by
      ext ω; apply forall_congr'; intro t; apply forall_congr'; intro _
      change |W ω t|≤b ↔ b+|W ω t|∈Icc b (2*b)
      constructor
      · intro h; exact ⟨by linarith [abs_nonneg (W ω t)],by linarith⟩
      · intro h; linarith [h.2]
    rwa [eq]
  have union := measureReal_union_le (μ:=P) up down
  rw [←eqn,measureReal_compl meas,measureReal_univ_eq_one] at union
  have r₂ := pow_le_pow_left₀ hr.le small 2
  have r6 := pow_pos hr 6
  have q : 7≤b^2/(4*T) := (le_div_iff₀ (by positivity)).mpr (by
    dsimp [b]; nlinarith only [time,mul_le_mul_of_nonneg_right r₂ r6.le,r6.le])
  have et : 8≤exp (b^2/(4*T)) := by linarith [add_one_le_exp (b^2/(4*T))]
  have st : tail≤1/8 := by dsimp [tail]; rw [exp_neg,one_div]; exact inv_anti₀ (by norm_num) et
  exact ⟨meas,by linarith only [hi,lo,union,st]⟩

/-- Product of the two unitarized neutral ground waves and the ordinary
inverse-square and occupied angular killing factors during the gaps. -/
def exchangeRadialFactor (ℓ : ℤ) (r T : ℝ) (X N : ℝ→ℝ) :=
  (r^2*neutralProfile r)*((X T)^2*neutralProfile (X T))*
    exp (-(∫ t in Ioc 0 T, 2*(X t)⁻¹^2))*
    exp (-((ℓ:ℝ)^2)*(∫ t in Ioc 0 T,(N t)^2*(X t)⁻¹^8))

/-- On the tube, both endpoint waves together supply the stationary r⁴
power. The inverse-square Feynman–Kac factor stays uniformly positive. -/
theorem exchange_ground_window (ℓ : ℤ) :
    ∃ R>0, R≤1/16 ∧ ∃ C>0, ∀ r∈Ioc (0:ℝ) R, ∀ T∈Ioc (0:ℝ) (6*r^8),
    ∀ X N : ℝ→ℝ, Measurable X → Measurable N →
    (∀ t∈Icc 0 T, |X t-r|≤r^3 ∧ |N t|≤2) →
    C*r^4≤exchangeRadialFactor ℓ r T X N := by
  let p := neutralTipValue
  have hp : 0<p := actual_neutral_tip.1
  obtain ⟨ε,he,near⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (actual_neutral_tip.2.eventually_const_lt (half_lt_self hp))
  have hε : 0 < ε := he
  let R := min (1/16) (ε/4)
  let D := (p/2)^2/4
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨R,by dsimp [R]; positivity,min_le_left ..,D*exp (-48)*exp (-6144*(ℓ:ℝ)^2),by positivity,?_⟩
  intro r hr T hT X N mx mn event
  have cap := hr.2.trans (min_le_left (1/16:ℝ) (ε/4))
  have rε := hr.2.trans (min_le_right (1/16:ℝ) (ε/4))
  have rsmall : r^3≤r/2 := by
    have t := pow_le_pow_left₀ hr.1.le cap 2
    nlinarith only [mul_le_mul_of_nonneg_right t hr.1.le,hr.1.le]
  have window (t) (ht : t∈Icc 0 T) : X t∈Icc (r/2) (2*r) := by
    obtain ⟨l,h⟩ := abs_le.mp (event t ht).1
    exact ⟨by linarith,by linarith [hr.1]⟩
  have stop := window T ⟨hT.1.le,le_rfl⟩
  have g₀ : p/2≤neutralProfile r := (near (show r∈Ioo 0 ε from ⟨hr.1,by linarith⟩)).le
  have g₁ : p/2≤neutralProfile (X T) := (near (show X T∈Ioo 0 ε from
    ⟨(half_pos hr.1).trans_le stop.1,by linarith [stop.2]⟩)).le
  have gains := mul_le_mul (mul_le_mul_of_nonneg_left g₀ (sq_nonneg r))
    (mul_le_mul (pow_le_pow_left₀ (half_pos hr.1).le stop.1 2) g₁ (half_pos hp).le (sq_nonneg _))
    (by positivity : 0≤(r/2)^2*(p/2)) (mul_nonneg (sq_nonneg r) ((half_pos hp).le.trans g₀))
  have waves : D*r^4≤ (r^2*neutralProfile r)*((X T)^2*neutralProfile (X T)) := by
    exact (le_of_eq (by dsimp [D]; ring)).trans gains
  let μ := volume.restrict (Ioc 0 T)
  let g := fun t => 2*(X t)⁻¹^2
  let K := 2*(2/r)^2
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have good := ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=T))
  have bd : ∀ᵐ t ∂μ,g t≤K := good.mono fun t ht => by
    have l := (window t (Ioc_subset_Icc_self ht)).1
    have i : (X t)⁻¹≤2/r := (inv_anti₀ (half_pos hr.1) l).trans_eq (by field_simp)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr ((half_pos hr.1).trans_le l).le) i 2) (by norm_num)
  have ig := (integrable_const (μ:=μ) K).mono' (measurable_const.mul (mx.inv.pow_const 2)).aestronglyMeasurable
    (bd.mono fun t h => (Real.norm_of_nonneg (show 0≤g t by dsimp [g]; positivity)).le.trans h)
  have bound := integral_mono_ae ig (integrable_const K) bd
  have m : μ.real univ=T := by simp [μ,measureReal_def,ENNReal.toReal_ofReal hT.1.le]
  rw [integral_const,m,smul_eq_mul] at bound
  have top := mul_le_mul_of_nonneg_right hT.2 (show 0≤K by dsimp [K]; positivity)
  have cancel : (6*r^8)*K=48*r^6 := by dsimp [K]; field_simp; ring
  have r6 : r^6≤1 := pow_le_one₀ hr.1.le (by linarith)
  have radial : exp (-48)≤ exp (-(∫ t,g t ∂μ)) := exp_le_exp.mpr (by rw [cancel] at top; linarith)
  have angular := exchange_angular_lower ℓ hr.1 hT.1.le (by simpa using hT.2) X N mx mn
    (good.mono fun t ht => ⟨(window t (Ioc_subset_Icc_self ht)).1,(event t (Ioc_subset_Icc_self ht)).2⟩)
  have positive : 0≤(r^2*neutralProfile r)*((X T)^2*neutralProfile (X T)) := (mul_nonneg hD.le (by positivity)).trans waves
  have both := mul_le_mul (mul_le_mul waves radial (exp_pos _).le positive) angular (exp_pos _).le
    (mul_nonneg positive (exp_pos _).le)
  simpa only [sub_zero] using (show D*exp (-48)*exp (-6144*(ℓ:ℝ)^2)*r^4≤_ from
    (le_of_eq (by ring)).trans both)

/-- A lower mass under the Gaussian comparison, including both ground
waves and both killing factors. A Hamiltonian path representation identifies
when this comparison occurs in an actual hopping coefficient. -/
theorem exchange_weighted_tube (ℓ : ℤ) :
    ∃ R>0, ∃ c>0, ∀ r∈Ioc (0:ℝ) R, ∀ T∈Ioc (0:ℝ) (6*r^8),
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (W N : Ω→ℝ→ℝ),
    ExchangeGaussianWindow P W T → (∀ ω,Measurable (W ω)) → (∀ ω,Measurable (N ω)) →
    (∀ ω t,t∈Icc 0 T → |N ω t|≤2) →
    ENNReal.ofReal (c*r^4) ≤ ∫⁻ ω in exchangeTube W T r,
      ENNReal.ofReal (exchangeRadialFactor ℓ r T (fun t => r+W ω t) (N ω)) ∂P := by
  obtain ⟨R,hR,cap,C,hC,lower⟩ := exchange_ground_window ℓ
  refine ⟨R,hR,C/2,half_pos hC,?_⟩
  intro r hr T hT P prob W N law mw mn two
  obtain ⟨mTube,budget⟩ := exchange_tube_probability P W hr.1 (hr.2.trans cap) hT.1 hT.2 law
  have step : ∀ ω∈exchangeTube W T r,C*r^4≤exchangeRadialFactor ℓ r T (fun t => r+W ω t) (N ω) := by
    intro ω hω
    exact lower r hr T hT _ _ (measurable_const.add (mw ω)) (mn ω) fun t ht =>
      ⟨by simpa only [add_sub_cancel_left] using hω t ht,two ω t ht⟩
  have mass := ENNReal.ofReal_le_ofReal budget
  rw [ofReal_measureReal] at mass
  have nn : 0≤C*r^4 := mul_nonneg hC.le (by positivity)
  calc
    ENNReal.ofReal (C/2*r^4)=ENNReal.ofReal (C*r^4)*ENNReal.ofReal (1/2) := by rw [←ENNReal.ofReal_mul nn]; congr 1; ring
    _ ≤ ENNReal.ofReal (C*r^4)*P (exchangeTube W T r) := mul_le_mul_left' mass _
    _ = ∫⁻ _ in exchangeTube W T r,ENNReal.ofReal (C*r^4) ∂P := by simp
    _ ≤ _ := setLIntegral_mono' mTube (fun ω hω => ENNReal.ofReal_le_ofReal (step ω hω))

end UV.ClosedReturn
