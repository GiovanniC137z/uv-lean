import UV.OpticalVolumeFull
import Mathlib.MeasureTheory.Integral.Prod
import UV.ContinueCollarBumpSpectral

/-! Integration of the optical mode product over a common positive radial path.
A law with positive mass on arbitrarily small fixed annuli already forces
superextensive normalization and concentration near the tip, whenever its
finite-volume vacuum normalization is integrable. -/

noncomputable section
namespace UV.OpticalPairVolume
open Real Set MeasureTheory Filter
open scoped Topology

/-- Continuous histories with positive radius on the closed observation slab.
Extending a slab history constantly at the two endpoints gives such a path. -/
abbrev RadialHistory (T : ℝ) := {r : C(ℝ, ℝ) // ∀ t ∈ Icc 0 T, 0 < r t}

instance (T : ℝ) : MeasurableSpace (RadialHistory T) := borel _
instance (T : ℝ) : BorelSpace (RadialHistory T) := ⟨rfl⟩

private theorem positive_min {T : ℝ} (hT : 0 ≤ T) (r : RadialHistory T) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ Icc 0 T, ε ≤ r.val t := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) r.val.continuous.continuousOn
  exact ⟨min (r.val x) 1,lt_min (r.property x hx) zero_lt_one,min_le_right ..,
    fun t ht => (min_le_left ..).trans (h ht)⟩

/-- The positive weight is the product of the actual vacuum slots on one path. -/
def pathVacuum (m T v κ α L : ℝ) (d : ℕ) (r : RadialHistory T) : ℝ :=
  ∏' n, modeVacuum m T v κ α L d r.val n

/-- Events on the whole slab include both endpoints. -/
def aboveRadius (T ε : ℝ) : Set (RadialHistory T) := {r | ∀ t ∈ Icc 0 T, ε ≤ r.val t}
def annularHistory (T δ : ℝ) : Set (RadialHistory T) :=
  {r | ∀ t ∈ Icc 0 T, r.val t ∈ Icc δ (2*δ)}

private theorem history_eval (T t : ℝ) : Continuous (fun r : RadialHistory T => r.val t) :=
  (continuous_eval_const _).comp continuous_subtype_val

theorem closed_aboveRadius (T ε : ℝ) : IsClosed (aboveRadius T ε) := by
  rw [show aboveRadius T ε = ⋂ t ∈ Icc 0 T, {r : RadialHistory T | ε ≤ r.val t} by
    ext; simp [aboveRadius]]
  exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const (history_eval ..)

theorem closed_annularHistory (T δ : ℝ) : IsClosed (annularHistory T δ) := by
  rw [show annularHistory T δ = ⋂ t ∈ Icc 0 T, (fun r : RadialHistory T => r.val t) ⁻¹' Icc δ (2*δ) by
    ext; simp [annularHistory]]
  exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_Icc.preimage (history_eval ..)

private theorem measurable_ordered {Ω : Type*} [MeasurableSpace Ω] {b : Ω → ℝ → ℝ}
    (hb : Measurable (Function.uncurry b)) (m : ℝ) (n : ℕ) :
    Measurable (fun p : Ω × ℝ => ordered m (b p.1) n p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let F (x : (Ω × ℝ) × ℝ) : ℝ × ℝ :=
      (b x.1.1 x.2 * (ordered m (b x.1.1) n x.2).2,
       b x.1.1 x.2 * (ordered m (b x.1.1) n x.2).1 - (2*m)*(ordered m (b x.1.1) n x.2).2)
    have πm : Measurable (fun x : (Ω × ℝ) × ℝ => (x.1.1,x.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hF : Measurable F :=
      ((hb.comp πm).mul (ih.comp πm).snd).prodMk
        (((hb.comp πm).mul (ih.comp πm).fst).sub (measurable_const.mul (ih.comp πm).snd))
    let A := {x : (Ω × ℝ) × ℝ | 0 < x.2 ∧ x.2 ≤ x.1.2}
    let B := {x : (Ω × ℝ) × ℝ | x.1.2 < x.2 ∧ x.2 ≤ 0}
    have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    have hB : MeasurableSet B := (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
    have h := ((hF.indicator hA).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub
      ((hF.indicator hB).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    convert h using 1
    funext p
    simp only [ordered,intervalIntegral]
    rw [←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc]
    rfl

private theorem measurable_mode {m T κ α : ℝ} (hT : 0 ≤ T) (v L : ℝ) (d : ℕ)
    (n : UV.SectorPlane.OrderedHopWinding) :
    Measurable fun r : RadialHistory T => modeVacuum m T v κ α L d r.val n := by
  let k := UV.SectorPlane.orderedTorusMomentum (fun _ => 2*π/L) n
  let b (r : RadialHistory T) (t : ℝ) := opticalHop v κ α d k (r.val t)
  have hm : Measurable (Function.uncurry b) := by
    have he : Continuous (fun x : RadialHistory T × ℝ => x.1.val x.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    dsimp [Function.uncurry,b,opticalHop]
    exact measurable_const.mul ((measurable_const.mul (he.measurable.pow measurable_const)).mul measurable_const).neg.exp
  have hc (r : RadialHistory T) : ContinuousOn (b r) (Icc 0 T) := by
    have p := r.val.continuous.continuousOn.rpow_const (p := α) fun t ht => Or.inl (r.property t ht).ne'
    exact continuousOn_const.mul (continuous_exp.comp_continuousOn ((continuousOn_const.mul p).mul continuousOn_const).neg)
  change Measurable (fun r : RadialHistory T => (timeOrderedSlot m (b r) T).1)
  suffices hz : Measurable (fun r : RadialHistory T => timeOrderedSlot m (b r) T) from hz.fst
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (f := fun s r => ∑ i ∈ s, ordered m (b r) i T)
  · intro s
    apply Finset.measurable_sum
    intro i _
    exact Measurable.of_uncurry_right (f := fun r t => ordered m (b r) i t)
      (y := T) (measurable_ordered hm m i)
  · apply tendsto_pi_nhds.mpr
    intro r
    obtain ⟨_,hd⟩ := continuous_pair_evolution (m := m) hT (hc r)
    exact (hd T (right_mem_Icc.mpr hT)).1.hasSum

/-- The infinite mode product is Borel in the radial history. -/
theorem measurable_pathVacuum {m T κ α L : ℝ} (hm : 0 < m) (hT : 0 ≤ T) (hk : 0 < κ)
    (ha : 0 < α) (hL : 1 ≤ L) (v : ℝ) (d : ℕ) :
    Measurable (pathVacuum m T v κ α L d) := by
  obtain ⟨_,_,prod⟩ := positive_path_product hm hT hk ha v d
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset UV.SectorPlane.OrderedHopWinding))
    (f := fun s r => ∏ n ∈ s, modeVacuum m T v κ α L d r.val n)
  · intro s
    exact Finset.measurable_prod _ fun n _ => measurable_mode hT v L d n
  · apply tendsto_pi_nhds.mpr
    intro r
    obtain ⟨ε,hε,h1,hmin⟩ := positive_min hT r
    obtain ⟨_,_,hp,_⟩ := prod hε h1 hL r.val r.val.continuous.continuousOn hmin
    exact hp.multipliable.hasProd


private theorem pathVacuum_one_le {m T κ α L : ℝ} (hm : 0 < m) (hT : 0 ≤ T) (hk : 0 < κ)
    (ha : 0 < α) (hL : 1 ≤ L) (v : ℝ) (d : ℕ) (r : RadialHistory T) :
    1 ≤ pathVacuum m T v κ α L d r := by
  obtain ⟨_,_,prod⟩ := positive_path_product hm hT hk ha v d
  obtain ⟨ε,hε,h1,hmin⟩ := positive_min hT r
  obtain ⟨_,hx,hp,_⟩ := prod hε h1 hL r.val r.val.continuous.continuousOn hmin
  rw [pathVacuum,hp.tprod_eq]
  exact one_le_exp (tsum_nonneg fun n => log_nonneg (hx n))

/-- The unweighted path law puts positive mass on arbitrarily thin fixed
annuli at the tip. This condition contains no dependence on spatial volume. -/
def HasTipAnnuli {T : ℝ} (μ : Measure (RadialHistory T)) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ 0 < μ.real (annularHistory T δ)

/-- For any fixed desired pressure slope, paths in one sufficiently small
fixed annulus give a larger exponential slope at all volumes L³, L ≥ 1. -/
theorem vacuum_exponential_lower {m T κ α v : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hk : 0 < κ) (ha : 0 < α) (hv : v ≠ 0) (d : ℕ) (μ : Measure (RadialHistory T))
    [IsProbabilityMeasure μ] (hs : HasTipAnnuli μ) (A : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ {L : ℝ}, 1 ≤ L →
      Integrable (pathVacuum m T v κ α L d) μ →
      exp (A*L^3) * a ≤ ∫ r, pathVacuum m T v κ α L d r ∂μ := by
  obtain ⟨c,hc,gain⟩ := full_annular_vacuum hm hT hv hk ha d
  let Q := max (max 1 (4*π)) (A/c)
  have hQ : 1 ≤ Q := (le_max_left ..).trans (le_max_left ..)
  have qpos : 0 < Q := zero_lt_one.trans_le hQ
  have hp : 4*π ≤ Q := (le_max_right ..).trans (le_max_left ..)
  have hAc : A ≤ c*Q := by
    calc
      A = c*(A/c) := by field_simp
      _ ≤ c*Q := mul_le_mul_of_nonneg_left (le_max_right ..) hc.le
  let ρ := Q^(-2/α)
  obtain ⟨δ,hd,hδρ,hmass⟩ := hs ρ (rpow_pos_of_pos qpos _)
  let K := δ^(-α/2)
  have h1 : δ ≤ 1 := hδρ.trans (rpow_le_one_of_one_le_of_nonpos hQ (div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le))
  have hK : Q ≤ K := by
    have eq : ρ^(-α/2) = Q := by
      rw [show ρ = Q^(-2/α) by rfl, ←rpow_mul qpos.le, show (-2/α)*(-α/2)=1 by field_simp, rpow_one]
    exact eq ▸ rpow_le_rpow_of_nonpos hd hδρ (by linarith : -α/2≤0)
  have K1 := hQ.trans hK
  have powK : K ≤ K^(3+d) := by
    simpa only [pow_one] using (pow_le_pow_right₀ K1 (by omega : 1 ≤ 3+d))
  refine ⟨_,hmass,?_⟩
  intro L hL hi
  have hpL : 2*(2*π/L) ≤ K := by
    have := div_le_self (by positivity : 0 ≤ 2*π) hL
    linarith [hp.trans hK]
  have hshell (r : RadialHistory T) (hr : r ∈ annularHistory T δ) :
      exp (A*L^3) ≤ pathVacuum m T v κ α L d r := by
    have H := gain hL hd h1 hpL r.val r.val.continuous.continuousOn hr
    have hlpos := pathVacuum_one_le hm hT.le hk ha hL v d r
    apply (le_log_iff_exp_le (zero_lt_one.trans_le hlpos)).mp
    refine le_trans ?_ H
    calc
      A*L^3 ≤ (c*K^(3+d))*L^3 := mul_le_mul_of_nonneg_right
        (hAc.trans (mul_le_mul_of_nonneg_left (hK.trans powK) hc.le)) (by positivity)
      _ = _ := by ring
  exact (setIntegral_ge_of_const_le (closed_annularHistory T δ).measurableSet (measure_ne_top μ (annularHistory T δ)) hshell
    hi.integrableOn).trans (setIntegral_le_integral hi (ae_of_all _ fun r =>
      zero_le_one.trans (pathVacuum_one_le hm hT.le hk ha hL v d r)))

/-- The normalized vacuum logarithm per unit volume diverges along expanding
cubes. Only positive small-annulus mass and finite-volume integrability are
needed for this qualitative conclusion. -/
theorem superextensive_vacuum {m T κ α v : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hk : 0 < κ) (ha : 0 < α) (hv : v ≠ 0) (d : ℕ) (μ : Measure (RadialHistory T))
    [IsProbabilityMeasure μ] (hs : HasTipAnnuli μ)
    (hfin : ∀ L : ℝ, 1 ≤ L → Integrable (pathVacuum m T v κ α L d) μ) :
    Tendsto (fun L : ℝ => log (∫ r, pathVacuum m T v κ α L d r ∂μ)/L^3) atTop atTop := by
  apply tendsto_atTop.mpr
  intro A
  obtain ⟨a,ha0,low⟩ := vacuum_exponential_lower hm hT hk ha hv d μ hs (A+1)
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_pow_atTop (by decide : (3:ℕ)≠0)).eventually_ge_atTop (-log a)] with L hL hl
  have p : 0 < exp ((A+1)*L^3) * a := mul_pos (exp_pos _) ha0
  have H := log_le_log p (low hL (hfin L hL))
  rw [log_mul (exp_pos _).ne' ha0.ne',log_exp] at H
  apply (le_div_iff₀ (by positivity : 0<L^3)).mpr
  linarith

/-- For every epsilon in (0,1], the tilted probability of staying above
epsilon is at most exp(-V) at sufficiently large volume V=L³. -/
theorem normalized_mass_away {m T κ α v ε : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hk : 0 < κ) (ha : 0 < α) (hv : v ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (d : ℕ) (μ : Measure (RadialHistory T)) [IsProbabilityMeasure μ] (hs : HasTipAnnuli μ)
    (hfin : ∀ L : ℝ, 1 ≤ L → Integrable (pathVacuum m T v κ α L d) μ) :
    ∀ᶠ L : ℝ in atTop,
      (∫ r in aboveRadius T ε, pathVacuum m T v κ α L d r ∂μ) /
        (∫ r, pathVacuum m T v κ α L d r ∂μ) ≤ exp (-(L^3)) := by
  obtain ⟨C,_,bd⟩ := positive_path_product hm hT.le hk ha v d
  let B := T*C*ε^(-((3+(d:ℝ))*α/2))
  have g := superextensive_vacuum hm hT hk ha hv d μ hs hfin
  filter_upwards [eventually_ge_atTop (1:ℝ),g.eventually_ge_atTop (B+1)] with L hL hlarge
  let F := pathVacuum m T v κ α L d
  have posZ : 0 < ∫ r, F r ∂μ := by
    have one : ∫ _ : RadialHistory T, (1:ℝ) ∂μ ≤ ∫ r, F r ∂μ :=
      integral_mono (integrable_const 1) (hfin L hL) (pathVacuum_one_le hm hT.le hk ha hL v d)
    exact zero_lt_one.trans_le (by simpa using one : (1:ℝ)≤∫ r, F r ∂μ)
  have point (r : RadialHistory T) (hr : r ∈ aboveRadius T ε) : F r ≤ exp (B*L^3) := by
    have h := (bd hε h1 hL r.val r.val.continuous.continuousOn hr).2.2.2
    apply (log_le_iff_le_exp (zero_lt_one.trans_le (pathVacuum_one_le hm hT.le hk ha hL v d r))).mp
    apply h.trans_eq
    dsimp [B]
    ring
  have upper : ∫ r in aboveRadius T ε, F r ∂μ ≤ exp (B*L^3) := by
    have H := setIntegral_mono_on (hfin L hL).integrableOn (integrable_const _).integrableOn
      (closed_aboveRadius ..).measurableSet point
    rw [setIntegral_const,smul_eq_mul] at H
    exact H.trans (mul_le_of_le_one_left (exp_pos _).le measureReal_le_one)
  have large := (le_div_iff₀ (by positivity : 0<L^3)).mp hlarge
  apply (div_le_iff₀ posZ).mpr
  apply upper.trans
  calc
    exp (B*L^3) = exp (-(L^3)) * exp ((B+1)*L^3) := by rw [←exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_log_iff_exp_le posZ).mp large) (exp_pos _).le


/-- Dirichlet trial restricted to the killed radial interval [δ,2δ]. -/
def annulusTrial (δ r : ℝ) := (r/δ-1)*(2-r/δ)

theorem annulus_trial_endpoints {δ : ℝ} (hd : 0 < δ) :
    annulusTrial δ δ = 0 ∧ annulusTrial δ (2*δ) = 0 ∧
    ∀ r ∈ Icc δ (2*δ), annulusTrial δ r ∈ Icc 0 1 := by
  constructor
  · simp [annulusTrial,hd.ne']
  constructor
  · simp [annulusTrial,hd.ne']
  · intro r hr
    have l : 1 ≤ r/δ := (le_div_iff₀ hd).mpr (by simpa using hr.1)
    have h : r/δ ≤ 2 := (div_le_iff₀ hd).mpr hr.2
    exact ⟨mul_nonneg (by linarith) (by linarith), (by
      dsimp [annulusTrial]; nlinarith [sq_nonneg (r/δ-3/2)])⟩

private theorem trial_derivative (δ r : ℝ) :
    deriv (annulusTrial δ) r = (3-2*(r/δ))/δ := by
  have a := (hasDerivAt_id r).div_const δ
  have d := (a.sub_const 1).mul (a.const_sub 2)
  convert d.deriv using 1
  dsimp [annulusTrial]
  ring

private theorem scaled_trial {δ : ℝ} (hd : 0 < δ) (j : ℕ) (f : ℝ → ℝ) :
    (∫ r in δ..2*δ, δ^j * f (r/δ)) = δ^(j+1) * ∫ x in (1:ℝ)..2, f x := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div f hd.ne',
    div_self hd.ne',mul_div_cancel_right₀ _ hd.ne',smul_eq_mul,pow_succ,mul_assoc]

/-- The original neutral chart has weight r⁴ dr. The exact squared norm
and radial form of the trial have the annular powers five and three. -/
theorem annulus_trial_forms {δ : ℝ} (hd : 0 < δ) :
    (∫ r in δ..2*δ, r^4*(annulusTrial δ r)^2) = (233/1260:ℝ)*δ^5 ∧
    (∫ r in δ..2*δ, r^4*(deriv (annulusTrial δ) r)^2) = (83/35:ℝ)*δ^3 := by
  let f := fun x : ℝ => x^8-6*x^7+13*x^6-12*x^5+4*x^4
  let g := fun x : ℝ => 4*x^6-12*x^5+9*x^4
  have u (r : ℝ) : r^4*(annulusTrial δ r)^2 = δ^4*f (r/δ) := by
    dsimp [annulusTrial,f]; field_simp; ring
  have v (r : ℝ) : r^4*(deriv (annulusTrial δ) r)^2 = δ^2*g (r/δ) := by
    rw [trial_derivative]
    dsimp [g]; field_simp; ring
  simp_rw [u,v]
  rw [scaled_trial hd,scaled_trial hd]
  have F : (∫ x in (1:ℝ)..2, f x) = 233/1260 := by
    dsimp [f]
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add,
      intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  have G : (∫ x in (1:ℝ)..2, g x) = 83/35 := by
    dsimp [g]
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add,
      intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  rw [F,G]
  constructor <;> ring

/-- For any annular spectral realization of this very trial, Parseval mass
and its form identity give the δ⁵ exp(-C T/δ²) heat lower bound. -/
theorem annulus_trial_heat {ι : Type*} {δ T : ℝ} (hd : 0 < δ) (hT : 0 ≤ T)
    (E w : ι → ℝ) (hE : ∀ i, 0 ≤ E i) (hw : ∀ i, 0 ≤ w i)
    (mass : HasSum w (∫ r in δ..2*δ, r^4*(annulusTrial δ r)^2))
    (energy : HasSum (fun i => E i*w i) (∫ r in δ..2*δ, r^4*(deriv (annulusTrial δ) r)^2)) :
    (233/1260:ℝ)*δ^5*exp (-(2988/233:ℝ)*T/δ^2) ≤ ∑' i, exp (-T*E i)*w i := by
  obtain ⟨M,K⟩ := annulus_trial_forms hd
  rw [M] at mass
  rw [K] at energy
  let a := (233/1260:ℝ)*δ^5
  have apos : 0 < a := by dsimp [a]; positivity
  let p i := w i / a
  have unit : HasSum p 1 := by simpa [p,a,apos.ne'] using mass.div_const a
  have mean : HasSum (fun i => E i*p i) ((2988/233:ℝ)/δ^2) := by
    have H := energy.div_const a
    convert H using 1
    · funext i; dsimp [p]; ring
    · dsimp [a]; field_simp; ring
  have j := UV.CollarEigenmode.discrete_heat_jensen E p hT hE (fun i => div_nonneg (hw i) apos.le)
    unit mean.summable
  rw [mean.tsum_eq] at j
  have ident : (fun i => exp (-T*E i)*p i) = fun i => (exp (-T*E i)*w i)/a := by
    funext i; dsimp [p]; ring
  rw [ident,tsum_div_const] at j
  convert (le_div_iff₀ apos).mp j using 1
  dsimp [a]
  ring_nf


/-- A prefactor a δ⁵ in the heat mass can be absorbed with one constant
in the annular confinement exponent, uniformly down to the tip. -/
theorem absorb_annular_prefactor {a C : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      exp (-B/δ^2) ≤ a*δ^5*exp (-C/δ^2) := by
  let B := |log a|+|C|+6
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro δ hd h1
  have p : 0 < a*δ^5 := mul_pos ha (pow_pos hd 5)
  rw [←exp_log p,←exp_add]
  apply exp_le_exp.mpr
  rw [log_mul ha.ne' (pow_pos hd _).ne',log_pow]
  have logD : -log δ ≤ δ⁻¹ := by
    rw [←log_inv]
    linarith [log_le_sub_one_of_pos (inv_pos.mpr hd)]
  have low : -|log a| ≤ log a := neg_abs_le _
  have B1 : |log a| * δ^2 ≤ |log a| :=
    mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hd.le h1)
  have delta := mul_le_mul_of_nonneg_right logD (sq_nonneg δ)
  have invcancel : δ⁻¹ * δ^2=δ := by field_simp
  rw [invcancel] at delta
  apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
  have high : -C/δ^2*δ^2 = -C := div_mul_cancel₀ _ (pow_pos hd 2).ne'
  dsimp [B]
  rw [add_mul,high]
  nlinarith [mul_le_mul_of_nonneg_right low (sq_nonneg δ),le_abs_self C]

/-- The δ⁻² confinement cost combined with the true optical product yields
the proposed lower volume power, including the noninteger scalar exponents.
The heat law only enters via its small-annulus probability estimate. -/
theorem sharp_vacuum_lower_of_annular_mass {m T κ α v : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hk : 0 < κ) (ha : 0 < α) (hv : v ≠ 0) (d : ℕ)
    (hs : ((3+(d:ℝ))*α/2) < 2) (μ : Measure (RadialHistory T)) [IsProbabilityMeasure μ]
    {ρ a C : ℝ} (hρ : 0 < ρ) (ha0 : 0 < a)
    (hmass : ∀ δ : ℝ, 0 < δ → δ ≤ ρ → a*δ^5*exp (-C/δ^2) ≤ μ.real (annularHistory T δ))
    (hfin : ∀ L : ℝ, 1 ≤ L → Integrable (pathVacuum m T v κ α L d) μ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ L : ℝ in atTop,
      b*(L^3)^(2/(2-((3+(d:ℝ))*α/2))) ≤ log (∫ r, pathVacuum m T v κ α L d r ∂μ) := by
  let s := (3+(d:ℝ))*α/2
  let β := (2-s)⁻¹
  have hs2 : 0 < 2-s := sub_pos.mpr hs
  have hb : 0 < β := inv_pos.mpr hs2
  obtain ⟨B,hB,absorb⟩ := absorb_annular_prefactor (C := C) ha0
  obtain ⟨c,hc,gain⟩ := full_annular_vacuum hm hT hv hk ha d
  let A := (B+1)/c
  have hA : 0 < A := div_pos (by linarith) hc
  let R (L : ℝ) := (L^3/A)^β
  have Rtop : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop hb).comp ((tendsto_pow_atTop (by decide : (3:ℕ)≠0)).atTop_div_const hA)
  refine ⟨(A^(2/(2-s)))⁻¹,inv_pos.mpr (rpow_pos_of_pos hA _),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4*π),
    Rtop.eventually_ge_atTop 1, Rtop.eventually_ge_atTop ρ⁻¹] with L hL hp hR hRρ
  let δ := (R L)⁻¹
  have hR0 := zero_lt_one.trans_le hR
  have hd : 0 < δ := inv_pos.mpr hR0
  have h1 : δ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hdρ : δ ≤ ρ := by simpa [δ] using inv_anti₀ (inv_pos.mpr hρ) hRρ
  let K := δ^(-α/2)
  have K1 : 1 ≤ K := one_le_rpow_of_pos_of_le_one_of_nonpos hd h1 (by linarith)
  have hpL : 2*(2*π/L) ≤ K := by
    apply le_trans _ K1
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (zero_lt_one.trans_le hL)).mpr
    linarith
  let F := pathVacuum m T v κ α L d
  have onann (r : RadialHistory T) (hr : r ∈ annularHistory T δ) :
      exp (c*L^3*K^(3+d)) ≤ F r :=
    (le_log_iff_exp_le (zero_lt_one.trans_le (pathVacuum_one_le hm hT.le hk ha hL v d r))).mp
      (gain hL hd h1 hpL r.val r.val.continuous.continuousOn hr)
  have lower := (setIntegral_ge_of_const_le (closed_annularHistory T δ).measurableSet
    (measure_ne_top μ _) onann (hfin L hL).integrableOn).trans
      (setIntegral_le_integral (hfin L hL) (ae_of_all _ fun r =>
        zero_le_one.trans (pathVacuum_one_le hm hT.le hk ha hL v d r)))
  have M := (absorb hd h1).trans (hmass δ hd hdρ)
  have expLow := (mul_le_mul_of_nonneg_left M (exp_pos (c*L^3*K^(3+d))).le).trans lower
  rw [←exp_add] at expLow
  have H := log_le_log (exp_pos _) expLow
  rw [log_exp] at H
  have scale : (R L)^(2-s)=L^3/A := by
    dsimp [R]
    rw [←rpow_mul (by positivity),show β*(2-s)=1 from inv_mul_cancel₀ hs2.ne',rpow_one]
  have Kexp : K^(3+d)=(R L)^s := by
    dsimp [K,δ]
    rw [inv_rpow hR0.le, ←rpow_neg hR0.le, ←rpow_mul_natCast hR0.le]
    congr 1
    dsimp [s]; push_cast; ring
  have volE : L^3*(R L)^s = A*(R L)^2 := by
    rw [show L^3=A*((R L)^(2-s)) by rw [scale]; field_simp, mul_assoc,←rpow_add hR0]
    norm_num
  have cost : -B/δ^2 = -B*(R L)^2 := by dsimp [δ]; field_simp
  have expnet : c*L^3*K^(3+d)+ -B/δ^2 = (R L)^2 := by
    rw [Kexp,mul_assoc,volE,cost]
    dsimp [A]
    field_simp
    ring
  rw [expnet] at H
  apply le_trans (le_of_eq ?_) H
  change (A^(2/(2-s)))⁻¹ * (L^3)^(2/(2-s))= ((L^3/A)^β)^2
  rw [←rpow_mul_natCast (by positivity), show β * (2:ℕ) = 2/(2-s) by dsimp [β]; ring,
    div_rpow (by positivity) hA.le]
  ring


/-- The full vacuum product costs at most the integral of the instantaneous
lattice budget along one path. No supremum in time is taken. -/
theorem occupation_log_bound {m T κ α : ℝ} (hm : 0 < m) (hT : 0 ≤ T) (hk : 0 < κ)
    (ha : 0 < α) (v : ℝ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ r : RadialHistory T,
      (∀ t ∈ Icc 0 T, r.val t ≤ 1) →
      log (pathVacuum m T v κ α L d r) ≤
        ∫ t in (0:ℝ)..T, C*L^3*(r.val t)^(-((3+(d:ℝ))*α/2)) := by
  obtain ⟨C,hC,cost⟩ := radius_hop_sum hk ha v d
  obtain ⟨_,_,prod⟩ := positive_path_product hm hT hk ha v d
  refine ⟨C,hC,?_⟩
  intro L hL r hmax
  obtain ⟨ε,hε,h1,hmin⟩ := positive_min hT r
  obtain ⟨hsum,_,hp,_⟩ := prod hε h1 hL r.val r.val.continuous.continuousOn hmin
  rw [pathVacuum,hp.tprod_eq,log_exp]
  apply le_of_tendsto hsum.hasSum
  apply Eventually.of_forall
  intro S
  let b (n : UV.SectorPlane.OrderedHopWinding) (t : ℝ) :=
    opticalHop v κ α d (UV.SectorPlane.orderedTorusMomentum (fun _ => 2*π/L) n) (r.val t)
  have ct (n) : ContinuousOn (b n) (Icc 0 T) := by
    have pr := r.val.continuous.continuousOn.rpow_const (p := α) fun t ht => Or.inl (r.property t ht).ne'
    exact continuousOn_const.mul (continuous_exp.comp_continuousOn
      ((continuousOn_const.mul pr).mul continuousOn_const).neg)
  have pn (n t) : 0 ≤ b n t := by dsimp [b,opticalHop]; positivity
  have ex := Finset.sum_le_sum (s := S) (fun n _ =>
    (timeOrdered_vacuum_bounds hm hT (B := 0) le_rfl (ct n) (fun t _ => pn n t)).2)
  apply ex.trans
  rw [←intervalIntegral.integral_finset_sum (fun n _ => (ct n).intervalIntegrable_of_Icc hT)]
  have cr := r.val.continuous.continuousOn.rpow_const (p := -((3+(d:ℝ))*α/2))
    fun t ht => Or.inl (r.property t ht).ne'
  apply intervalIntegral.integral_mono_on hT
    ((continuousOn_finset_sum _ (fun n _ => ct n)).intervalIntegrable_of_Icc hT)
    ((continuousOn_const.mul cr).intervalIntegrable_of_Icc hT)
  intro t ht
  obtain ⟨hS,hB⟩ := cost hL (r.property t ht) (hmax t ht)
  exact (hS.sum_le_tsum S (fun i _ => pn i t)).trans hB

/-- Absorption of the instantaneous r⁻ˢ singularity at the prescribed Hardy
coefficient. The remainder has the manuscript's volume power 2/(2-s). -/
theorem hardy_volume_absorption {s η : ℝ} (hs : 0 < s) (hs2 : s < 2)
    (hη : 0 < η) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {V r : ℝ}, 0 < V → 0 < r →
      C*V*r^(-s) ≤ η/r^2 + D*V^(2/(2-s)) := by
  let p := 2/s
  let q := 2/(2-s)
  have hp : 0 < p := div_pos (by norm_num) hs
  have hq : 0 < q := div_pos (by norm_num) (sub_pos.mpr hs2)
  have pq : p.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(lt_div_iff₀ hs).mpr (by linarith),?_⟩
    dsimp [p,q]; rw [inv_div,inv_div]; ring
  let a := (η*p)^p⁻¹
  have hap : 0 < a := rpow_pos_of_pos (mul_pos hη hp) _
  let D := (C/a)^q/q
  refine ⟨D,div_nonneg (rpow_nonneg (div_nonneg hC hap.le) _) hq.le,?_⟩
  intro V r hV hr
  have h := young_inequality_of_nonneg (mul_nonneg hap.le (rpow_nonneg hr.le (-s)))
    (mul_nonneg (div_nonneg hC hap.le) hV.le) pq
  have A : a^p=η*p := by
    dsimp [a]
    rw [←rpow_mul (mul_pos hη hp).le,inv_mul_cancel₀ hp.ne',rpow_one]
  have X : (r^(-s))^p=(r^2)⁻¹ := by
    rw [←rpow_mul hr.le,show -s*p = -(2:ℝ) by dsimp [p]; field_simp, rpow_neg hr.le,rpow_two]
  rw [mul_rpow hap.le (rpow_nonneg hr.le _),A,X,mul_rpow (div_nonneg hC hap.le) hV.le] at h
  calc
    C*V*r^(-s) = a*r^(-s)*(C/a*V) := by field_simp
    _ ≤ _ := h
    _ = _ := by dsimp [D,q]; field_simp

/-- The unweighted Hardy occupation moment refers only to the radial law.
Its finiteness at one positive coefficient controls the interacting finite
volume normalization and the sharp upper exponent, uniformly in the cube. -/
theorem sharp_vacuum_upper_of_hardy {m T κ α v η : ℝ} (hm : 0 < m) (hT : 0 ≤ T)
    (hk : 0 < κ) (ha : 0 < α) (hη : 0 < η) (d : ℕ)
    (hs : ((3+(d:ℝ))*α/2) < 2) (μ : Measure (RadialHistory T)) [IsProbabilityMeasure μ]
    (hcap : ∀ᵐ r ∂μ, ∀ t ∈ Icc 0 T, r.val t ≤ 1)
    (hHardy : Integrable (fun r : RadialHistory T => exp (∫ t in (0:ℝ)..T, η/(r.val t)^2)) μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L : ℝ}, 1 ≤ L →
      Integrable (pathVacuum m T v κ α L d) μ ∧
      log (∫ r, pathVacuum m T v κ α L d r ∂μ) ≤ B*(L^3)^(2/(2-((3+(d:ℝ))*α/2))) := by
  let s := (3+(d:ℝ))*α/2
  let q := 2/(2-s)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hq : 0 < q := div_pos (by norm_num) (sub_pos.mpr hs)
  obtain ⟨C,hC,path⟩ := occupation_log_bound hm hT hk ha v d
  obtain ⟨D,hD,absorb⟩ := hardy_volume_absorption hs0 hs hη hC
  let J (r : RadialHistory T) := ∫ t in (0:ℝ)..T, η/(r.val t)^2
  let H := ∫ r, exp (J r) ∂μ
  have hH : 1 ≤ H := by
    have ee := integral_mono (integrable_const (1:ℝ)) hHardy (fun r => one_le_exp
      (intervalIntegral.integral_nonneg hT (fun t _ => by positivity)))
    simpa [H,J] using ee
  refine ⟨T*D+|log H|+1,by positivity,?_⟩
  intro L hL
  let V := L^3
  let F := pathVacuum m T v κ α L d
  have V1 : 1 ≤ V := one_le_pow₀ hL
  have vp := zero_lt_one.trans_le V1
  have Q1 : 1 ≤ V^q := one_le_rpow V1 hq.le
  have maj : ∀ᵐ r ∂μ, F r ≤ exp (T*D*V^q)*exp (J r) := by
    filter_upwards [hcap] with r hmax
    have hb := path hL r hmax
    have cp := r.val.continuous.continuousOn.rpow_const (p := -s) fun t ht => Or.inl (r.property t ht).ne'
    have cJ : ContinuousOn (fun t => η/(r.val t)^2) (Icc 0 T) :=
      continuousOn_const.div (r.val.continuous.pow _).continuousOn fun t ht => (pow_pos (r.property t ht) 2).ne'
    have cr := ((continuousOn_const (c := C*V)).mul cp).intervalIntegrable_of_Icc hT (μ := volume)
    have cj := cJ.intervalIntegrable_of_Icc hT (μ := volume)
    have cd := intervalIntegrable_const (c := D*V^q) (a := 0) (b := T) (μ := volume)
    have bound := intervalIntegral.integral_mono_on hT cr (cj.add cd) (fun t ht =>
      absorb vp (r.property t ht))
    rw [intervalIntegral.integral_add cj cd,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at bound
    rw [←exp_add]
    apply (log_le_iff_le_exp (zero_lt_one.trans_le (pathVacuum_one_le hm hT hk ha hL v d r))).mp
    exact (hb.trans bound).trans_eq (by dsimp [J]; ring)
  have hI := hHardy.const_mul (exp (T*D*V^q))
  have fint : Integrable F μ := hI.mono' (measurable_pathVacuum hm hT hk ha hL v d).aestronglyMeasurable (by
    filter_upwards [maj] with r hi
    rw [Real.norm_of_nonneg (zero_le_one.trans (pathVacuum_one_le hm hT hk ha hL v d r))]
    exact hi)
  refine ⟨fint,?_⟩
  have HZ : 1 ≤ ∫ r, F r ∂μ := by
    simpa using integral_mono (integrable_const 1) fint (pathVacuum_one_le hm hT hk ha hL v d)
  have maxZ := integral_mono_ae fint hI maj
  rw [integral_const_mul] at maxZ
  have logZ := log_le_log (zero_lt_one.trans_le HZ) maxZ
  change _ ≤ log (exp (T*D*V^q)*H) at logZ
  rw [log_mul (exp_pos _).ne' (zero_lt_one.trans_le hH).ne',log_exp] at logZ
  apply logZ.trans
  change T*D*V^q+log H ≤ (T*D+|log H|+1)*V^q
  nlinarith [le_abs_self (log H),mul_le_mul_of_nonneg_left Q1 (abs_nonneg (log H))]


/-- The neutral quartic chart itself controls the inverse-square potential.
A polynomial cutoff in the completed square kills the integration-by-parts
boundary term at the outer endpoint even for a nonzero outer trace. -/
theorem quartic_radial_hardy {u du : ℝ → ℝ} (hu : Continuous u) (hc : Continuous du)
    (hu' : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt u (du r) r) :
    (9/4:ℝ)*(∫ r in (0:ℝ)..1, r^2*(u r)^2) ≤
      (∫ r in (0:ℝ)..1, r^4*(du r)^2)+(21/4:ℝ)*(∫ r in (0:ℝ)..1, r^4*(u r)^2) := by
  let P (r : ℝ) := (r^3-r^5)*(u r)^2
  let D (r : ℝ) := (3*r^2-5*r^4)*(u r)^2 + (r^3-r^5)*2*u r*du r
  have cD : Continuous D := by dsimp [D]; fun_prop
  have derivP (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt P (D r) r := by
    have h := ((hasDerivAt_pow 3 r).sub (hasDerivAt_pow 5 r)).mul ((hu' r hr).pow 2)
    convert h using 1
    dsimp [D]; ring
  have zero : (∫ r in (0:ℝ)..1, D r)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (fun r hr =>
      derivP r (by simpa [uIcc_of_le (zero_le_one : (0:ℝ)≤1)] using hr)) (cD.intervalIntegrable _ _)]
    norm_num [P]
  let f (r : ℝ) := 9/4*r^2*(u r)^2
  let a (r : ℝ) := r^4*(du r)^2
  let b (r : ℝ) := 21/4*(r^4*(u r)^2)
  let c (r : ℝ) := 3/2*D r
  have cf : Continuous f := by dsimp [f]; fun_prop
  have ca : Continuous a := by dsimp [a]; fun_prop
  have cb : Continuous b := by dsimp [b]; fun_prop
  have cc : Continuous c := continuous_const.mul cD
  have pt (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : f r ≤ a r+b r+c r := by
    have hs := sq_nonneg (r^2*du r+(3/2:ℝ)*(r-r^3)*u r)
    have h6 : 0≤(r^4*(1-r^2))*(u r)^2 := mul_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2))) (sq_nonneg _)
    dsimp [f,a,b,c,D]
    nlinarith only [hs,h6]
  have bound := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0:ℝ)≤1)
    (cf.intervalIntegrable _ _) (((ca.add cb).add cc).intervalIntegrable _ _) pt
  rw [intervalIntegral.integral_add ((ca.add cb).intervalIntegrable _ _) (cc.intervalIntegrable _ _),
    intervalIntegral.integral_add (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)] at bound
  dsimp only [f,a,b,c] at bound
  simp_rw [mul_assoc (9/4:ℝ),intervalIntegral.integral_const_mul,zero,mul_zero,add_zero] at bound
  exact bound


/-- The two estimates on the unweighted law imply both the complete optical
volume power and the vanishing of the normalized mass above each fixed
positive radius. The law and the positive coefficients are independent of L. -/
theorem optical_volume_law {m T κ α v η : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hk : 0 < κ) (ha : 0 < α) (hη : 0 < η) (hv : v ≠ 0) (d : ℕ)
    (hs : ((3+(d:ℝ))*α/2) < 2) (μ : Measure (RadialHistory T)) [IsProbabilityMeasure μ]
    (hcap : ∀ᵐ r ∂μ, ∀ t ∈ Icc 0 T, r.val t ≤ 1)
    (hHardy : Integrable (fun r : RadialHistory T => exp (∫ t in (0:ℝ)..T, η/(r.val t)^2)) μ)
    {ρ a C : ℝ} (hρ : 0 < ρ) (ha0 : 0 < a)
    (hmass : ∀ δ : ℝ, 0 < δ → δ ≤ ρ → a*δ^5*exp (-C/δ^2) ≤ μ.real (annularHistory T δ)) :
    let F := fun L => pathVacuum m T v κ α L d
    let Z := fun L => ∫ r, F L r ∂μ
    let power := 2/(2-((3+(d:ℝ))*α/2))
    (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ L : ℝ in atTop,
      b*(L^3)^power ≤ log (Z L) ∧ log (Z L) ≤ B*(L^3)^power) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun L => (∫ r in aboveRadius T ε, F L r ∂μ)/Z L) atTop (𝓝 0) := by
  intro F Z power
  obtain ⟨B,hB,upper⟩ := sharp_vacuum_upper_of_hardy (v := v) hm hT.le hk ha hη d hs μ hcap hHardy
  have fint (L : ℝ) (hL : 1 ≤ L) := (upper hL).1
  obtain ⟨b,hb,lower⟩ := sharp_vacuum_lower_of_annular_mass hm hT hk ha hv d hs μ hρ ha0 hmass fint
  constructor
  · refine ⟨b,B,hb,hB,?_⟩
    filter_upwards [lower,eventually_ge_atTop (1:ℝ)] with L hl hL
    exact ⟨hl,(upper hL).2⟩
  intro ε he
  have ann : HasTipAnnuli μ := by
    intro R hR
    let δ := min R ρ
    have hd := lt_min hR hρ
    exact ⟨δ,hd,min_le_left ..,(show 0 < a*δ^5*exp (-C/δ^2) by positivity).trans_le
      (hmass δ hd (min_le_right ..))⟩
  have low := normalized_mass_away hm hT hk ha hv (lt_min he zero_lt_one) (min_le_right ε 1) d μ ann fint
  have nn (L : ℝ) (hL : 1 ≤ L) (r : RadialHistory T) : 0 ≤ F L r :=
    zero_le_one.trans (pathVacuum_one_le hm hT.le hk ha hL v d r)
  have posZ (L : ℝ) (hL : 1 ≤ L) : 0 ≤ Z L := integral_nonneg (nn L hL)
  apply squeeze_zero' _ _ (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (by decide : (3:ℕ)≠0)))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    exact div_nonneg (integral_nonneg (nn L hL)) (posZ L hL)
  · filter_upwards [eventually_ge_atTop (1:ℝ), low] with L hL hlow
    apply le_trans _ hlow
    apply div_le_div_of_nonneg_right _ (posZ L hL)
    apply setIntegral_mono_set (fint L hL).integrableOn (ae_of_all _ (nn L hL))
    exact Eventually.of_forall fun r hr t ht => (min_le_left ..).trans (hr t ht)

end UV.OpticalPairVolume
