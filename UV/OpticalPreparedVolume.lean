import UV.OpticalVacuumTensor

/-! Remove the finite Fock cutoff under the actual prepared path law.
Every fixed positive spin multiplicity has the same sharp volume power. -/
noncomputable section
namespace UV.OpticalPairVolume.Tensor
open MeasureTheory Real Set Filter UV.SectorPlane
open scoped Topology
open private positive_min measurable_mode pathVacuum_one_le from UV.OpticalVolumeRadial
variable {m T v κ α L : ℝ} {N : ℕ}

theorem no_hopping (hm : 0<m) (hT : 0≤T) (κ α L : ℝ) (d N : ℕ)
    (s : Finset OrderedHopWinding) (r : RadialHistory T) :
    cutoff m 0 κ α L d N s r = 1 := by
  have e : frozenVacuum m 0 T = 1 := by
    have he : slotEnergy m 0 = m := by simp [slotEnergy, sqrt_sq hm.le]
    rw [frozenVacuum,he,div_self hm.ne',one_mul,cosh_add_sinh,←exp_add]
    simp
  obtain ⟨low,high⟩ := timeOrdered_vacuum_bounds hm hT (b:=fun _ => 0) (B:=0)
    le_rfl continuousOn_const (fun _ _ => le_rfl)
  rw [e] at low
  have u := (log_le_iff_le_exp (zero_lt_one.trans_le low)).mp high
  simp only [intervalIntegral.integral_zero,exp_zero] at u
  simp [cutoff,modeVacuum,opticalHop,le_antisymm u low]

theorem cutoff_limit (hm : 0<m) (hT : 0≤T) (hk : 0<κ) (ha : 0<α) (hL : 1≤L)
    (v : ℝ) (d N : ℕ) (r : RadialHistory T) :
    Tendsto (fun s => cutoff m v κ α L d N s r) atTop
      (𝓝 (pathVacuum m T v κ α L d r ^ N)) ∧
    ∀ s, 1 ≤ cutoff m v κ α L d N s r ∧ cutoff m v κ α L d N s r ≤ pathVacuum m T v κ α L d r ^ N := by
  obtain ⟨_,_,prod⟩ := positive_path_product hm hT hk ha v d
  obtain ⟨ε,hε,h1,hmin⟩ := positive_min hT r
  obtain ⟨_,hx,hp,_⟩ := prod hε h1 hL r.val r.val.continuous.continuousOn hmin
  let f := modeVacuum m T v κ α L d r.val
  have low (s : Finset OrderedHopWinding) : 1 ≤ ∏ n ∈ s, f n :=
    by
      simpa using Finset.prod_le_prod (s:=s) (f:=fun _ => (1:ℝ)) (g:=f)
        (fun _ _ => zero_le_one) (fun n _ => hx n)
  have tend : Tendsto (fun s : Finset OrderedHopWinding => ∏ n ∈ s, f n) atTop
      (𝓝 (pathVacuum m T v κ α L d r)) := hp.multipliable.hasProd
  refine ⟨tend.pow _,fun s => ⟨one_le_pow₀ (low s),pow_le_pow_left₀
    (zero_le_one.trans (low s)) (ge_of_tendsto tend ?_) N⟩⟩
  filter_upwards [eventually_ge_atTop s] with t ht
  change (∏ n ∈ s,f n) ≤ ∏ n ∈ t,f n
  rw [←Finset.prod_sdiff (show s ⊆ t from ht)]
  exact le_mul_of_one_le_left (zero_le_one.trans (low s)) (low _)

theorem spin_comparison (hm : 0<m) (hT : 0≤T) (hk : 0<κ) (ha : 0<α) (hL : 1≤L)
    (v : ℝ) (d : ℕ) (hN : 0<N) (r : RadialHistory T) :
    pathVacuum m T v κ α L d r ≤ pathVacuum m T v κ α L d r ^ N ∧
    pathVacuum m T v κ α L d r ^ N ≤ pathVacuum m T (N*v) κ α L d r := by
  refine ⟨le_self_pow₀ (pathVacuum_one_le hm hT hk ha hL v d r) hN.ne',?_⟩
  have l := (cutoff_limit hm hT hk ha hL v d N r).1
  have u := (cutoff_limit hm hT hk ha hL (N*v) d 1 r).1
  rw [pow_one] at u
  obtain ⟨_,_,prod⟩ := positive_path_product hm hT hk ha v d
  obtain ⟨ε,hε,h1,hmin⟩ := positive_min hT r
  obtain ⟨_,hx,_,_⟩ := prod hε h1 hL r.val r.val.continuous.continuousOn hmin
  apply le_of_tendsto_of_tendsto l u
  apply Eventually.of_forall
  intro s
  simp only [cutoff,pow_one,←Finset.prod_pow]
  exact Finset.prod_le_prod (fun i _ => pow_nonneg (zero_le_one.trans (hx i)) _)
    (fun i _ => slot_copies hm hT v κ α L d hN r i)

private theorem upper (hm : 0<m) (hT : 0<T) (hk : 0<κ) (ha : 0<α)
    (v : ℝ) (d : ℕ) (hs : (3+(d:ℝ))*α/2 < 2) :
    let μ := neutralContinuousRadialLaw hT
    ∃ B : ℝ, 0<B ∧ ∀ {L : ℝ}, 1≤L →
      Integrable (pathVacuum m T v κ α L d) μ ∧
      log (∫ r, pathVacuum m T v κ α L d r ∂μ) ≤ B*(L^3)^(2/(2-((3+(d:ℝ))*α/2))) := by
  letI := neutral_continuous_radial_probability hT
  exact sharp_vacuum_upper_of_hardy hm hT.le hk ha (by norm_num : (0:ℝ)<2) d hs _
    (neutral_continuous_radial_wall hT) (UV.SeamAngular.seam_neutral_hardy_exponential hT)

theorem spin_integrable (hm : 0<m) (hT : 0<T) (hk : 0<κ) (ha : 0<α) (hL : 1≤L)
    (v : ℝ) (d : ℕ) (hs : (3+(d:ℝ))*α/2 < 2) (hN : 0<N) :
    Integrable (fun r => pathVacuum m T v κ α L d r ^ N) (neutralContinuousRadialLaw hT) := by
  obtain ⟨_,_,bound⟩ := upper hm hT hk ha (N*v) d hs
  refine (bound hL).1.mono' ((measurable_pathVacuum hm hT.le hk ha hL v d).pow_const N).aestronglyMeasurable
    (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (pathVacuum_one_le hm hT.le hk ha hL v d r)) _)]
  exact (spin_comparison hm hT.le hk ha hL v d hN r).2

/-- Any exhaustion of the actual finite Fock cutoffs along the common
stationary path gives the same vacuum normalization, also when tested
on an event, before division by that normalization. -/
theorem integrated_cutoffs (hm : 0<m) (hT : 0<T) (hk : 0<κ) (ha : 0<α) (hL : 1≤L)
    (v : ℝ) (d : ℕ) (hs : (3+(d:ℝ))*α/2 < 2) (hN : 0<N) (A : Set (RadialHistory T)) :
    Tendsto (fun s => ∫ r in A, cutoff m v κ α L d N s r ∂neutralContinuousRadialLaw hT)
      atTop (𝓝 (∫ r in A, pathVacuum m T v κ α L d r ^ N ∂neutralContinuousRadialLaw hT)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun r => pathVacuum m T v κ α L d r ^ N)
  · exact .of_forall fun s => ((Finset.measurable_prod s fun n _ =>
      measurable_mode hT.le v L d n).pow_const N).aestronglyMeasurable
  · refine .of_forall fun s => .of_forall fun r => ?_
    obtain ⟨low,high⟩ := (cutoff_limit hm hT.le hk ha hL v d N r).2 s
    rw [Real.norm_of_nonneg (zero_le_one.trans low)]
    exact high
  · exact (spin_integrable hm hT hk ha hL v d hs hN).integrableOn
  · exact .of_forall fun r => (cutoff_limit hm hT.le hk ha hL v d N r).1


/-- Volume V=L³. Both bounds concern the undivided Fock normalization,
and the probability is under its own normalized positive tilt. -/
theorem common_volume (hm : 0<m) (hT : 0<T) (hk : 0<κ) (ha : 0<α)
    (hv : v≠0) (d : ℕ) (hs : (3+(d:ℝ))*α/2 < 2) (hN : 0<N) :
    let μ := neutralContinuousRadialLaw hT
    let F := fun L r => pathVacuum m T v κ α L d r ^ N
    let Z := fun L => ∫ r, F L r ∂μ
    let power := 2/(2-((3+(d:ℝ))*α/2))
    (∀ L, 1≤L → 0<Z L) ∧
    (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ L : ℝ in atTop,
      b*(L^3)^power ≤ log (Z L) ∧ log (Z L) ≤ B*(L^3)^power) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun L => (∫ r in aboveRadius T ε, F L r ∂μ)/Z L) atTop (𝓝 0) := by
  intro μ F Z power
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability hT
  let f := fun L => pathVacuum m T v κ α L d
  obtain ⟨_,_,uf⟩ := upper hm hT hk ha v d hs
  obtain ⟨B,hB,ug⟩ := upper hm hT hk ha (N*v) d hs
  have int (L : ℝ) (hL : 1≤L) : Integrable (F L) μ := spin_integrable hm hT hk ha hL v d hs hN
  have comp (L : ℝ) (hL : 1≤L) : (∫ r,f L r ∂μ) ≤ Z L :=
    integral_mono (uf hL).1 (int L hL) (fun r => (spin_comparison hm hT.le hk ha hL v d hN r).1)
  have pos (L : ℝ) (hL : 1≤L) : 0 < ∫ r,f L r ∂μ := by
    have one : ∫ _ : RadialHistory T,(1:ℝ) ∂μ ≤ ∫ r,f L r ∂μ :=
      integral_mono (integrable_const 1) (uf hL).1 (pathVacuum_one_le hm hT.le hk ha hL v d)
    exact zero_lt_one.trans_le (by simpa using one : (1:ℝ)≤∫ r,f L r ∂μ)
  have posZ (L : ℝ) (hL : 1≤L) := (pos L hL).trans_le (comp L hL)
  obtain ⟨b,_,hb,_,bd⟩ := (Annuli.prepared_volume_law hm hT hk ha hv d hs).1
  refine ⟨posZ,⟨b,B,hb,hB,?_⟩,?_⟩
  · filter_upwards [bd,eventually_ge_atTop (1:ℝ)] with L hl hL
    refine ⟨hl.1.trans (log_le_log (pos L hL) (comp L hL)),le_trans ?_ (ug hL).2⟩
    exact log_le_log (posZ L hL) (integral_mono (int L hL) (ug hL).1
      (fun r => (spin_comparison hm hT.le hk ha hL v d hN r).2))
  intro ε he
  have ann : HasTipAnnuli μ := by
    obtain ⟨ρ,a,C,hr,h₀,_,mass⟩ := Annuli.annulus_mass hT
    intro R hR
    let δ := min R ρ
    have hd := lt_min hR hr
    exact ⟨δ,hd,min_le_left ..,(show 0<a*δ^5*exp (-C/δ^2) by positivity).trans_le
      (mass δ hd (min_le_right ..))⟩
  obtain ⟨C,_,cap⟩ := positive_path_product hm hT.le hk ha (N*v) d
  let ε' := min ε 1
  let A := T*C*ε'^(-((3+(d:ℝ))*α/2))
  have large := superextensive_vacuum hm hT hk ha hv d μ ann (fun _ hL => (uf hL).1)
  apply squeeze_zero' _ _ (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (by decide : (3:ℕ)≠0)))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    exact div_nonneg (integral_nonneg (fun r => pow_nonneg
      (zero_le_one.trans (pathVacuum_one_le hm hT.le hk ha hL v d r)) N)) (posZ L hL).le
  filter_upwards [eventually_ge_atTop (1:ℝ),large.eventually_ge_atTop (A+1)] with L hL hlarge
  have point (r : RadialHistory T) (hr : r ∈ aboveRadius T ε) : F L r ≤ exp (A*L^3) := by
    refine (spin_comparison hm hT.le hk ha hL v d hN r).2.trans ?_
    have h := (cap (lt_min he zero_lt_one) (min_le_right ε 1) hL r.val r.val.continuous.continuousOn
      (fun t ht => (min_le_left ..).trans (hr t ht))).2.2.2
    apply (log_le_iff_le_exp (zero_lt_one.trans_le (pathVacuum_one_le hm hT.le hk ha hL (N*v) d r))).mp
    apply h.trans_eq
    dsimp [A,ε']
    ring
  have hi := setIntegral_mono_on (int L hL).integrableOn (integrable_const _).integrableOn
    (closed_aboveRadius ..).measurableSet point
  rw [setIntegral_const,smul_eq_mul] at hi
  apply (div_le_iff₀ (posZ L hL)).mpr
  refine (hi.trans (mul_le_of_le_one_left (exp_pos _).le measureReal_le_one)).trans ?_
  have hf := (le_div_iff₀ (by positivity : 0<L^3)).mp hlarge
  calc
    exp (A*L^3) = exp (-(L^3))*exp ((A+1)*L^3) := by rw [←exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((le_log_iff_exp_le (pos L hL)).mp hf).trans (comp L hL)) (exp_pos _).le

theorem derivative_spin_volume (hm : 0<m) (hT : 0<T) (hk : 0<κ) (hv : v≠0) (hN : 0<N) :
    ∃ b B : ℝ, 0<b ∧ 0<B ∧ ∀ᶠ L : ℝ in atTop,
      let Z := ∫ r, pathVacuum m T v κ (2/3) L 1 r ^ N ∂neutralContinuousRadialLaw hT
      b*(L^3)^3 ≤ log Z ∧ log Z ≤ B*(L^3)^3 := by
  have h := (common_volume hm hT hk (by norm_num : (0:ℝ)<2/3) hv 1 (by norm_num) hN).2.1
  norm_num at h ⊢
  exact h

end UV.OpticalPairVolume.Tensor
