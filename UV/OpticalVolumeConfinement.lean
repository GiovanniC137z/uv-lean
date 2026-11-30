import UV.OpticalVolumeHeatLaw
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Small-annulus confinement from the actual free Gaussian time slices.
The sine lobe is zero outside its Dirichlet interval. A one-step
minorization uses the symmetric second moment of each step. -/

noncomputable section
namespace UV.OpticalPairVolume
open Real Set MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal

/-- The nonnegative first sine lobe, extended by zero on both sides. -/
def lobe : ℝ → ℝ := (Icc 0 π).indicator sin

private theorem lobe_bounds (θ : ℝ) : lobe θ ∈ Icc 0 1 := by
  by_cases h : θ ∈ Icc 0 π
  · simpa [lobe,indicator_of_mem h] using
      (show sin θ ∈ Icc 0 1 from ⟨sin_nonneg_of_nonneg_of_le_pi h.1 h.2,sin_le_one θ⟩)
  · simp [lobe,indicator_of_notMem h]

private theorem lobe_above_sine {x : ℝ} (h : x ∈ Icc (-π) (2*π)) : sin x ≤ lobe x := by
  by_cases hl : x < 0
  · have ho : x ∉ Icc 0 π := fun e => hl.not_ge e.1
    rw [lobe,indicator_of_notMem ho]
    exact sin_nonpos_of_nonpos_of_neg_pi_le hl.le h.1
  by_cases hr : π < x
  · have ho : x ∉ Icc 0 π := fun e => hr.not_ge e.2
    rw [lobe,indicator_of_notMem ho]
    have H := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hr.le) (by linarith [h.2] : x-π ≤ π)
    simpa [sin_sub] using H
  simp [lobe,indicator_of_mem (show x ∈ Icc 0 π from ⟨not_lt.mp hl,not_lt.mp hr⟩)]

/-- A two-sided displacement loses at most one half of its squared phase,
including jumps across either absorbing boundary. -/
theorem symmetric_lobe_step {θ : ℝ} (ht : θ ∈ Icc 0 π) (z : ℝ) :
    2*lobe θ*(1-z^2/2) ≤ lobe (θ+z)+lobe (θ-z) := by
  by_cases hz : z^2 ≤ 2
  · have hzlt : -π ≤ z ∧ z ≤ π := by
      constructor <;> nlinarith [Real.pi_gt_three,sq_nonneg (z-2),sq_nonneg (z+2)]
    have a := lobe_above_sine (x := θ+z) (by constructor <;> linarith [ht.1,ht.2,hzlt.1,hzlt.2])
    have b := lobe_above_sine (x := θ-z) (by constructor <;> linarith [ht.1,ht.2,hzlt.1,hzlt.2])
    rw [show lobe θ=sin θ from indicator_of_mem ht sin]
    have h := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := z))
      (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
    rw [sin_add] at a
    rw [sin_sub] at b
    nlinarith only [a,b,h]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith [(lobe_bounds θ).1]) (by linarith))
      (add_nonneg (lobe_bounds _).1 (lobe_bounds _).1)

def dirichletLobe (δ x : ℝ) := lobe (π/δ*(x-δ))

private theorem lobe_measurable (δ : ℝ) : Measurable (dirichletLobe δ) :=
  (continuous_sin.measurable.indicator measurableSet_Icc).comp (by fun_prop)

private theorem physical_bounds (δ x : ℝ) : dirichletLobe δ x ∈ Icc 0 1 := lobe_bounds _

private theorem phase_mem {δ x : ℝ} (hd : 0 < δ) (hx : x ∈ Icc δ (2*δ)) :
    π/δ*(x-δ) ∈ Icc 0 π := by
  refine ⟨mul_nonneg (div_pos pi_pos hd).le (sub_nonneg.mpr hx.1),?_⟩
  calc
    _ ≤ π/δ*δ := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (div_pos pi_pos hd).le
    _ = π := div_mul_cancel₀ _ hd.ne'

private theorem lobe_integrable {δ x : ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun z => dirichletLobe δ (x+z)) μ := by
  apply (integrable_const (1:ℝ)).mono' ((lobe_measurable δ).comp (measurable_const.add measurable_id)).aestronglyMeasurable
  filter_upwards with z
  change ‖dirichletLobe δ (x+z)‖ ≤ 1
  rw [Real.norm_of_nonneg (physical_bounds _ _).1]
  exact (physical_bounds _ _).2

/-- For the exact centered Gaussian of variance v, the absorbed one-step
transition is bounded below on its first Dirichlet lobe. -/
theorem gaussian_lobe_lower {δ x : ℝ} (hd : 0 < δ) (hx : x ∈ Icc δ (2*δ)) (v : ℝ≥0) :
    (1-(π/δ)^2*(v:ℝ)/2)*dirichletLobe δ x ≤ ∫ z, dirichletLobe δ (x+z) ∂gaussianReal 0 v := by
  let μ := gaussianReal 0 v
  let f (z : ℝ) := dirichletLobe δ (x+z)
  have hf : Integrable f μ := lobe_integrable _
  have symm : MeasurePreserving (fun z : ℝ => -z) μ μ := ⟨measurable_neg,by simp [μ,gaussianReal_map_neg]⟩
  have fg := (symm.integrable_comp_emb (g := f) (Homeomorph.neg ℝ).measurableEmbedding).mpr hf
  have second : (∫ z : ℝ, z^2 ∂μ) = v := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at h
    simpa only [sub_zero] using h
  have hi : Integrable (fun z : ℝ => z^2) μ := by simpa [μ] using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  let a := (π/δ)^2/2
  let b := 2*dirichletLobe δ x
  have bound (z : ℝ) : b*(1-a*z^2) ≤ f z+f (-z) := by
    have H := symmetric_lobe_step (phase_mem hd hx) (π/δ*z)
    dsimp [b,a,f,dirichletLobe]
    convert H using 1 <;> congr 2 <;> ring
  have h := integral_mono (((integrable_const 1).sub (hi.const_mul a)).const_mul b) (hf.add fg) bound
  change (∫ z, b*(1-a*z^2) ∂μ) ≤ ∫ z, f z+(f ∘ fun z : ℝ => -z) z ∂μ at h
  rw [integral_add hf fg,
    integral_const_mul,integral_sub (integrable_const 1) (hi.const_mul a),integral_const_mul,second] at h
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at h
  have flip := symm.integral_comp (Homeomorph.neg ℝ).measurableEmbedding f
  change (∫ z, (f ∘ fun z : ℝ => -z) z ∂μ) = _ at flip
  rw [flip] at h
  dsimp [b,a,f,μ] at h
  linarith only [h]


private theorem lobe_outside {δ x : ℝ} (hd : 0 < δ) (hx : x ∉ Icc δ (2*δ)) :
    dirichletLobe δ x=0 := by
  apply indicator_of_notMem
  intro hp
  apply hx
  have k : 0 < π/δ := div_pos pi_pos hd
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hp.1 k),?_⟩
  have b : π/δ*(x-δ) ≤ π/δ*δ := hp.2.trans_eq (div_mul_cancel₀ _ hd.ne').symm
  linarith [le_of_mul_le_mul_left b k]

/-- The surviving mass after n explicit Gaussian increments, killed whenever
a sampled position lies outside the annulus. -/
def gridSurvival (δ : ℝ) (v : ℝ≥0) : ℕ → ℝ → ℝ
  | 0 => (Icc δ (2*δ)).indicator (fun _ => 1)
  | n+1 => (Icc δ (2*δ)).indicator (fun x => ∫ z, gridSurvival δ v n (x+z) ∂gaussianReal 0 v)

private theorem grid_measurable (δ : ℝ) (v : ℝ≥0) (n : ℕ) : Measurable (gridSurvival δ v n) := by
  induction n with
  | zero => exact measurable_const.indicator measurableSet_Icc
  | succ n ih =>
    exact ((ih.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := gaussianReal 0 v)).measurable.indicator measurableSet_Icc

private theorem grid_bounds (δ : ℝ) (v : ℝ≥0) (n : ℕ) (x : ℝ) : gridSurvival δ v n x ∈ Icc 0 1 := by
  induction n generalizing x with
  | zero => by_cases hx : x ∈ Icc δ (2*δ) <;> simp [gridSurvival,hx]
  | succ n ih =>
    by_cases hx : x ∈ Icc δ (2*δ)
    · rw [gridSurvival,indicator_of_mem hx]
      refine ⟨integral_nonneg (fun z => (ih (x+z)).1),?_⟩
      have hint := (integrable_const (1:ℝ) (μ := gaussianReal 0 v)).mono'
        (((grid_measurable δ v n).comp (measurable_const.add measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun z => (Real.norm_of_nonneg (ih (x+z)).1).le.trans (ih (x+z)).2)
      simpa using integral_mono hint (integrable_const (1:ℝ)) (fun z => (ih (x+z)).2)
    · simp [gridSurvival,hx]

/-- Iterating the actual Gaussian integral keeps its first sine lobe. -/
theorem slice_survival_lower {δ : ℝ} (hd : 0 < δ) (v : ℝ≥0)
    (hq : 0 ≤ 1-(π/δ)^2*(v:ℝ)/2) (n : ℕ) (x : ℝ) :
    (1-(π/δ)^2*(v:ℝ)/2)^n*dirichletLobe δ x ≤ gridSurvival δ v n x := by
  let q := 1-(π/δ)^2*(v:ℝ)/2
  induction n generalizing x with
  | zero =>
    by_cases hx : x ∈ Icc δ (2*δ)
    · simpa [gridSurvival,hx] using (physical_bounds δ x).2
    · simp [gridSurvival,hx,lobe_outside hd hx]
  | succ n ih =>
    by_cases hx : x ∈ Icc δ (2*δ)
    · rw [gridSurvival,indicator_of_mem hx,pow_succ,mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (gaussian_lobe_lower hd hx v) (pow_nonneg hq n))
      rw [←integral_const_mul]
      have hint := (integrable_const (1:ℝ) (μ := gaussianReal 0 v)).mono'
        (((grid_measurable δ v n).comp (measurable_const.add measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun z => (Real.norm_of_nonneg (grid_bounds δ v n (x+z)).1).le.trans
          (grid_bounds δ v n (x+z)).2)
      exact integral_mono ((lobe_integrable (δ := δ) (x := x) _).const_mul _) hint (fun z => ih (x+z))
    · simp [gridSurvival,hx,lobe_outside hd hx]

/-- Integration over the uniformly sampled initial position supplies one
power of the physical interval width. -/
theorem slice_heat_mass_lower {δ : ℝ} (hd : 0 < δ) (v : ℝ≥0)
    (hq : 0 ≤ 1-(π/δ)^2*(v:ℝ)/2) (n : ℕ) :
    (1-(π/δ)^2*(v:ℝ)/2)^n*(2*δ/π) ≤ ∫ x in δ..2*δ, gridSurvival δ v n x := by
  have hδ : δ ≤ 2*δ := by linarith
  have eqm (x : ℝ) (hx : x ∈ Icc δ (2*δ)) : dirichletLobe δ x = intervalMode δ 0 x := by
    rw [dirichletLobe,lobe,indicator_of_mem (phase_mem hd hx)]
    simp [intervalMode,intervalFrequency]
  have c : Continuous (intervalMode δ 0) := by unfold intervalMode; fun_prop
  have eqI : (∫ x in δ..2*δ, intervalMode δ 0 x)=2*δ/π := by
    let k := π/δ
    have kp : 0 < k := div_pos pi_pos hd
    let F := fun x : ℝ => -cos (k*(x-δ))/k
    have D (x : ℝ) : HasDerivAt F (intervalMode δ 0 x) x := by
      convert (((((hasDerivAt_id x).sub_const δ).const_mul k).cos.neg).div_const k) using 1
      simp only [intervalMode,intervalFrequency,Nat.cast_zero,zero_add,one_mul,id_eq,mul_one]
      change sin (k*(x-δ)) = _
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => D x) (c.intervalIntegrable _ _)]
    dsimp [F]
    rw [show k*(2*δ-δ)=π by dsimp [k]; field_simp; ring]
    rw [cos_pi,sub_self,mul_zero,cos_zero]
    dsimp [k]; field_simp; ring
  rw [←eqI,←intervalIntegral.integral_const_mul]
  have hint : IntegrableOn (gridSurvival δ v n) (Ioc δ (2*δ)) := by
    apply (integrableOn_const (measure_Ioc_lt_top.ne) (C := (1:ℝ))).mono'
      (grid_measurable δ v n).aestronglyMeasurable
    filter_upwards with x
    exact (Real.norm_of_nonneg (grid_bounds δ v n x).1).le.trans (grid_bounds δ v n x).2
  apply intervalIntegral.integral_mono_on hδ ((continuous_const.mul c).intervalIntegrable _ _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).mpr hint)
  intro x hx
  simpa only [←eqm x hx] using slice_survival_lower hd v hq n x


def sampleTime (T : ℝ) (N j : ℕ) : ℝ := T*j/N

def sampledEvent {Ω : Type*} (X : Ω → ℝ → ℝ) (T δ : ℝ) (N : ℕ) : Set Ω :=
  {ω | ∀ j : ℕ, j ≤ N → X ω (sampleTime T N j) ∈ Icc δ (2*δ)}

def confinedEvent {Ω : Type*} (X : Ω → ℝ → ℝ) (T δ : ℝ) : Set Ω :=
  {ω | ∀ t ∈ Icc 0 T, X ω t ∈ Icc δ (2*δ)}

private theorem sample_mem {T : ℝ} (hT : 0 ≤ T) {N j : ℕ} (hj : j ≤ N) :
    sampleTime T N j ∈ Icc 0 T := by
  by_cases hN : N=0
  · simp [sampleTime,hN,hT]
  have hpos : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  exact ⟨div_nonneg (mul_nonneg hT (Nat.cast_nonneg _)) hpos.le,
    (div_le_iff₀ hpos).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hT)⟩

private theorem sample_approaches {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    ∃ j : ℕ → ℕ, (∀ N, j N ≤ N) ∧ Tendsto (fun N => sampleTime T N (j N)) atTop (𝓝 t) := by
  let j (N : ℕ) := ⌊t*N/T⌋₊
  have hj (N : ℕ) : (j N:ℝ) ≤ t*N/T := Nat.floor_le (div_nonneg (mul_nonneg ht.1 (Nat.cast_nonneg _)) hT.le)
  refine ⟨j,fun N => ?_,?_⟩
  · have step : t*N/T ≤ (N:ℝ) := (div_le_iff₀ hT).mpr (by
      simpa only [mul_comm (N:ℝ) T] using mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg (α := ℝ) N))
    exact_mod_cast (hj N).trans step
  · have lim0 : Tendsto (fun N : ℕ => T/(N:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul T
    have lower : Tendsto (fun N : ℕ => t-T/(N:ℝ)) atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub lim0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds _ _
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
      have pos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
      have floor := Nat.lt_floor_add_one (t*(N:ℝ)/T)
      change t*(N:ℝ)/T < (j N:ℝ)+1 at floor
      have H := (div_lt_iff₀ hT).mp floor
      apply (le_div_iff₀ pos).mpr
      rw [sub_mul,div_mul_cancel₀ T pos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
      have pos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
      apply (div_le_iff₀ pos).mpr
      linarith [(le_div_iff₀ hT).mp (hj N)]

/-- Continuous histories convert all sufficiently fine sampled constraints
to the actual confinement event. Excursions between mesh points disappear
in the limit; the events need not be nested. -/
theorem sampled_mass_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ → ℝ} (hX : ∀ t, Measurable fun ω => X ω t) {T : ℝ} (hT : 0 < T)
    (hc : ∀ ω, ContinuousOn (X ω) (Icc 0 T)) (δ : ℝ) :
    MeasurableSet (confinedEvent X T δ) ∧ Tendsto (fun n : ℕ => P.real (sampledEvent X T δ n))
      atTop (𝓝 (P.real (confinedEvent X T δ))) := by
  let S := sampledEvent X T δ
  let A := confinedEvent X T δ
  have ms (N : ℕ) : MeasurableSet (S N) := by
    rw [show S N = ⋂ j : ℕ, ⋂ (_ : j ≤ N), (fun ω => X ω (sampleTime T N j)) ⁻¹' Icc δ (2*δ) by
      ext; simp [S,sampledEvent]]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hX _ measurableSet_Icc
  have mem (ω) (h : ω ∈ A) (n : ℕ) : ω ∈ S n := fun j hj => h _ (sample_mem hT.le hj)
  have out (ω) (ho : ω ∉ A) : ∀ᶠ n : ℕ in atTop, ω ∉ S n := by
    change ¬(∀ t ∈ Icc 0 T, X ω t ∈ Icc δ (2*δ)) at ho
    push_neg at ho
    obtain ⟨t,ht,ho⟩ := ho
    obtain ⟨j,hj,lim⟩ := sample_approaches hT ht
    have lm := (hc ω t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨lim,Eventually.of_forall fun n => sample_mem hT.le (hj n)⟩)
    filter_upwards [lm (isClosed_Icc.isOpen_compl.mem_nhds ho)] with n hn
    exact fun h => hn (h (j n) (hj n))
  have eq : A = ⋂ n, S n := by
    ext ω
    refine ⟨fun h => mem_iInter.mpr (mem ω h),fun h => by_contra fun ho => ?_⟩
    obtain ⟨n,hn⟩ := (out _ ho).exists
    exact hn (mem_iInter.mp h n)
  have ma : MeasurableSet A := eq ▸ MeasurableSet.iInter ms
  refine ⟨ma,?_⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1:ℝ))
    (F := fun n => (S n).indicator (fun _ => (1:ℝ))) (f := A.indicator (fun _ => (1:ℝ)))
    (fun n => (measurable_const.indicator (ms n)).aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by by_cases h : ω∈S n <;> simp [Set.indicator,h])
    (ae_of_all _ fun ω => by
      apply tendsto_const_nhds.congr'
      by_cases h : ω ∈ A
      · exact Eventually.of_forall fun n => by simp [indicator_of_mem h,indicator_of_mem (mem ω h n)]
      · filter_upwards [out ω h] with n hn
        simp [indicator_of_notMem h,indicator_of_notMem hn])
  change Tendsto (fun n => ∫ x, (S n).indicator 1 x ∂P) atTop (𝓝 (∫ x, A.indicator 1 x ∂P)) at lim
  simpa only [integral_indicator_one (ms _),integral_indicator_one ma] using lim

/-- For a continuous process with the finite-dimensional transition laws
of free variance-two Brownian motion started uniformly on the interval,
the actual confined probability has its Dirichlet-scale lower bound. The
hypothesis concerns only the explicit finite integrals of sampled events. -/
theorem gaussian_confinement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ → ℝ} (hX : ∀ t, Measurable fun ω => X ω t) {T δ : ℝ} (hT : 0 < T) (hd : 0 < δ)
    (hc : ∀ ω, ContinuousOn (X ω) (Icc 0 T))
    (hgrid : ∀ n : ℕ, 0 < n → P.real (sampledEvent X T δ n) =
      ∫ x in δ..2*δ, gridSurvival δ (2*T/n).toNNReal n x) :
    (2*δ/π)*exp (-(π^2*T)/δ^2) ≤ P.real (confinedEvent X T δ) := by
  let c := -(π^2*T)/δ^2
  have l := (tendsto_one_add_div_pow_exp c).mul_const (2*δ/π)
  rw [mul_comm]
  apply le_of_tendsto_of_tendsto l (sampled_mass_limit P hX hT hc δ).2
  have lim0 : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul c
  filter_upwards [eventually_ge_atTop (1:ℕ), lim0.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with n hn hq
  have hn' : 0 < n := by omega
  rw [hgrid n hn']
  have eq : 1-(π/δ)^2*((2*T/n).toNNReal:ℝ)/2 = 1+c/n := by
    rw [Real.coe_toNNReal _ (by positivity)]
    dsimp [c]; ring
  simpa only [eq] using slice_heat_mass_lower hd (2*T/n).toNNReal (eq ▸ by linarith) n


/-- The two original neutral endpoint functions each contribute at least
b δ² on an annular history. This recovers δ⁵ times the free interval
survival cost from the actual finite sampled Gaussian transition law. -/
theorem prepared_free_confinement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ → ℝ} (hX : ∀ t, Measurable fun ω => X ω t) {T δ : ℝ} (hT : 0 < T)
    (hd : 0 < δ) (hδ : δ ≤ π/(4*neutralFrequency)) (hc : ∀ ω, ContinuousOn (X ω) (Icc 0 T))
    (hgrid : ∀ n : ℕ, 0 < n → P.real (sampledEvent X T δ n) =
      ∫ x in δ..2*δ, gridSurvival δ (2*T/n).toNNReal n x) :
    let u := neutralEigenfunction neutralFrequency
    let b := 2*neutralFrequency^2/(3*π)
    ((2/π)*b^2)*δ^5*exp (-(π^2*T)/δ^2) ≤
      ∫ ω in confinedEvent X T δ, u (X ω 0)*u (X ω T) ∂P := by
  intro u b
  have kp := pi_pos.trans neutral_first_regular_mode.1.1
  have bp : 0 < b := by dsimp [b]; positivity
  have mA := (sampled_mass_limit P hX hT hc δ).1
  let A := confinedEvent X T δ
  let U := fun ω => u (X ω 0)*u (X ω T)
  have unit (r : ℝ) : |u r| ≤ 2 := by
    exact (abs_sub _ _).trans ((add_le_add (abs_sinc_le_one _) (abs_cos_le_one _)).trans_eq (by norm_num))
  have ui : Integrable U P := by
    apply (integrable_const (4:ℝ)).mono'
      (((continuous_neutral_eigenfunction _).measurable.comp (hX 0)).mul
        ((continuous_neutral_eigenfunction _).measurable.comp (hX T))).aestronglyMeasurable
    filter_upwards with ω
    change |u (X ω 0)*u (X ω T)| ≤ 4
    rw [abs_mul]
    simpa only [show (2:ℝ)*2=4 by norm_num] using
      mul_le_mul (unit _) (unit _) (abs_nonneg _) (by norm_num : 0≤(2:ℝ))
  have tip (r : ℝ) (hr : r ∈ Icc δ (2*δ)) : b*δ^2 ≤ u r := by
    have small : neutralFrequency*r ≤ π/2 := by
      have h := mul_le_mul_of_nonneg_left (hr.2.trans (mul_le_mul_of_nonneg_left hδ (by norm_num))) kp.le
      apply h.trans_eq
      field_simp; ring
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hr.1 2) bp.le).trans
      (neutral_ground_tip kp (hd.le.trans hr.1) small)
  have prep (ω) (h : ω∈A) : (b*δ^2)^2 ≤ U ω := by
    have h0 := tip _ (h _ (left_mem_Icc.mpr hT.le))
    have ht := tip _ (h _ (right_mem_Icc.mpr hT.le))
    rw [pow_two]
    exact mul_le_mul h0 ht (by positivity) ((by positivity : 0≤b*δ^2).trans h0)
  have lower := setIntegral_ge_of_const_le mA (measure_ne_top P _) prep ui.integrableOn
  have free := gaussian_confinement P hX hT hd hc hgrid
  apply le_trans _ ((mul_le_mul_of_nonneg_left free (sq_nonneg (b*δ^2))).trans lower)
  exact le_of_eq (by ring)

/-- The volume power and concentration now follow from finite-dimensional
free Gaussian transitions together with the definition of preparation by
the two fixed radial endpoints. No infinite-dimensional free heat kernel
or survival asymptotic is required as input. -/
theorem volume_law_from_gaussian_slices {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → ℝ → ℝ} (hX : ∀ t, Measurable fun ω => X ω t)
    {m T κ α v : ℝ} (hm : 0 < m) (hT : 0 < T) (hk : 0 < κ) (ha : 0 < α) (hv : v ≠ 0)
    (d : ℕ) (hs : (3+(d:ℝ))*α/2 < 2) (hc : ∀ ω, ContinuousOn (X ω) (Icc 0 T))
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] [NeZero ν]
    (hcap : ∀ᵐ r ∂ν, ∀ t ∈ Icc 0 T, r.val t ≤ 1)
    (hprep : ∀ δ : ℝ, 0 < δ → δ ≤ π/(4*neutralFrequency) →
      ν.real (annularHistory T δ) = ∫ ω in confinedEvent X T δ,
        neutralEigenfunction neutralFrequency (X ω 0)*neutralEigenfunction neutralFrequency (X ω T) ∂P)
    (hgrid : ∀ δ : ℝ, 0 < δ → δ ≤ π/(4*neutralFrequency) → ∀ n : ℕ, 0 < n →
      P.real (sampledEvent X T δ n) = ∫ x in δ..2*δ, gridSurvival δ (2*T/n).toNNReal n x) :
    let μ := neutralRadialLaw ν
    let F := fun L => pathVacuum m T v κ α L d
    let Z := fun L => ∫ r, F L r ∂μ
    let power := 2/(2-((3+(d:ℝ))*α/2))
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      c*(L^3)^power ≤ log (Z L) ∧ log (Z L) ≤ C*(L^3)^power) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => (∫ r in aboveRadius T ε, F L r ∂μ)/Z L) atTop (𝓝 0) := by
  let Z := ∫ r, exp (-2*inverseSquareClock r) ∂ν
  have η := neutral_hardy_moment hT.le ν (show (2:ℝ)≤2 from le_rfl)
  have hpZ : 0 < Z := integral_exp_pos (by
    have h := (integrable_const (1:ℝ) (μ := ν)).mono'
      (measurable_const.mul (measurable_clock hT.le)).exp.aestronglyMeasurable
      (ae_of_all _ fun r => (Real.norm_of_nonneg (exp_nonneg (-2*inverseSquareClock r))).le.trans
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (clock_nonneg hT.le r))))
    exact h)
  letI := neutral_law_probability hT.le ν
  let b := 2*neutralFrequency^2/(3*π)
  have kp := pi_pos.trans neutral_first_regular_mode.1.1
  have hb : 0 < b := by dsimp [b]; positivity
  apply optical_volume_law (v := v) hm hT hk ha (by norm_num : 0 < (2:ℝ)) hv d hs (neutralRadialLaw ν)
    ((tilted_absolutelyContinuous ν _).ae_le hcap) η (C := (π^2+2)*T)
    (div_pos pi_pos (by positivity : 0 < 4*neutralFrequency)) (show 0<((2/π)*b^2)/Z by positivity)
  intro δ hd hδ
  have lo := prepared_free_confinement P hX hT hd hδ hc (hgrid δ hd hδ)
  dsimp only at lo
  rw [←hprep δ hd hδ] at lo
  have w := neutral_annulus_mass hT.le hd ν
  apply le_trans _ ((mul_le_mul_of_nonneg_left lo (div_nonneg (exp_pos _).le hpZ.le)).trans w)
  rw [show -((π^2+2)*T)/δ^2= -(2*T)/δ^2 + -(π^2*T)/δ^2 by ring,exp_add]
  dsimp [b]; ring_nf; exact le_rfl

end UV.OpticalPairVolume
