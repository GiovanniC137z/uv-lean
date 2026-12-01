import UV.SeamResummedCoulomb
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A time-simplex estimate for positive kernel insertions. Exponential
damping in the length of each gap pays for all orders on a fixed slab. -/
noncomputable section
namespace UV.SeamResummed
open Set Filter MeasureTheory Real
open scoped Topology ENNReal NNReal

/-- Successive gaps in the ordered occupation expansion. K carries the
transition law, and V is the nonnegative mark, including its coupling. -/
def orderedPotential {X : Type*} [MeasurableSpace X]
    (K : ℝ → X → Measure X) (V : X → ℝ≥0∞) : ℕ → ℝ → X → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, T, x => ∫⁻ s in Ioo (0:ℝ) T, ∫⁻ y, V y * orderedPotential K V n (T-s) y ∂K s x

private theorem tilt_half {T : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0:ℝ) T)) (nn : ∀ t, 0 < t → 0 ≤ f t) :
    ∃ L : ℝ, 0 < L ∧ (∫⁻ s in Ioo (0:ℝ) T, ENNReal.ofReal (exp (-(L*s))*f s)) ≤ (2:ℝ≥0∞)⁻¹ := by
  let μ := volume.restrict (Ioo (0:ℝ) T)
  let F := fun L s : ℝ => exp (-(L*s))*f s
  have meas (L : ℝ) : AEStronglyMeasurable (F L) μ :=
    (show Measurable (fun s : ℝ => exp (-(L*s))) by fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have aeS : ∀ᵐ s ∂μ, s ∈ Ioo (0:ℝ) T := ae_restrict_mem measurableSet_Ioo
  have maj {L : ℝ} (hl : 0 ≤ L) : ∀ᵐ s ∂μ, ‖F L s‖ ≤ f s := by
    filter_upwards [aeS] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (nn s hs.1))]
    exact mul_le_of_le_one_left (nn s hs.1) (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl hs.1.le)))
  have lim := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _ => (0:ℝ))
    f (Eventually.of_forall meas) ((eventually_ge_atTop 0).mono fun _ h => maj h) hf (by
      filter_upwards [aeS] with s hs
      have H := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hs.1)).mul_const (f s)
      simpa only [zero_mul] using H)
  simp only [integral_zero] at lim
  obtain ⟨L,hL,small⟩ := ((eventually_gt_atTop (0:ℝ)).and (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<2⁻¹)))).exists
  have intF := hf.mono' (meas L) (maj hL.le)
  have nonneg : 0 ≤ᵐ[μ] F L := aeS.mono fun s hs => mul_nonneg (exp_pos _).le (nn s hs.1)
  refine ⟨L,hL,?_⟩
  change (∫⁻ s, ENNReal.ofReal (F L s) ∂μ) ≤ _
  rw [←ofReal_integral_eq_lintegral_ofReal intF nonneg]
  exact (ENNReal.ofReal_le_ofReal small.le).trans_eq (by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num)

/-- Locally integrable uniform one-step positive heat bounds yield a
geometric majorant of every ordered time integral and a finite positive
exponential series on each finite slab. -/
theorem ordered_potential_geometric {X : Type*} [MeasurableSpace X] {T : ℝ} (hT : 0 ≤ T)
    (K : ℝ → X → Measure X) (V : X → ℝ≥0∞) (f : ℝ → ℝ)
    (nn : ∀ s, 0 < s → 0 ≤ f s) (hi : IntegrableOn f (Ioo (0:ℝ) T))
    (single : ∀ s ∈ Ioo (0:ℝ) T, ∀ x, (∫⁻ y, V y ∂K s x) ≤ ENNReal.ofReal (f s)) :
    ∃ L : ℝ, 0 < L ∧
      (∀ n, ∀ S ∈ Icc (0:ℝ) T, ∀ x,
        orderedPotential K V n S x ≤ ENNReal.ofReal (exp (L*S))*((2:ℝ≥0∞)⁻¹)^n) ∧
      ∀ x, (∑' n, orderedPotential K V n T x) ≤ ENNReal.ofReal (exp (L*T))*2 := by
  obtain ⟨L,lp,half⟩ := tilt_half hi nn
  have orders (n : ℕ) : ∀ S ∈ Icc (0:ℝ) T, ∀ x,
      orderedPotential K V n S x ≤ ENNReal.ofReal (exp (L*S))*((2:ℝ≥0∞)⁻¹)^n := by
    induction n with
    | zero =>
      intro S hS x
      simp only [orderedPotential,pow_zero,mul_one]
      exact ENNReal.one_le_ofReal.mpr (one_le_exp (mul_nonneg lp.le hS.1))
    | succ n ih =>
      intro S hS x
      let c := ENNReal.ofReal (exp (L*S))*((2:ℝ≥0∞)⁻¹)^n
      let g := fun s : ℝ => ENNReal.ofReal (exp (-(L*s))*f s)
      have sb : Ioo (0:ℝ) S ⊆ Ioo 0 T := fun _ h => ⟨h.1, h.2.trans_le hS.2⟩
      have point (s) (hs : s ∈ Ioo (0:ℝ) S) :
          (∫⁻ y, V y * orderedPotential K V n (S-s) y ∂K s x) ≤ c*g s := by
        let q := ENNReal.ofReal (exp (L*(S-s)))*((2:ℝ≥0∞)⁻¹)^n
        have qf : q ≠ ∞ := by dsimp [q]; finiteness
        have leq := ih (S-s) ⟨sub_nonneg.mpr hs.2.le, (sub_le_self S hs.1.le).trans hS.2⟩
        calc
          _ ≤ ∫⁻ y, V y*q ∂K s x := lintegral_mono fun y => mul_le_mul_left' (leq y) _
          _ = _ := lintegral_mul_const' _ _ qf
          _ ≤ ENNReal.ofReal (f s)*q := mul_le_mul_right' (single s (sb hs) x) _
          _ = _ := by
            dsimp [c,g,q]
            rw [show L*(S-s)=L*S + -(L*s) by ring,exp_add,
              ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (exp_pos _).le]
            ac_rfl
      calc
        _ ≤ ∫⁻ s in Ioo (0:ℝ) S, c*g s := setLIntegral_mono' measurableSet_Ioo point
        _ = c * ∫⁻ s in Ioo (0:ℝ) S, g s := lintegral_const_mul' _ _ (by dsimp [c]; finiteness)
        _ ≤ c * ∫⁻ s in Ioo (0:ℝ) T, g s := mul_le_mul_left' (lintegral_mono_set sb) _
        _ ≤ c * (2:ℝ≥0∞)⁻¹ := mul_le_mul_left' half _
        _ = _ := by dsimp [c]; rw [pow_succ,mul_assoc]
  refine ⟨L,lp,orders,fun x => ?_⟩
  apply (ENNReal.tsum_le_tsum (fun n => orders n T ⟨hT,le_rfl⟩ x)).trans_eq
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]

/-- The five-dimensional inverse-radius heat envelope is locally time
integrable at zero, for arbitrary coupling. -/
theorem coulomb_step_integrable {T C : ℝ} (hT : 0 < T) :
    IntegrableOn (fun s : ℝ => C*(1+(sqrt s)⁻¹)) (Ioo (0:ℝ) T) := by
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr (show (-1:ℝ)< -(1/2:ℝ) by norm_num)
  have eq (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) : s^(-(1/2):ℝ) = (sqrt s)⁻¹ := by
    rw [Real.rpow_neg hs.1.le,←Real.sqrt_eq_rpow]
  have hr := h.congr_fun eq measurableSet_Ioo
  exact ((integrableOn_const measure_Ioo_lt_top.ne (C:=(1:ℝ))).add hr).const_mul C


private theorem occupation_exp_series {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (mA : Measurable A) (nn : ∀ ω, 0 ≤ A ω) :
    (∫⁻ ω, ENNReal.ofReal (exp (A ω)) ∂μ) =
      ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (A ω^n/(n.factorial:ℝ)) ∂μ := by
  have ser (ω) : ENNReal.ofReal (exp (A ω)) = ∑' n : ℕ, ENNReal.ofReal (A ω^n/(n.factorial:ℝ)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp ℝ (A ω)
    rw [←Real.exp_eq_exp_ℝ] at h
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (pow_nonneg (nn ω) n) (by positivity)) h.summable,h.tsum_eq]
  simp_rw [ser]
  rw [lintegral_tsum (fun n => ((mA.pow_const n).div_const _).ennreal_ofReal.aemeasurable)]

/-- The ordered occupation formula on a given path measure yields a genuine
exponential moment. The moment comparison is where a semigroup is identified
with the finite-dimensional distributions of the chosen process. -/
theorem exponential_of_ordered_moments {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (K : ℝ → X → Measure X) (V : X → ℝ≥0∞)
    (single : ∀ s ∈ Ioo (0:ℝ) T, ∀ x, (∫⁻ y, V y ∂K s x) ≤ ENNReal.ofReal (C*(1+(sqrt s)⁻¹)))
    (μ : Measure Ω) (A : Ω → ℝ) (mA : Measurable A) (nn : ∀ ω, 0 ≤ A ω) (x : X)
    (moments : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal (A ω^n/(n.factorial:ℝ)) ∂μ) ≤ orderedPotential K V n T x) :
    Integrable (fun ω => exp (A ω)) μ := by
  obtain ⟨L,_,_,tot⟩ := ordered_potential_geometric hT.le K V _ (fun s _ => mul_nonneg hC (by positivity))
    (coulomb_step_integrable hT) single
  apply (lintegral_ofReal_ne_top_iff_integrable mA.exp.aestronglyMeasurable
    (Eventually.of_forall fun ω => (exp_pos (A ω)).le)).mp
  rw [occupation_exp_series μ A mA nn]
  exact ne_top_of_le_ne_top (by finiteness) ((ENNReal.tsum_le_tsum moments).trans (tot x))


/-- The last heat segment retains the detected radial ground function. Its
bound is used after all time integration, avoiding a uniform estimate on
the ratio of ground functions in a transformed transition kernel. -/
def endpointPotential {X : Type*} [MeasurableSpace X]
    (K : ℝ → X → Measure X) (V w : X → ℝ≥0∞) : ℕ → ℝ → X → ℝ≥0∞
  | 0, T, x => ∫⁻ y, w y ∂K T x
  | n+1, T, x => ∫⁻ s in Ioo (0:ℝ) T, ∫⁻ y, V y * endpointPotential K V w n (T-s) y ∂K s x

private theorem endpoint_le_ordered {X : Type*} [MeasurableSpace X]
    (K : ℝ → X → Measure X) (V w : X → ℝ≥0∞) {c : ℝ≥0}
    (wmax : ∀ y, w y ≤ c) (subprob : ∀ t : ℝ, 0 ≤ t → ∀ x, K t x univ ≤ 1) (n : ℕ) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, endpointPotential K V w n t x ≤ (c:ℝ≥0∞)*orderedPotential K V n t x := by
  induction n with
  | zero =>
    intro t ht x
    calc
      _ ≤ ∫⁻ _, (c : ℝ≥0∞) ∂K t x := lintegral_mono wmax
      _ ≤ _ := by rw [lintegral_const]; exact mul_le_mul_left' (subprob t ht x) _
  | succ n ih =>
    intro t ht x
    change (∫⁻ s in Ioo (0:ℝ) t, _) ≤ (c:ℝ≥0∞)*∫⁻ s in Ioo (0:ℝ) t, _
    rw [←lintegral_const_mul' (c:ℝ≥0∞) _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    rw [←lintegral_const_mul' (c:ℝ≥0∞) _ ENNReal.coe_ne_top]
    apply lintegral_mono
    intro y
    exact (mul_le_mul_left' (ih _ (sub_nonneg.mpr hs.2.le) _) _).trans_eq (by ac_rfl)

/-- The uniform exponential bound survives integration against a finite
initial weight (for example v(x)dx on the ball), a bounded terminal
ground function, and the ground energy factor exp(E₀ T). The semigroup
moment formula is the only path identification used here. -/
theorem ground_occupation_exponential {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (K : ℝ → X → Measure X) (V w : X → ℝ≥0∞)
    (single : ∀ s ∈ Ioo (0:ℝ) T, ∀ x, (∫⁻ y, V y ∂K s x) ≤ ENNReal.ofReal (C*(1+(sqrt s)⁻¹)))
    (subprob : ∀ t : ℝ, 0 ≤ t → ∀ x, K t x univ ≤ 1)
    (start : Measure X) [IsFiniteMeasure start] {c : ℝ≥0} (wmax : ∀ y, w y ≤ c) (E₀ : ℝ)
    (μ : Measure Ω) (A : Ω → ℝ) (mA : Measurable A) (nn : ∀ ω, 0 ≤ A ω)
    (moments : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal (A ω^n/(n.factorial:ℝ)) ∂μ) ≤
      ENNReal.ofReal (exp (E₀*T)) * ∫⁻ x, endpointPotential K V w n T x ∂start) :
    Integrable (fun ω => exp (A ω)) μ := by
  obtain ⟨L,_,bounds,_⟩ := ordered_potential_geometric hT.le K V _ (fun s _ => mul_nonneg hC (by positivity))
    (coulomb_step_integrable hT) single
  let q := ENNReal.ofReal (exp (E₀*T)) * c * ENNReal.ofReal (exp (L*T)) * start univ
  have coeff (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (A ω^n/(n.factorial:ℝ)) ∂μ) ≤ q*((2:ℝ≥0∞)⁻¹)^n := by
    apply (moments n).trans
    have cap (x) := (endpoint_le_ordered K V w wmax subprob n T hT.le x).trans
      (mul_le_mul_left' (bounds n T ⟨hT.le,le_rfl⟩ x) (c:ℝ≥0∞))
    apply (mul_le_mul_left' (lintegral_mono cap) _).trans_eq
    rw [lintegral_const]
    dsimp [q]; ac_rfl
  apply (lintegral_ofReal_ne_top_iff_integrable mA.exp.aestronglyMeasurable
    (Eventually.of_forall fun ω => (exp_pos (A ω)).le)).mp
  rw [occupation_exp_series μ A mA nn]
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum coeff)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  dsimp [q]; finiteness

end UV.SeamResummed
