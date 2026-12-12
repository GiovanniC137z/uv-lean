import UV.ContinueRigidSphereFactors
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Charged source in coherent coordinates

Work on the real one-particle space (equivalently the real slice of the
complex Fock space).  No infrared cutoff or square-integrable equilibrium
displacement is used.  The time-dependent label is differentiable in L²
even when the formal static displacement is not in L².
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal RealInnerProductSpace Topology

namespace UV.RigidFinish

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

structure Modes (μ : Measure X) where
  ω : X → ℝ
  g : X → ℝ
  measurable : Measurable ω
  pos : ∀ᵐ x ∂μ, 0 < ω x
  source : MemLp g 2 μ
  shift : Integrable (fun x => g x ^ 2 / ω x) μ

namespace Modes

variable (m : Modes μ)

def coord (t : ℝ) (x : X) : ℝ := (exp (-(t * m.ω x)) - 1) / m.ω x * m.g x
def speed (t : ℝ) (x : X) : ℝ := -exp (-(t * m.ω x)) * m.g x

theorem coord_deriv (t : ℝ) {x : X} (h : 0 < m.ω x) :
    HasDerivAt (fun s => m.coord s x) (m.speed t x) t := by
  unfold coord speed
  convert (((((hasDerivAt_id' t).mul_const (m.ω x)).neg.exp).sub_const 1).div_const
    (m.ω x)).mul_const (m.g x) using 1
  simp only [Pi.neg_apply]
  field_simp

theorem speed_bound {t : ℝ} (ht : 0 ≤ t) {x : X} (h : 0 < m.ω x) :
    ‖m.speed t x‖ ≤ ‖m.g x‖ := by
  rw [speed, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem change_bound {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {x : X} (h : 0 < m.ω x) :
    ‖m.coord s x - m.coord t x‖ ≤ ‖m.g x‖ * ‖s - t‖ :=
  (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => m.coord u x) (f' := fun u => m.speed u x)
    (fun u _ => (m.coord_deriv u h).hasDerivWithinAt) (fun _ hu => m.speed_bound hu h) ht hs

theorem coord_meas (t : ℝ) : AEStronglyMeasurable (m.coord t) μ :=
  (((m.measurable.const_mul t).neg.exp.sub_const 1).div m.measurable).aestronglyMeasurable.mul
    m.source.aestronglyMeasurable

theorem speed_mem {t : ℝ} (ht : 0 ≤ t) : MemLp (m.speed t) 2 μ :=
  m.source.of_le (((m.measurable.const_mul t).neg.exp.neg).aestronglyMeasurable.mul
    m.source.aestronglyMeasurable) (m.pos.mono fun _ h => m.speed_bound ht h)

theorem coord_mem {t : ℝ} (ht : 0 ≤ t) : MemLp (m.coord t) 2 μ := by
  apply (m.source.const_mul t).of_le (m.coord_meas t)
  filter_upwards [m.pos] with x hx
  simpa [coord, norm_mul, mul_comm] using m.change_bound le_rfl ht hx

def label (t : ℝ) : Lp ℝ 2 μ :=
  if h : 0 ≤ t then (m.coord_mem h).toLp _ else 0

theorem label_ae {t : ℝ} (ht : 0 ≤ t) : ⇑(m.label t) =ᵐ[μ] m.coord t := by
  rw [label, dif_pos ht]
  exact MemLp.coeFn_toLp _

@[simp] theorem label_zero : m.label 0 = 0 := by
  apply Lp.ext
  filter_upwards [m.label_ae le_rfl, Lp.coeFn_zero ℝ 2 μ] with x hx hz
  rw [hx, hz]; simp [coord]

def velocity {t : ℝ} (ht : 0 ≤ t) : Lp ℝ 2 μ := (m.speed_mem ht).toLp _

theorem velocity_ae {t : ℝ} (ht : 0 ≤ t) :
    ⇑(m.velocity ht) =ᵐ[μ] m.speed t := MemLp.coeFn_toLp _

theorem characteristic {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂μ, m.velocity ht x = -(m.ω x * m.label t x + m.g x) := by
  filter_upwards [m.label_ae ht, m.velocity_ae ht, m.pos] with x h₁ h₂ hx
  rw [h₁, h₂, coord, speed]
  field_simp
  ring

/-- Differentiation in the Hilbert norm, including the right derivative at zero. -/
theorem label_derivative {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt m.label (m.velocity ht) (Ici 0) t := by
  let l := 𝓝[Ici 0 \ {t}] t
  let err (u : ℝ) (x : X) := slope (fun s => m.coord s x) t u - m.speed t x
  have hmeas (u : ℝ) : AEStronglyMeasurable (err u) μ := by
    simp only [err, slope_def_field, div_eq_mul_inv]
    exact (((m.coord_meas u).sub (m.coord_meas t)).mul aestronglyMeasurable_const).sub
      (m.speed_mem ht).aestronglyMeasurable
  have hlim : Tendsto (fun u => ∫ x, err u x ^ 2 ∂μ) l (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 4 * m.g x ^ 2)
    · exact Eventually.of_forall fun u => (hmeas u).pow 2
    · filter_upwards [show ∀ᶠ u in l, u ∈ Ici 0 \ {t} from self_mem_nhdsWithin] with u hu
      filter_upwards [m.pos] with x hx
      have hne : u - t ≠ 0 := sub_ne_zero.mpr hu.2
      have hs : ‖slope (fun s => m.coord s x) t u‖ ≤ ‖m.g x‖ := by
        rw [slope_def_field, norm_div]
        exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr (m.change_bound ht hu.1 hx)
      have hh := (norm_sub_le (slope (fun s => m.coord s x) t u) (m.speed t x)).trans
        (add_le_add hs (m.speed_bound ht hx))
      rw [norm_pow]
      calc
        _ ≤ (‖m.g x‖ + ‖m.g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
        _ = _ := by rw [← two_mul, mul_pow, Real.norm_eq_abs, sq_abs]; norm_num
    · exact ((memLp_two_iff_integrable_sq m.source.aestronglyMeasurable).mp m.source).const_mul _
    · filter_upwards [m.pos] with x hx
      have hs := (hasDerivWithinAt_iff_tendsto_slope (s := Ici 0)).mp
        (m.coord_deriv t hx).hasDerivWithinAt
      simpa [err, l] using ((hs.sub_const (m.speed t x)).pow 2)
  rw [integral_zero] at hlim
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := hlim.sqrt
  rw [sqrt_zero] at hsqrt
  apply hsqrt.congr'
  filter_upwards [show ∀ᶠ u in l, u ∈ Ici 0 \ {t} from self_mem_nhdsWithin] with u hu
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  rw [slope_def_module]
  filter_upwards [Lp.coeFn_sub ((u-t)⁻¹ • (m.label u - m.label t)) (m.velocity ht),
    Lp.coeFn_smul ((u-t)⁻¹) (m.label u - m.label t), Lp.coeFn_sub (m.label u) (m.label t),
    m.label_ae hu.1, m.label_ae ht, m.velocity_ae ht] with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄, h₅, h₆, err, slope_def_module,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

def energy : ℝ := ∫ x, m.g x ^ 2 / m.ω x ∂μ

def sourceVec : Lp ℝ 2 μ := m.source.toLp _

def rate (t : ℝ) : ℝ := ∫ x, m.g x ^ 2 / m.ω x * exp (-(t * m.ω x)) ∂μ

theorem rate_eq {t : ℝ} (ht : 0 ≤ t) :
    m.rate t = m.energy + ⟪m.sourceVec, m.label t⟫ := by
  rw [rate, energy, L2.inner_def, ← integral_add m.shift (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [m.label_ae ht, m.source.coeFn_toLp] with x hl hg
  unfold sourceVec
  rw [hl, hg, coord, RCLike.inner_apply]
  simp only [conj_trivial]
  ring

theorem rate_zero : m.rate 0 = m.energy := by simp [rate, energy]

theorem rate_tends_zero : Tendsto m.rate atTop (𝓝 0) := by
  have hl : Tendsto m.rate atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    unfold rate
    apply tendsto_integral_filter_of_dominated_convergence (fun x => m.g x ^ 2 / m.ω x)
    · exact Eventually.of_forall fun t => m.shift.aestronglyMeasurable.mul
        (m.measurable.const_mul t).neg.exp.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [m.pos] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by simp; positivity))
    · exact m.shift
    · filter_upwards [m.pos] with x hx
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hx))
      simpa [Function.comp_def] using h.const_mul (m.g x ^ 2 / m.ω x)
  simpa using hl

end Modes

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exponential-vector coordinates of the real Bose Fock representation.
The creation map on an exponential vector is its Fréchet derivative. -/
structure Exponentials (μ : Measure X) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] where
  E : Lp ℝ 2 μ → F
  create : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] F
  gram : ∀ f h, ⟪E f, E h⟫ = exp ⟪f, h⟫
  derivative : ∀ f, HasFDerivAt E (create f) f

/-- Unshifted Hamiltonian with core plus Coulomb term b. The last identity
is the usual weak action of dΓ(ω) + a†(g) + a(g) on exponential vectors.
Neither the bottom nor any vacuum-transfer formula is assumed. -/
structure Charged (m : Modes μ) (b : ℝ) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] extends Exponentials μ F where
  H : F → F
  domain : Set F
  symmetric : ∀ x ∈ domain, ∀ y ∈ domain, ⟪H x, y⟫ = ⟪x, H y⟫
  action : ∀ f k : Lp ℝ 2 μ, (∀ᵐ x ∂μ, k x = m.ω x * f x + m.g x) →
    E f ∈ domain ∧ H (E f) = (b + ⟪m.sourceVec, f⟫) • E f + create f k

/-- Euclidean initial-value problem for the shifted Hamiltonian. -/
structure Evolution {m : Modes μ} {b : ℝ} (A : Charged m b F) where
  state : ℝ → F
  start : state 0 = A.E 0
  cont : ContinuousOn state (Ici 0)
  dom : ∀ t > 0, state t ∈ A.domain
  heat : ∀ t > 0, HasDerivAt state ((b - m.energy) • state t - A.H (state t)) t

variable {m : Modes μ} {b : ℝ} {A : Charged m b F}

theorem Charged.action_label (A : Charged m b F) {t : ℝ} (ht : 0 ≤ t) :
    A.E (m.label t) ∈ A.domain ∧ A.H (A.E (m.label t)) =
      (b + ⟪m.sourceVec, m.label t⟫) • A.E (m.label t) - A.create (m.label t) (m.velocity ht) := by
  rw [sub_eq_add_neg, ← map_neg]
  apply A.action
  filter_upwards [Lp.coeFn_neg (m.velocity ht), m.characteristic ht] with x hx h
  rw [hx, Pi.neg_apply, h, neg_neg]

theorem Evolution.pair_derivative (T : Evolution A) {τ s : ℝ} (hs : s ∈ Ioo 0 τ) :
    HasDerivAt (fun t => ⟪T.state (τ - t), A.E (m.label t)⟫)
      (m.rate s * ⟪T.state (τ - s), A.E (m.label s)⟫) s := by
  have hp := sub_pos.mpr hs.2
  have h₁ := (T.heat (τ-s) hp).scomp s ((hasDerivAt_id' s).const_sub τ)
  have h₂ := (A.derivative (m.label s)).comp_hasDerivAt s
    ((m.label_derivative hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
  have hc := HasDerivAt.inner ℝ h₁ h₂
  convert hc using 1
  obtain ⟨hd, hact⟩ := A.action_label hs.1.le
  simp only [Function.comp_apply, real_inner_smul_left, inner_sub_left,
    A.symmetric _ (T.dom (τ-s) hp) _ hd, hact, inner_sub_right, real_inner_smul_right,
    m.rate_eq hs.1.le]
  ring

/-- Identification by backward pairing. The only scalar input is an antiderivative
of the explicit mode integral m.rate, vanishing at zero. -/
theorem Evolution.vacuum (T : Evolution A) {D : ℝ → ℝ} (h₀ : D 0 = 0)
    (hc : ContinuousOn D (Ici 0)) (hd : ∀ t > 0, HasDerivAt D (m.rate t) t)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ⟪T.state τ, A.E 0⟫ = exp (-(D τ)) := by
  rcases hτ.eq_or_lt with h | h
  · subst τ
    simp [T.start, A.gram, h₀]
  let f (s : ℝ) := exp (-(D s)) * ⟪T.state (τ-s), A.E (m.label s)⟫
  have hl : ContinuousOn m.label (Ici 0) := fun _ ht =>
    (m.label_derivative ht).continuousWithinAt
  have he : Continuous A.E := continuous_iff_continuousAt.mpr fun x => (A.derivative x).continuousAt
  have hs : ContinuousOn (fun s => T.state (τ-s)) (Icc 0 τ) :=
    T.cont.comp (continuous_const.sub continuous_id).continuousOn fun _ hx => sub_nonneg.mpr hx.2
  have hcont : ContinuousOn f (Icc 0 τ) :=
    (Real.continuous_exp.comp_continuousOn (hc.mono Icc_subset_Ici_self).neg).mul
      (hs.inner (he.comp_continuousOn (hl.mono Icc_subset_Ici_self)))
  have hz (s : ℝ) (hs : s ∈ Ioo 0 τ) : HasDerivAt f 0 s := by
    convert (hd s hs.1).neg.exp.mul (T.pair_derivative hs) using 1
    simp only [Pi.neg_apply]
    ring
  obtain ⟨s, _, hs'⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h hcont hz
  have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp hs'.symm).resolve_right
    (sub_ne_zero.mpr h.ne'))
  simpa [f, h₀, T.start, A.gram] using heq.symm

theorem Exponentials.inner_create (A : Exponentials μ F) (f v : Lp ℝ 2 μ) :
    ⟪A.E f, A.create f v⟫ = ⟪f, v⟫ * ‖A.E f‖ ^ 2 := by
  have h : HasDerivAt (fun t : ℝ => f + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add f
  have h₁ := HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (A.E f))
    ((A.derivative _).comp_hasDerivAt 0 h)
  have h₂ := (HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) f) h).exp
  simp only [Function.comp_def, A.gram, zero_smul, add_zero, inner_zero_left] at h₁ h₂
  rw [← real_inner_self_eq_norm_sq, A.gram, mul_comm]
  exact h₁.unique h₂

theorem Modes.label_pair (m : Modes μ) {t : ℝ} (ht : 0 ≤ t) :
    m.rate t - ⟪m.label t, m.velocity ht⟫ = m.rate (2*t) := by
  rw [m.rate_eq ht, m.rate_eq (by positivity : 0 ≤ 2*t)]
  rw [add_sub_assoc, L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [m.label_ae ht, m.label_ae (by positivity : 0 ≤ 2*t), m.velocity_ae ht,
    m.source.coeFn_toLp] with x ht₁ ht₂ hv hg
  unfold Modes.sourceVec
  simp only [RCLike.inner_apply, conj_trivial, hg, hv, ht₁, ht₂, Modes.coord, Modes.speed,
    show -(2 * t * m.ω x) = -(t * m.ω x) + -(t * m.ω x) by ring, Real.exp_add]
  ring

/-- The Rayleigh quotient of a normalizable coherent trial vector, for every
finite t. The limit yields the infimum even when no minimizing vector exists. -/
theorem Charged.rayleigh_label (A : Charged m b F) {t : ℝ} (ht : 0 ≤ t) :
    ⟪A.E (m.label t), A.H (A.E (m.label t))⟫ / ‖A.E (m.label t)‖ ^ 2 =
      b - m.energy + m.rate (2*t) := by
  have hp : 0 < ‖A.E (m.label t)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, A.gram]; positivity
  rw [(A.action_label ht).2, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, A.toExponentials.inner_create, ← m.label_pair ht, m.rate_eq ht]
  rw [div_eq_iff hp.ne']
  ring

/-- Standard annihilation-field quadratic form of the unshifted Hamiltonian.
On its operator domain, dΓ(ω) contributes ω‖aₓψ‖² and the source contributes
2g(x)⟪aₓψ, ψ⟫. No sign restriction on the field or lower bound is supplied. -/
def Charged.HasBoseForm (A : Charged m b F) : Prop :=
  ∀ ψ ∈ A.domain, ∃ a : X → F,
    let q := fun x => m.ω x * ‖a x‖ ^ 2 + 2 * m.g x * ⟪a x, ψ⟫
    Integrable q μ ∧ ⟪ψ, A.H ψ⟫ = b * ‖ψ‖ ^ 2 + ∫ x, q x ∂μ

theorem Charged.lower_bound (A : Charged m b F) (hf : A.HasBoseForm)
    {ψ : F} (h : ψ ∈ A.domain) :
    (b - m.energy) * ‖ψ‖ ^ 2 ≤ ⟪ψ, A.H ψ⟫ := by
  obtain ⟨a, hi, heq⟩ := hf ψ h
  rw [heq, sub_mul, sub_eq_add_neg, add_le_add_iff_left, Modes.energy, ← integral_mul_const,
    ← integral_neg]
  apply integral_mono_ae (m.shift.mul_const _).neg hi
  filter_upwards [m.pos] with x hx
  have hn := mul_nonneg hx.le (sq_nonneg ‖a x + (m.g x / m.ω x) • ψ‖)
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hn
  simp only [Pi.neg_apply]
  field_simp at hn ⊢
  nlinarith

def Charged.rayleigh (A : Charged m b F) : Set ℝ :=
  {r | ∃ ψ ∈ A.domain, ψ ≠ 0 ∧ ⟪ψ, A.H ψ⟫ / ‖ψ‖ ^ 2 = r}

theorem Charged.bottom (A : Charged m b F) (hf : A.HasBoseForm) :
    IsGLB A.rayleigh (b - m.energy) := by
  constructor
  · rintro _ ⟨ψ, h, hn, rfl⟩
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn))).mpr (A.lower_bound hf h)
  · intro q hq
    have hlim := (m.rate_tends_zero.comp
      (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num))).const_add
        (b - m.energy)
    rw [add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    apply hq
    refine ⟨A.E (m.label t), (A.action_label ht).1, ?_, A.rayleigh_label ht⟩
    intro hz
    have hp := A.gram (m.label t) (m.label t)
    rw [hz, inner_zero_left] at hp
    exact (exp_pos _).ne hp

end UV.RigidFinish
