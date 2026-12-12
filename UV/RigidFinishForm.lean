import UV.RigidFinishGram
import UV.RigidFinishSpectrum

/-!
# The rigid Hamiltonian from the unshifted Bose form

Use the exponential-vector definition of real symmetric Fock space. For
a vector ψ the annihilation field aₓψ is specified weakly, by duality with
the creation operator on exponential tests. The form domain requires
finite ∫ ω‖aₓψ‖². The graph of the Hamiltonian is defined by representation
of the unshifted form against all form vectors. No spectral information
enters these definitions.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal RealInnerProductSpace Topology

namespace UV.RigidFinish

variable {X F : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

namespace Modes

variable (m : Modes μ)

theorem product_integrable (f k : Lp ℝ 2 μ) : Integrable (fun x => f x * k x) μ := by
  simpa only [RCLike.inner_apply, conj_trivial] using L2.integrable_inner (𝕜 := ℝ) k f

theorem energy_integrable {f k : Lp ℝ 2 μ}
    (hk : ∀ᵐ x ∂μ, k x = m.ω x * f x + m.g x) :
    Integrable (fun x => m.ω x * f x ^ 2) μ := by
  apply ((product_integrable k f).sub (product_integrable m.sourceVec f)).congr
  filter_upwards [hk, m.source.coeFn_toLp] with x hx hg
  simp only [Pi.sub_apply, sourceVec, hx, hg]
  ring

theorem test_integrable {f k : Lp ℝ 2 μ}
    (hk : ∀ᵐ x ∂μ, k x = m.ω x * f x + m.g x) :
    Integrable (fun x => k x ^ 2 / m.ω x) μ := by
  apply ((product_integrable k f).add ((product_integrable m.sourceVec f).add m.shift)).congr
  filter_upwards [hk, m.source.coeFn_toLp, m.pos] with x hx hg hω
  simp only [Pi.add_apply, sourceVec, hx, hg]
  field_simp

end Modes

namespace Kernel

variable (K : Kernel (Lp ℝ 2 μ) F) (m : Modes μ) (b : ℝ)

/-- Duality on exponential vectors, tested against finite weighted-norm
smearings. The number of soft photons need not have finite mean. -/
def FormVector (ψ : F) (u : X → F) : Prop :=
  AEStronglyMeasurable u μ ∧ Integrable (fun x => m.ω x * ‖u x‖ ^ 2) μ ∧
  ∀ f k : Lp ℝ 2 μ, Integrable (fun x => k x ^ 2 / m.ω x) μ →
    Integrable (fun x => k x * ⟪u x, K.E f⟫) μ ∧
    ⟪ψ, fderiv ℝ K.E f k⟫ = ∫ x, k x * ⟪u x, K.E f⟫ ∂μ

omit [CompleteSpace F] in
theorem form_smul {ψ : F} {u : X → F} (h : K.FormVector m ψ u) (c : ℝ) :
    K.FormVector m (c • ψ) (fun x => c • u x) := by
  refine ⟨h.1.const_smul c, ?_, ?_⟩
  · apply (h.2.1.const_mul (‖c‖ ^ 2)).congr
    apply ae_of_all
    intro x
    dsimp only
    rw [norm_smul, mul_pow]
    ring
  · intro f k hk
    obtain ⟨hi, he⟩ := h.2.2 f k hk
    have hpoint (x : X) :
        k x * ⟪c • u x, K.E f⟫ = c * (k x * ⟪u x, K.E f⟫) := by
      rw [real_inner_smul_left]; ring
    simp_rw [hpoint, real_inner_smul_left, he, integral_const_mul]
    exact ⟨hi.const_mul _, True.intro⟩

theorem form_E {f : Lp ℝ 2 μ} (hf : Integrable (fun x => m.ω x * f x ^ 2) μ) :
    K.FormVector m (K.E f) (fun x => f x • K.E f) := by
  refine ⟨(Lp.aestronglyMeasurable f).smul aestronglyMeasurable_const, ?_, ?_⟩
  · apply (hf.mul_const (‖K.E f‖ ^ 2)).congr
    apply ae_of_all
    intro x
    dsimp only
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
  · intro h k _
    simp only [real_inner_smul_left, K.create_matrix, ← mul_assoc]
    refine ⟨(Modes.product_integrable k f).mul_const _, ?_⟩
    rw [integral_mul_const, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]

/-- dΓ(ω), creation, and annihilation, in this order. -/
def density (m : Modes μ) (φ ψ : F) (u v : X → F) (x : X) : ℝ :=
  m.ω x * ⟪u x, v x⟫ + m.g x * (⟪u x, ψ⟫ + ⟪φ, v x⟫)

/-- Representation of the unshifted form by a Hilbert vector. -/
def Graph (ψ y : F) : Prop :=
  ∃ v : X → F, K.FormVector m ψ v ∧
    ∀ (φ : F) (u : X → F), K.FormVector m φ u →
      Integrable (density m φ ψ u v) μ ∧
      ⟪φ,y⟫ = b * ⟪φ,ψ⟫ + ∫ x, density m φ ψ u v x ∂μ

omit [CompleteSpace F] in
theorem graph_symm {φ ψ y z : F} (h : K.Graph m b φ y) (h' : K.Graph m b ψ z) :
    ⟪y,ψ⟫ = ⟪φ,z⟫ := by
  obtain ⟨u, hu, hy⟩ := h
  obtain ⟨v, hv, hz⟩ := h'
  rw [real_inner_comm, (hy _ _ hv).2, (hz _ _ hu).2, real_inner_comm ψ φ]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  rw [density, density, real_inner_comm (v x) (u x), real_inner_comm (v x) φ,
    real_inner_comm ψ (u x), add_comm ⟪v x,φ⟫]

omit [CompleteSpace F] in
theorem graph_smul {ψ y : F} (h : K.Graph m b ψ y) (c : ℝ) :
    K.Graph m b (c • ψ) (c • y) := by
  obtain ⟨v, hv, hy⟩ := h
  refine ⟨_, K.form_smul m hv c, ?_⟩
  intro φ u hu
  have hpoint : density m φ (c • ψ) u (fun x => c • v x) =
      fun x => c * density m φ ψ u v x := by
    funext x
    simp only [density, real_inner_smul_right]
    ring
  rw [hpoint]
  refine ⟨(hy _ _ hu).1.const_mul _, ?_⟩
  rw [real_inner_smul_right, real_inner_smul_right, integral_const_mul, (hy _ _ hu).2]
  ring

theorem graph_E {f k : Lp ℝ 2 μ} (hk : ∀ᵐ x ∂μ, k x = m.ω x * f x + m.g x) :
    K.Graph m b (K.E f) ((b + ⟪m.sourceVec,f⟫) • K.E f + fderiv ℝ K.E f k) := by
  refine ⟨_, K.form_E m (m.energy_integrable hk), ?_⟩
  intro φ u hu
  obtain ⟨hi, he⟩ := hu.2.2 f k (m.test_integrable hk)
  have h₁ := (Modes.product_integrable f m.sourceVec).mul_const ⟪φ,K.E f⟫
  have hpoint : density m φ (K.E f) u (fun x => f x • K.E f) =ᵐ[μ]
      fun x => (f x * m.sourceVec x) * ⟪φ,K.E f⟫ + k x * ⟪u x,K.E f⟫ := by
    filter_upwards [hk, m.source.coeFn_toLp] with x hx hg
    simp only [density, real_inner_smul_right, Modes.sourceVec, hg, hx]
    ring
  refine ⟨(h₁.add hi).congr hpoint.symm, ?_⟩
  rw [integral_congr_ae hpoint, integral_add h₁ hi, integral_mul_const, inner_add_right,
    real_inner_smul_right, he, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

end Kernel

namespace Modes

variable (m : Modes μ)

def band (n : ℕ) : Set X := {x | m.ω x ≤ n}

theorem measurable_band (n : ℕ) : MeasurableSet (m.band n) :=
  measurableSet_le m.measurable measurable_const

def trunc (f : Lp ℝ 2 μ) (n : ℕ) : Lp ℝ 2 μ :=
  ((Lp.memLp f).indicator (m.measurable_band n)).toLp _

theorem trunc_ae (f : Lp ℝ 2 μ) (n : ℕ) :
    ⇑(m.trunc f n) =ᵐ[μ] (m.band n).indicator (⇑f) := MemLp.coeFn_toLp _

theorem trunc_eligible (f : Lp ℝ 2 μ) (n : ℕ) :
    ∃ k : Lp ℝ 2 μ, ∀ᵐ x ∂μ, k x = m.ω x * m.trunc f n x + m.g x := by
  have h : MemLp (fun x => m.ω x * m.trunc f n x) 2 μ := by
    apply ((Lp.memLp f).const_mul (n:ℝ)).of_le
      (m.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
    filter_upwards [m.pos, m.trunc_ae f n] with x hx ht
    rw [Pi.mul_apply, ht]
    by_cases hn : x ∈ m.band n
    · rw [indicator_of_mem hn, norm_mul, norm_mul, Real.norm_eq_abs (m.ω x), Real.norm_eq_abs (n : ℝ),
        abs_of_pos hx, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    · rw [indicator_of_notMem hn, mul_zero, norm_zero]
      exact norm_nonneg _
  exact ⟨(h.add m.source).toLp _, MemLp.coeFn_toLp _⟩

/-- Only used to show totality of the operator graph. The evolution
and threshold proofs do not take any limit of cutoff Hamiltonians. -/
theorem trunc_tends (f : Lp ℝ 2 μ) : Tendsto (m.trunc f) atTop (𝓝 f) := by
  let err (n : ℕ) (x : X) := ((m.band n).indicator (⇑f) x - f x)^2
  have hlim : Tendsto (fun n => ∫ x, err n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => f x ^ 2)
    · exact Eventually.of_forall fun n =>
        (((Lp.aestronglyMeasurable f).indicator (m.measurable_band n)).sub
          (Lp.aestronglyMeasurable f)).pow 2
    · apply Eventually.of_forall
      intro n
      apply ae_of_all
      intro x
      by_cases h : x ∈ m.band n
      · simp [err, h, sq_nonneg]
      · simp [err, h, Real.norm_eq_abs]
    · exact (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    · apply ae_of_all
      intro x
      obtain ⟨N,hN⟩ := exists_nat_ge (m.ω x)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have h : x ∈ m.band n := hN.trans (Nat.cast_le.mpr hn)
      simp [err, h]
  rw [integral_zero] at hlim
  have hs := hlim.sqrt
  rw [sqrt_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply hs.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [m.trunc_ae f n, Lp.coeFn_sub (m.trunc f n) f] with x ht hs
  simp only [err, hs, Pi.sub_apply, ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end Modes

namespace Kernel

variable (K : Kernel (Lp ℝ 2 μ) F) (m : Modes μ) (b : ℝ)

/-- The form graph is single-valued. Symmetry against the dense operator
test family avoids a choice or a uniqueness assumption on field representatives. -/
theorem graph_unique {ψ y z : F} (hy : K.Graph m b ψ y) (hz : K.Graph m b ψ z) : y = z := by
  apply K.total
  intro f
  have hc := (K.differentiable f).continuousAt.tendsto.comp (m.trunc_tends f)
  have he : ∀ n, ⟪K.E (m.trunc f n), y⟫ = ⟪K.E (m.trunc f n), z⟫ := by
    intro n
    obtain ⟨k,hk⟩ := m.trunc_eligible f n
    rw [← K.graph_symm m b (K.graph_E m b hk) hy, ← K.graph_symm m b (K.graph_E m b hk) hz]
  exact tendsto_nhds_unique ((hc.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))).congr'
    (Eventually.of_forall he)) (hc.inner tendsto_const_nhds)

def operator (ψ : F) : F := by
  classical
  exact if h : ∃ y, K.Graph m b ψ y then h.choose else 0

theorem operator_eq {ψ y : F} (h : K.Graph m b ψ y) : K.operator m b ψ = y := by
  have he : ∃ y, K.Graph m b ψ y := ⟨_, h⟩
  rw [operator, dif_pos he]
  exact K.graph_unique m b he.choose_spec h

theorem operator_graph {ψ : F} (h : ∃ y, K.Graph m b ψ y) :
    K.Graph m b ψ (K.operator m b ψ) := by
  rw [K.operator_eq m b h.choose_spec]
  exact h.choose_spec

def hamiltonian : Charged m b F where
  toExponentials := K.vectors
  H := K.operator m b
  domain := {ψ | ∃ y, K.Graph m b ψ y}
  symmetric := fun _ h _ h' =>
    K.graph_symm m b (K.operator_graph m b h) (K.operator_graph m b h')
  action := fun _ _ hk => ⟨⟨_, K.graph_E m b hk⟩, K.operator_eq m b (K.graph_E m b hk)⟩

theorem hamiltonian_homogeneous : (K.hamiltonian m b).Homogeneous := by
  intro ψ h c
  have hh := K.graph_smul m b (K.operator_graph m b h) c
  exact ⟨⟨_, hh⟩, K.operator_eq m b hh⟩

theorem hamiltonian_form : (K.hamiltonian m b).HasBoseForm := by
  intro ψ h
  obtain ⟨u,hu,hq⟩ := K.operator_graph m b h
  obtain ⟨hi,he⟩ := hq ψ u hu
  refine ⟨u, ?_⟩
  have heq : density m ψ ψ u u =
      fun x => m.ω x * ‖u x‖ ^ 2 + 2 * m.g x * ⟪u x,ψ⟫ := by
    funext x
    rw [density, real_inner_self_eq_norm_sq, real_inner_comm ψ (u x)]
    ring
  rw [heq] at hi he
  rw [real_inner_self_eq_norm_sq] at he
  exact ⟨hi,he⟩

end Kernel
end UV.RigidFinish
