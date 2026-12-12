import UV.RigidFinishEndpoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Operator domain and uniqueness of the strong charged orbit

Linearity of the operator graph is derived before totalizing it on the
ambient space. Backward pairing against a second orbit proves uniqueness
on the nonnegative half-line and identifies the two-time Gram kernel.
-/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

namespace UV.RigidFinish

variable {X F : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace Kernel

variable (K : Kernel (Lp ℝ 2 μ) F) (m : Modes μ) (b : ℝ)

theorem form_add {φ ψ : F} {u v : X → F} (hφ : K.FormVector m φ u)
    (hψ : K.FormVector m ψ v) : K.FormVector m (φ + ψ) (u+v) := by
  refine ⟨hφ.1.add hψ.1, ?_, ?_⟩
  · apply ((hφ.2.1.add hψ.2.1).const_mul 2).mono'
      (m.measurable.aestronglyMeasurable.mul ((hφ.1.add hψ.1).norm.pow 2))
    filter_upwards [m.pos] with x hx
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u x) (v x)) 2
    have ht : ‖u x + v x‖^2 ≤ 2 * (‖u x‖^2 + ‖v x‖^2) := by
      nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]
    linarith [mul_le_mul_of_nonneg_left ht hx.le]
  · intro f k hk
    obtain ⟨hi,he⟩ := hφ.2.2 f k hk
    obtain ⟨hj,hf⟩ := hψ.2.2 f k hk
    simp only [Pi.add_apply, inner_add_left, mul_add, he, hf]
    exact ⟨hi.add hj, (integral_add hi hj).symm⟩

theorem graph_add {φ ψ y z : F} (hy : K.Graph m b φ y) (hz : K.Graph m b ψ z) :
    K.Graph m b (φ+ψ) (y+z) := by
  obtain ⟨u,hu,hy⟩ := hy
  obtain ⟨v,hv,hz⟩ := hz
  refine ⟨u+v, K.form_add m hu hv, ?_⟩
  intro χ w hw
  have he : density m χ (φ+ψ) w (u+v) = fun x => density m χ φ w u x + density m χ ψ w v x := by
    funext x
    simp only [density, Pi.add_apply, inner_add_right]
    ring
  obtain ⟨hi,h₁⟩ := hy _ _ hw
  obtain ⟨hj,h₂⟩ := hz _ _ hw
  rw [he]
  refine ⟨hi.add hj, ?_⟩
  rw [inner_add_right, inner_add_right, h₁, h₂, integral_add hi hj]
  ring

variable [CompleteSpace F]

theorem graph_zero : K.Graph m b 0 0 := by
  obtain ⟨k, hk⟩ := m.trunc_eligible 0 0
  simpa only [zero_smul] using K.graph_smul m b (K.graph_E m b hk) 0

def operatorDomain : Submodule ℝ F where
  carrier := {ψ | ∃ y, K.Graph m b ψ y}
  zero_mem' := ⟨_, K.graph_zero m b⟩
  add_mem' := by
    rintro φ ψ ⟨y,hy⟩ ⟨z,hz⟩
    exact ⟨_, K.graph_add m b hy hz⟩
  smul_mem' := by
    rintro c ψ ⟨y,hy⟩
    exact ⟨_, K.graph_smul m b hy c⟩

/-- Actual linear restriction to its domain. -/
def operatorLinear : K.operatorDomain m b →ₗ[ℝ] F where
  toFun ψ := K.operator m b ψ
  map_add' φ ψ := K.operator_eq m b (K.graph_add m b (K.operator_graph m b φ.2)
    (K.operator_graph m b ψ.2))
  map_smul' c ψ := K.operator_eq m b (K.graph_smul m b (K.operator_graph m b ψ.2) c)

theorem operator_linear_symmetric (φ ψ : K.operatorDomain m b) :
    ⟪K.operatorLinear m b φ, (ψ : F)⟫ = ⟪(φ : F), K.operatorLinear m b ψ⟫ :=
  K.graph_symm m b (K.operator_graph m b φ.2) (K.operator_graph m b ψ.2)

end Kernel

namespace Evolution

variable {m : Modes μ} {b : ℝ} {A : Charged m b F}

/-- The self-pairing identity holds for any two strong evolutions from the
same vacuum. Only the symmetric operator and the evolution equations enter. -/
theorem two_time (T U : Evolution A) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪T.state s, U.state t⟫ = ⟪T.state (s+t), A.E 0⟫ := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [U.start]
  let f (r : ℝ) := ⟪T.state (s+t-r), U.state r⟫
  have hleft : ContinuousOn (fun r => T.state (s+t-r)) (Icc 0 t) := by
    apply T.cont.comp (continuous_const.sub continuous_id).continuousOn
    intro r hr
    exact sub_nonneg.mpr (hr.2.trans (le_add_of_nonneg_left hs))
  have hcont : ContinuousOn f (Icc 0 t) := hleft.inner (U.cont.mono Icc_subset_Ici_self)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt f 0 r := by
    have hp : 0 < s+t-r := by linarith [hr.2]
    have h₁ := (T.heat _ hp).scomp r ((hasDerivAt_id' r).const_sub (s+t))
    convert HasDerivAt.inner ℝ h₁ (U.heat r hr.1) using 1
    simp only [Function.comp_apply, inner_sub_right, real_inner_smul_left, inner_sub_left,
      real_inner_smul_right, A.symmetric _ (T.dom _ hp) _ (U.dom _ hr.1)]
    ring
  obtain ⟨r, _, hr⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h hcont hd
  have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp hr.symm).resolve_right
    (sub_ne_zero.mpr h.ne'))
  simpa [f, U.start] using heq

theorem unique (T U : Evolution A) {t : ℝ} (ht : 0 ≤ t) : T.state t = U.state t := by
  have hpair : ⟪T.state t - U.state t, T.state t - U.state t⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, T.two_time T ht ht, T.two_time U ht ht,
      U.two_time T ht ht, U.two_time U ht ht]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hpair)

end Evolution

namespace Polarization
open UV.SectorPlane UV.ContinueRigidLaw

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (P : Polarization) (K : Kernel (Lp ℝ 2 modeMeasure) F)
  (e core : ℝ) {a : ℝ} {v : Spatial} (ha : 0 < a) (hv : ‖v‖ < 1)

theorem charged_orbit_unique (T : Evolution (P.charged K e core ha hv)) :
    EqOn T.state (P.chargedOrbit K e core ha hv).state (Ici 0) :=
  fun _ ht => T.unique _ ht

theorem charged_two_time (T : Evolution (P.charged K e core ha hv)) {μ : Measure ℝ}
    (h : P.IsLaw e (P.chargedOrbit K e core ha hv) μ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    laplaceTransform μ (s+t) = ENNReal.ofReal ⟪T.state s, T.state t⟫ := by
  rw [T.two_time T hs ht, P.charged_orbit_unique K e core ha hv T (add_nonneg hs ht)]
  exact h.2 _ (add_nonneg hs ht)

end Polarization
end UV.RigidFinish

namespace UV.RigidFinish
variable {X F : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The unshifted source has arbitrarily small relative form bound. This
controls the absolute integral, including both signs of the charge. -/
theorem Modes.source_bound (m : Modes μ) (ψ : F) {u : X → F}
    (hm : AEStronglyMeasurable u μ) (hu : Integrable (fun x => m.ω x * ‖u x‖^2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => 2 * m.g x * ⟪u x,ψ⟫) μ ∧
    (∫ x, |2 * m.g x * ⟪u x,ψ⟫| ∂μ) ≤
      ε * (∫ x, m.ω x * ‖u x‖^2 ∂μ) + m.energy * (‖ψ‖^2 / ε) := by
  let f (x : X) := ε * (m.ω x * ‖u x‖^2) + (m.g x ^ 2 / m.ω x) * (‖ψ‖^2/ε)
  have hi : Integrable f μ := (hu.const_mul _).add (m.shift.mul_const _)
  have hpoint : ∀ᵐ x ∂μ, |2 * m.g x * ⟪u x,ψ⟫| ≤ f x := by
    filter_upwards [m.pos] with x hx
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
      (by positivity : 0 ≤ 2 * |m.g x|)).trans
    unfold f
    have hs := sq_nonneg (ε * m.ω x * ‖u x‖ - |m.g x| * ‖ψ‖)
    rw [sub_sq, mul_pow |m.g x|, sq_abs] at hs
    field_simp
    linarith
  have hi' : Integrable (fun x => 2 * m.g x * ⟪u x,ψ⟫) μ := by
    apply hi.mono' ((m.source.aestronglyMeasurable.const_mul _).mul
      (hm.inner aestronglyMeasurable_const))
    exact hpoint
  refine ⟨hi', (integral_mono_ae hi'.abs hi hpoint).trans_eq ?_⟩
  unfold f
  rw [integral_add (hu.const_mul _) (m.shift.mul_const _), integral_const_mul, integral_mul_const]
  rfl

theorem Kernel.domain_dense [CompleteSpace F] (K : Kernel (Lp ℝ 2 μ) F)
    (m : Modes μ) (b : ℝ) : (K.operatorDomain m b).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  apply K.total
  intro f
  have hc := (K.differentiable f).continuousAt.tendsto.comp (m.trunc_tends f)
  have hz (n : ℕ) : ⟪K.E (m.trunc f n),y⟫ = 0 := by
    obtain ⟨k,hk⟩ := m.trunc_eligible f n
    exact hy _ ⟨_, K.graph_E m b hk⟩
  rw [inner_zero_right]
  exact tendsto_nhds_unique ((hc.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))).congr'
    (Filter.Eventually.of_forall hz)) tendsto_const_nhds

end UV.RigidFinish
