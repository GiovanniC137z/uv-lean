import UV.CompletionNormalSpinInverse
import UV.CompletionRadialHeatOrder
import Lean.Util.CollectAxioms

/-! Positive spectral heat for the actual repulsive spin inverse.

Every Green eigenvalue is positive by its classical equation and
Dirichlet traces. Positivity of heat is then proved from the actual
shifted resolvent equation and the strong Euler limit. It is not an
input property of an unspecified semigroup.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (nonnegativeRadial nonnegativeRadial_isClosed
  spectralResolvent spectralHeat spectralHeat_euler_limit spectralHeat_mem_of_resolvent
  spectralResolvent_green_identity bounded_operator_nonnegative_of_continuous_forcing)
open scoped Topology InnerProductSpace

namespace UV.NormalSpin

theorem greenOperator_eigenvalue_positive {ν e : ℝ} (hν : 0 < ν)
    {f : RealRadialL2} (hf : f ≠ 0) (he : greenOperator hν f = e • f) : 0 < e := by
  have hen : e ≠ 0 := UV.ExpandedRadialOperator.eigenvalue_ne_zero _
    (greenOperator_injective hν) hf he
  obtain ⟨u, g, hC, h₀, h₁, hfu, hu, hg⟩ := greenOperator_classical_mode hν hen f he
  by_contra! hneg
  have hq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < potential ν r-e⁻¹ := by
    linarith [potential_positive hν hr.1, inv_nonpos.mpr hneg]
  have hz := UV.ExpandedRadialOperator.positivePotential_dirichlet_unique
    (fun r => potential ν r-e⁻¹) u g hq hC.continuousOn h₀ h₁ hu hg
  apply hf
  apply Lp.ext
  filter_upwards [hfu, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc,
    Lp.coeFn_zero ℝ 2 radialMeasure] with r hr hR hZ
  exact hr.trans ((hz r ⟨hR.1.le, hR.2⟩).trans hZ.symm)

theorem greenOperator_spectral_form {ι : Type*} {ν : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (f : RealRadialL2) :
    HasSum (fun i => e i * ⟪b i, f⟫_ℝ ^ 2) ⟪greenOperator hν f, f⟫_ℝ := by
  convert b.hasSum_inner_mul_inner (greenOperator hν f) f using 1
  funext i
  have hS := greenOperator_symmetric hν f (b i)
  change ⟪greenOperator hν f, b i⟫_ℝ = ⟪f, greenOperator hν (b i)⟫_ℝ at hS
  rw [hS, he, inner_smul_right, real_inner_comm f (b i)]
  ring

theorem greenOperator_nonnegative {ν : ℝ} (hν : 0 < ν) (f : RealRadialL2) :
    0 ≤ ⟪greenOperator hν f, f⟫_ℝ := by
  obtain ⟨ι, b, e, he⟩ := greenOperator_eigenbasis hν
  rw [← (greenOperator_spectral_form hν b e he f).tsum_eq]
  exact tsum_nonneg (fun i => mul_nonneg
    (greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i)).le (sq_nonneg _))

def realResolvent {ι : Type*} {ν : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (t : ℝ) :
    RealRadialL2 →L[ℝ] RealRadialL2 :=
  spectralResolvent b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr
      (greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i))).le) t

def realHeat {ι : Type*} {ν : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (t : ℝ) :
    RealRadialL2 →L[ℝ] RealRadialL2 :=
  spectralHeat b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr
      (greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i))).le) t

theorem realResolvent_green_identity {ι : Type*} {ν t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ht : 0 < t) (f : RealRadialL2) :
    greenOperator hν (t⁻¹ • (f-realResolvent hν b e he t f)) = realResolvent hν b e he t f :=
  spectralResolvent_green_identity (greenOperator hν) (greenOperator_symmetric hν) b e
    (fun i => greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i)) he ht f

theorem greenResponse_differential_equation {ν : ℝ} (hν : 0 < ν)
    (f : ℝ → ℝ) (hf : Continuous f) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (greenResponse ν (regularRadial f hf)) (greenGradient ν f r) r ∧
      HasDerivAt (greenGradient ν f)
        (potential ν r*greenResponse ν (regularRadial f hf) r-f r) r := by
  have H (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      greenResponse ν (regularRadial f hf) x = greenApplied ν f x :=
    greenResponse_at_continuous hν _ f hf (regularRadial_coe f hf) hx
  constructor
  · apply (green_solves hν f hf hr).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact H x hx
  · rw [H r hr]
    exact (green_solves hν f hf hr).2

theorem realResolvent_continuous_nonnegative {ι : Type*} {ν t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ht : 0 < t)
    (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ r, 0 ≤ f r) :
    nonnegativeRadial (realResolvent hν b e he t (regularRadial f hf)) := by
  let v := realResolvent hν b e he t (regularRadial f hf)
  let g : RealRadialL2 := t⁻¹ • (regularRadial f hf-v)
  let u := greenResponse ν g
  have hG : greenOperator hν g = v := realResolvent_green_identity hν b e he ht _
  have hu : Continuous u := greenResponse_continuous hν g
  have hrep : ∀ᵐ r ∂radialMeasure, v r = u r := by
    simpa only [hG] using greenOperator_coe hν g
  let F := fun r => t⁻¹*(f r-u r)
  have hF : Continuous F := continuous_const.mul (hf.sub hu)
  have hreg : regularRadial F hF = g := by
    apply Lp.ext
    filter_upwards [regularRadial_coe F hF,
      Lp.coeFn_smul t⁻¹ (regularRadial f hf-v), Lp.coeFn_sub (regularRadial f hf) v,
      regularRadial_coe f hf, hrep] with r hfr hgs hsub hff hv
    change regularRadial F hF r = (t⁻¹ • (regularRadial f hf-v)) r
    rw [hfr, hgs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hff, hv]
  have hODE (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt u (greenGradient ν F r) r ∧
        HasDerivAt (greenGradient ν F) (potential ν r*u r-F r) r := by
    simpa only [hreg] using greenResponse_differential_equation hν F hF hr
  have hbar := UV.ExpandedRadialOperator.scalar_barrier_principle
    u (greenGradient ν F) hu.continuousOn
    (by change 0 ≤ greenResponse ν g 0; rw [(greenResponse_dirichlet ν g).1])
    (by change 0 ≤ greenResponse ν g 1; rw [(greenResponse_dirichlet ν g).2])
    (fun r hr => (hODE r hr).1) (fun r hr hn => by
      have hFn : 0 < F r := mul_pos (inv_pos.mpr ht) (by linarith [hf₀ r])
      exact ⟨_, sub_neg.mpr ((mul_neg_of_pos_of_neg (potential_positive hν hr.1) hn).trans hFn),
        (hODE r hr).2⟩)
  filter_upwards [hrep, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr hs
  rw [hr]
  exact hbar r ⟨hs.1.le, hs.2⟩

theorem realResolvent_nonnegative {ι : Type*} {ν t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ht : 0 < t) :
    ∀ f, nonnegativeRadial f → nonnegativeRadial (realResolvent hν b e he t f) :=
  bounded_operator_nonnegative_of_continuous_forcing _
    (realResolvent_continuous_nonnegative hν b e he ht)

theorem realHeat_euler_limit {ι : Type*} {ν t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ht : 0 ≤ t) (f : RealRadialL2) :
    Tendsto (fun n : ℕ => (realResolvent hν b e he (t/n))^[n] f)
      atTop (𝓝 (realHeat hν b e he t f)) :=
  spectralHeat_euler_limit b (fun i => (e i)⁻¹) _ ht f

theorem realHeat_nonnegative {ι : Type*} {ν t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ht : 0 < t)
    (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (realHeat hν b e he t f) :=
  spectralHeat_mem_of_resolvent b (fun i => (e i)⁻¹) _ nonnegativeRadial_isClosed
    (fun _ hs u hu => realResolvent_nonnegative hν b e he hs u hu) ht f hf

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin heat audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.greenOperator_eigenvalue_positive,
    `UV.NormalSpin.greenOperator_spectral_form,
    `UV.NormalSpin.greenOperator_nonnegative,
    `UV.NormalSpin.realResolvent_green_identity,
    `UV.NormalSpin.greenResponse_differential_equation,
    `UV.NormalSpin.realResolvent_continuous_nonnegative,
    `UV.NormalSpin.realResolvent_nonnegative,
    `UV.NormalSpin.realHeat_euler_limit,
    `UV.NormalSpin.realHeat_nonnegative]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin heat root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin heat axiom {dependency}"
  Lean.logInfo m!"Normal spin heat roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin heat namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin heat transitive axioms: {state.axioms.toList}"
