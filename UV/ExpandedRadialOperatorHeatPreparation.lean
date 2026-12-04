import UV.ExpandedRadialOperatorTestSpace
import UV.ExpandedRadialOperatorHeatSemigroup
import UV.ExpandedRadialOperatorForcing
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import UV.ExpandedRadialOperatorHeatConstruction
import UV.ExpandedHilbertSchmidtPreparation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

/-! Actual radial heat positivity and prepared traces.

The three pending source blocks below have explicitly closed sections
and unchanged public declarations. They share one ordinary source-module
compile and transitive axiom gate; the originals are preserved with hashes. -/

/-! ## ExpandedRadialOperatorHeatPositivity -/

/-! Closed-cone and spectral Euler positivity for actual radial heat.
The generic closed-set argument is available to both charged and neutral
realizations. The charged resolvent is proved from its actual Green ODE. -/

/-! ## ExpandedRadialOperatorPositiveCone -/

/-! The actual nonnegative cone in real radial L² is closed. Positivity
of a bounded operator can therefore be established on continuous
nonnegative forcing, using the already proved smooth-test density. -/

noncomputable section PositiveCone

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.ExpandedRadialOperator

def nonnegativeRadial (f : RealRadialL2) : Prop :=
  ∀ᵐ r ∂radialMeasure, 0 ≤ f r

theorem nonnegativeRadial_iff_posPart (f : RealRadialL2) :
    nonnegativeRadial f ↔ Lp.posPart f = f := by
  constructor
  · intro hf
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart f, hf] with r hr hn
    rw [hr, max_eq_left hn]
  · intro hf
    filter_upwards [Lp.coeFn_posPart f] with r hr
    rw [hf] at hr
    rw [hr]
    exact le_max_right _ _

theorem nonnegativeRadial_isClosed : IsClosed {f : RealRadialL2 | nonnegativeRadial f} := by
  have hset : {f : RealRadialL2 | nonnegativeRadial f} =
      {f : RealRadialL2 | Lp.posPart f = f} := by
    ext f
    exact nonnegativeRadial_iff_posPart f
  rw [hset]
  exact isClosed_eq Lp.continuous_posPart continuous_id

theorem regularRadial_posPart (f : ℝ → ℝ) (hf : Continuous f) :
    Lp.posPart (regularRadial f hf) =
      regularRadial (fun r => max (f r) 0) (hf.max continuous_const) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (regularRadial f hf), regularRadial_coe f hf,
    regularRadial_coe (fun r => max (f r) 0) (hf.max continuous_const)] with r hp hr hm
  rw [hp, hr, hm]

theorem bounded_operator_nonnegative_of_continuous_forcing
    (T : RealRadialL2 →L[ℝ] RealRadialL2)
    (hT : ∀ (f : ℝ → ℝ) (hf : Continuous f), (∀ r, 0 ≤ f r) →
      nonnegativeRadial (T (regularRadial f hf))) :
    ∀ f : RealRadialL2, nonnegativeRadial f → nonnegativeRadial (T f) := by
  intro f hf
  let Q : Set RealRadialL2 := {x | nonnegativeRadial (T x)}
  have hQ : IsClosed Q := nonnegativeRadial_isClosed.preimage T.continuous
  have hmap : MapsTo (Lp.posPart : RealRadialL2 → RealRadialL2)
      (Set.range radialTestEmbedding) Q := by
    rintro _ ⟨u, rfl⟩
    change nonnegativeRadial (T (Lp.posPart (regularRadial u u.property.1.continuous)))
    rw [regularRadial_posPart]
    exact hT _ _ (fun r => le_max_right _ _)
  have h := map_mem_closure Lp.continuous_posPart (radialTestRange_dense f) hmap
  rw [hQ.closure_eq, (nonnegativeRadial_iff_posPart f).mp hf] at h
  exact h

end UV.ExpandedRadialOperator

end PositiveCone


/-! ## ExpandedRadialOperatorResolvent -/

/-! Positive resolvents of the actual singular radial operator. Their
spectral construction satisfies the exact Green inverse equation; the
ODE maximum principle proves preservation of the actual nonnegative
L² cone, first for continuous forcing and then by density. -/

noncomputable section Resolvent

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology InnerProductSpace

namespace UV.ExpandedRadialOperator

def resolventCoefficient (rate t : ℝ) : ℝ := (1 + max t 0 * rate)⁻¹

theorem resolventCoefficient_nonneg {rate : ℝ} (hrate : 0 ≤ rate) (t : ℝ) :
    0 ≤ resolventCoefficient rate t := by
  unfold resolventCoefficient
  positivity

theorem resolventCoefficient_le_one {rate : ℝ} (hrate : 0 ≤ rate) (t : ℝ) :
    resolventCoefficient rate t ≤ 1 := by
  have h : 1 ≤ 1 + max t 0 * rate := le_add_of_nonneg_right
    (mul_nonneg (le_max_right _ _) hrate)
  simpa only [inv_one] using inv_anti₀ zero_lt_one h

theorem resolventCoefficient_norm {rate : ℝ} (hrate : 0 ≤ rate) (t : ℝ) :
    ‖resolventCoefficient rate t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (resolventCoefficient_nonneg hrate t)]
  exact resolventCoefficient_le_one hrate t

def spectralResolvent {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) (t : ℝ) :
    E →L[ℝ] E :=
  spectralMultiplier b (fun i => resolventCoefficient (rate i) t)
    (fun i => resolventCoefficient_norm (hrate i) t)

theorem spectralResolvent_repr {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (t : ℝ) (f : E) (i : ι) :
    b.repr (spectralResolvent b rate hrate t f) i =
      resolventCoefficient (rate i) t * b.repr f i :=
  spectralMultiplier_repr b _ _ f i

theorem spectralResolvent_iterate_repr {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (t : ℝ) (n : ℕ) (f : E) (i : ι) :
    b.repr ((spectralResolvent b rate hrate t)^[n] f) i =
      (resolventCoefficient (rate i) t)^n * b.repr f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', spectralResolvent_repr, ih, pow_succ]
    ring

theorem symmetric_real_basis_coeff {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E →L[ℝ] E) (hG : G.toLinearMap.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (e : ι → ℝ) (he : ∀ i, G (b i) = e i • b i)
    (f : E) (i : ι) : b.repr (G f) i = e i * b.repr f i := by
  simp only [b.repr_apply_apply]
  have hG' : ⟪G (b i), f⟫_ℝ = ⟪b i, G f⟫_ℝ := hG (b i) f
  rw [← hG', he, real_inner_smul_left]

/-- Spectral resolvents solve the actual Green inverse equation for
any positive real Green eigenbasis. This is independent of the radial
potential and is shared by charged and neutral realizations. -/
theorem spectralResolvent_green_identity {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E →L[ℝ] E) (hG : G.toLinearMap.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (e : ι → ℝ) (hp : ∀ i, 0 < e i)
    (he : ∀ i, G (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (f : E) :
    G (t⁻¹ • (f-spectralResolvent b (fun i => (e i)⁻¹)
      (fun i => (inv_pos.mpr (hp i)).le) t f)) =
        spectralResolvent b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) t f := by
  apply b.repr.injective
  apply lp.ext
  funext i
  have hpi : 0 < e i := hp i
  have hd : 1+t*(e i)⁻¹ ≠ 0 := ne_of_gt (by positivity)
  rw [symmetric_real_basis_coeff G hG b e he,
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    map_sub, lp.coeFn_sub, Pi.sub_apply, spectralResolvent_repr]
  simp only [resolventCoefficient, max_eq_left ht.le]
  field_simp [ht.ne', (hp i).ne', hd]
  ring

/-- The same scalar comparison applies to neutral and charged radial
potentials. The positive resolvent shift makes a negative minimum
impossible even when the unshifted potential is merely nonnegative. -/
theorem shifted_dirichlet_ode_nonnegative (u g V f : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (hu : ContinuousOn u (Icc 0 1)) (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1)
    (hV : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ V r)
    (hf : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ f r)
    (hdu : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (g r) r)
    (hdg : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g ((V r+t⁻¹)*u r-t⁻¹*f r) r) :
    ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ u r := by
  apply scalar_barrier_principle u g hu hu0 hu1 hdu
  intro r hr hn
  have hshift : 0 < V r+t⁻¹ := add_pos_of_nonneg_of_pos (hV r hr) (inv_pos.mpr ht)
  exact ⟨_, sub_neg.mpr ((mul_neg_of_pos_of_neg hshift hn).trans_le
    (mul_nonneg (inv_nonneg.mpr ht.le) (hf r hr))), hdg r hr⟩

def realRadialResolvent {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (t : ℝ) :
    RealRadialL2 →L[ℝ] RealRadialL2 :=
  spectralResolvent b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i))).le) t

theorem realRadialResolvent_repr {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (t : ℝ)
    (f : RealRadialL2) (i : ι) :
    b.repr (realRadialResolvent hc b e he t f) i =
      resolventCoefficient ((e i)⁻¹) t * b.repr f i :=
  spectralMultiplier_repr b _ _ f i

theorem greenOperator_basis_coeff {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (f : RealRadialL2) (i : ι) :
    b.repr (greenOperator hc f) i = e i * b.repr f i :=
  symmetric_real_basis_coeff (greenOperator hc) (greenOperator_symmetric hc) b e he f i

theorem realRadialResolvent_green_identity {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 < t)
    (f : RealRadialL2) :
    greenOperator hc (t⁻¹ • (f - realRadialResolvent hc b e he t f)) =
      realRadialResolvent hc b e he t f :=
  spectralResolvent_green_identity (greenOperator hc) (greenOperator_symmetric hc) b e
    (fun i => greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)) he ht f

theorem realRadialResolvent_continuous_nonnegative {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 < t)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ r, 0 ≤ f r) :
    nonnegativeRadial (realRadialResolvent hc b e he t (regularRadial f hf)) := by
  let v := realRadialResolvent hc b e he t (regularRadial f hf)
  let g : RealRadialL2 := t⁻¹ • (regularRadial f hf - v)
  let u := greenResponse c g
  have hG : greenOperator hc g = v :=
    realRadialResolvent_green_identity hc b e he ht (regularRadial f hf)
  have hu : Continuous u := greenResponse_continuous hc g
  have hrep : ∀ᵐ r ∂radialMeasure, v r = u r := by
    simpa only [hG] using greenOperator_coe hc g
  let F := fun r => t⁻¹ * (f r - u r)
  have hF : Continuous F := continuous_const.mul (hf.sub hu)
  have hreg : regularRadial F hF = g := by
    apply Lp.ext
    filter_upwards [regularRadial_coe F hF,
      Lp.coeFn_smul t⁻¹ (regularRadial f hf - v),
      Lp.coeFn_sub (regularRadial f hf) v, regularRadial_coe f hf, hrep] with r hfr hgs hsub hff hv
    change regularRadial F hF r = (t⁻¹ • (regularRadial f hf - v)) r
    rw [hfr, hgs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hff, hv]
  have hODE (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt u (greenGradient c F r) r ∧
        HasDerivAt (greenGradient c F) (potential (3*c) r*u r-F r) r := by
    simpa only [hreg] using greenResponse_differential_equation hc F hF hr
  have hbar := scalar_barrier_principle u (greenGradient c F) hu.continuousOn
    (by change 0 ≤ greenResponse c g 0; rw [(greenResponse_dirichlet c g).1])
    (by change 0 ≤ greenResponse c g 1; rw [(greenResponse_dirichlet c g).2])
    (fun r hr => (hODE r hr).1) (fun r hr hn => by
      have hV : 0 < potential (3*c) r := by
        have hr0 := hr.1
        dsimp [potential]
        positivity
      have hFn : 0 < F r := mul_pos (inv_pos.mpr ht) (by linarith [hf0 r])
      exact ⟨_, sub_neg.mpr ((mul_neg_of_pos_of_neg hV hn).trans hFn), (hODE r hr).2⟩)
  filter_upwards [hrep, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr hs
  rw [hr]
  exact hbar r ⟨hs.1.le, hs.2⟩

theorem realRadialResolvent_nonnegative {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 < t) :
    ∀ f : RealRadialL2, nonnegativeRadial f →
      nonnegativeRadial (realRadialResolvent hc b e he t f) :=
  bounded_operator_nonnegative_of_continuous_forcing _
    (realRadialResolvent_continuous_nonnegative hc b e he ht)

end UV.ExpandedRadialOperator

end Resolvent


/-! ## ExpandedRadialOperatorHeatPositive -/

/-! Preservation of pointwise nonnegativity by the actual radial heat
operators follows from positive Euler resolvents and strong spectral
convergence. No Feynman–Kac formula or positivity premise for heat is
used. -/

noncomputable section HeatPositive

open Set Filter MeasureTheory
open UV.CollarEigenmode
open scoped Topology InnerProductSpace

namespace UV.ExpandedRadialOperator

def realRadialHeat {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (t : ℝ) :
    RealRadialL2 →L[ℝ] RealRadialL2 :=
  spectralHeat b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i))).le) t

theorem realRadialResolvent_iterate_repr {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (t : ℝ) (n : ℕ) (f : RealRadialL2) (i : ι) :
    b.repr ((realRadialResolvent hc b e he t)^[n] f) i =
      (resolventCoefficient ((e i)⁻¹) t)^n * b.repr f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', realRadialResolvent_repr, ih, pow_succ]
    ring

theorem resolventCoefficient_euler_limit {rate t : ℝ} (_hrate : 0 ≤ rate) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (resolventCoefficient rate (t/n))^n)
      atTop (𝓝 (heatCoefficient rate t)) := by
  have h := (Real.tendsto_one_add_div_pow_exp (t*rate)).inv₀ (Real.exp_ne_zero _)
  rw [← Real.exp_neg, ← heatCoefficient_of_nonneg rate ht] at h
  apply h.congr
  intro n
  rw [resolventCoefficient, max_eq_left (div_nonneg ht (Nat.cast_nonneg n)), inv_pow]
  congr 2
  ring

theorem spectralHeat_euler_limit {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    {t : ℝ} (ht : 0 ≤ t) (f : E) :
    Tendsto (fun n : ℕ => (spectralResolvent b rate hrate (t/n))^[n] f)
      atTop (𝓝 (spectralHeat b rate hrate t f)) := by
  let w (n : ℕ) (i : ι) := (resolventCoefficient (rate i) (t/n))^n
  have hw (n : ℕ) (i : ι) : ‖w n i‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (resolventCoefficient_norm (hrate i) _)
  have h := spectralMultiplier_tendsto b w (fun i => heatCoefficient (rate i) t) hw
    (fun i => heatCoefficient_norm_le_one (𝕜 := ℝ) (hrate i) t)
    (fun i => resolventCoefficient_euler_limit (hrate i) ht) f
  have hEq (n : ℕ) : (spectralResolvent b rate hrate (t/n))^[n] f =
      spectralMultiplier b (w n) (hw n) f := by
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [spectralResolvent_iterate_repr, spectralMultiplier_repr]
  exact h.congr (fun n => (hEq n).symm)

/-- A closed set preserved by all positive spectral resolvents is
preserved by the resulting heat semigroup. In particular, either radial
realization can instantiate this with its actual nonnegative L² cone. -/
theorem spectralHeat_mem_of_resolvent {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    {K : Set E} (hK : IsClosed K)
    (hR : ∀ s : ℝ, 0 < s → MapsTo (spectralResolvent b rate hrate s) K K)
    {t : ℝ} (ht : 0 < t) (f : E) (hf : f ∈ K) :
    spectralHeat b rate hrate t f ∈ K := by
  apply hK.mem_of_tendsto (spectralHeat_euler_limit b rate hrate ht.le f)
  apply Eventually.of_forall
  intro n
  cases n with
  | zero => simpa using hf
  | succ n =>
    have hs : 0 < t/(n+1 : ℕ) := div_pos ht (by positivity)
    have hi (m : ℕ) : ((spectralResolvent b rate hrate (t/(n+1 : ℕ)))^[m] f) ∈ K := by
      induction m with
      | zero => simpa using hf
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact hR _ hs ih
    exact hi (n+1)

theorem realRadialHeat_euler_limit {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 ≤ t)
    (f : RealRadialL2) :
    Tendsto (fun n : ℕ => (realRadialResolvent hc b e he (t/n))^[n] f)
      atTop (𝓝 (realRadialHeat hc b e he t f)) :=
  spectralHeat_euler_limit b (fun i => (e i)⁻¹) _ ht f

theorem realRadialHeat_nonnegative {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 < t)
    (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (realRadialHeat hc b e he t f) :=
  spectralHeat_mem_of_resolvent b (fun i => (e i)⁻¹) _ nonnegativeRadial_isClosed
    (fun _s hs x hx => realRadialResolvent_nonnegative hc b e he hs x hx) ht f hf

theorem complexRadialBasis_embed_coeff {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (f : RealRadialL2) (i : ι) :
    (complexRadialBasis b).repr (complexEmbed f) i = (b.repr f i : ℂ) := by
  rw [HilbertBasis.repr_apply_apply, complexRadialBasis_apply, inner_complexEmbed,
    HilbertBasis.repr_apply_apply]

theorem complexRadialHeat_complexEmbed {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (t : ℝ) (f : RealRadialL2) :
    complexRadialHeat hc b e he t (complexEmbed f) =
      complexEmbed (realRadialHeat hc b e he t f) := by
  apply (complexRadialBasis b).repr.injective
  apply lp.ext
  funext i
  rw [complexRadialHeat_repr, complexRadialBasis_embed_coeff, complexRadialBasis_embed_coeff]
  change _ = ((b.repr (spectralHeat b (fun i => (e i)⁻¹) _ t f) i : ℝ) : ℂ)
  rw [spectralHeat_repr, Complex.ofReal_mul]
  rfl

end UV.ExpandedRadialOperator

end HeatPositive

/-! ## ExpandedRadialOperatorPreparation -/

/-!
Time measurability and positive normalization of actual prepared collars.
The unbounded spatial weight is recovered on each literal eigenvector
from one already constructed collar column. Its Gaussian regularizations
are continuous in L². This identifies and controls the adjoint columns,
so the prepared trace is a countable sum of measurable positive terms.
-/

noncomputable section Preparation

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure collarHSSq weightedCollarMultiplier)
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

namespace UV.ExpandedRadialOperator

private theorem exp_nonpos_norm_sub_le {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    ‖Real.exp x - Real.exp y‖ ≤ ‖x-y‖ := by
  have h := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => Real.differentiableAt_exp)
    (fun z hz => show ‖deriv Real.exp z‖ ≤ (1 : ℝ) by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr hz) hy hx
  simpa only [one_mul] using h

private theorem gaussianRadial_memLp (u : ComplexRadialL2) (s : ℝ) :
    MemLp (fun r : ℝ => (Real.exp (-(max s 0 * r^2)) : ℂ) * u r) 2 radialMeasure := by
  apply (Lp.memLp u).of_le_mul (c := 1)
  · have hcont : Continuous (fun r : ℝ => (Real.exp (-(max s 0 * r^2)) : ℂ)) := by
      fun_prop
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  · filter_upwards with r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (sq_nonneg r))))

def gaussianRadialVector (u : ComplexRadialL2) (s : ℝ) : ComplexRadialL2 :=
  (gaussianRadial_memLp u s).toLp
    (fun r : ℝ => (Real.exp (-(max s 0 * r^2)) : ℂ) * u r)

theorem gaussianRadialVector_coe (u : ComplexRadialL2) (s : ℝ) :
    ∀ᵐ r ∂radialMeasure, gaussianRadialVector u s r =
      (Real.exp (-(max s 0 * r^2)) : ℂ) * u r :=
  (gaussianRadial_memLp u s).coeFn_toLp

theorem gaussianRadialVector_norm_sub (u : ComplexRadialL2) (s a : ℝ) :
    ‖gaussianRadialVector u s-gaussianRadialVector u a‖ ≤
      ‖max s 0-max a 0‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [gaussianRadialVector_coe u s, gaussianRadialVector_coe u a,
    Lp.coeFn_sub (gaussianRadialVector u s) (gaussianRadialVector u a),
    ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hs ha hd hr
  rw [hd, Pi.sub_apply, hs, ha, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
    Complex.norm_real]
  have hexp := exp_nonpos_norm_sub_le
    (neg_nonpos.mpr (mul_nonneg (le_max_right s 0) (sq_nonneg r)))
    (neg_nonpos.mpr (mul_nonneg (le_max_right a 0) (sq_nonneg r)))
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖-(max s 0*r^2)- -(max a 0*r^2)‖ := hexp
    _ = ‖max s 0-max a 0‖ * r^2 := by
      rw [show -(max s 0*r^2)- -(max a 0*r^2) = -(max s 0-max a 0)*r^2 by ring,
        norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ‖max s 0-max a 0‖ := mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ hr.1.le hr.2)

theorem gaussianRadialVector_continuous (u : ComplexRadialL2) :
    Continuous (gaussianRadialVector u) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hbound : Tendsto (fun s : ℝ => ‖max s 0-max a 0‖ * ‖u‖) (𝓝 a) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ => ‖max s 0-max a 0‖ * ‖u‖) := by fun_prop
    simpa only [sub_self, norm_zero, zero_mul] using
      hcont.continuousAt.tendsto (x := a)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => gaussianRadialVector_norm_sub u s a) hbound

theorem gaussianRadialVector_time_coe (u : ComplexRadialL2) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ r ∂radialMeasure, gaussianRadialVector u ((2*t)⁻¹) r =
      (Real.exp (-r^2/(2*t)) : ℂ) * u r := by
  filter_upwards [gaussianRadialVector_coe u ((2*t)⁻¹)] with r hr
  rw [hr, max_eq_left (inv_nonneg.mpr (by positivity : 0 ≤ 2*t)),
    show -((2*t)⁻¹*r^2) = -r^2/(2*t) by ring]

/-- Strongly continuous contraction families can be applied to a
continuously varying input without operator-norm continuity. -/
theorem spectralHeat_continuous_apply {X E ι 𝕜 : Type*} [TopologicalSpace X]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (time : X → ℝ) (htime : Continuous time) (v : X → E) (hv : Continuous v) :
    Continuous (fun x => spectralHeat b rate hrate (time x) (v x)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hbound (x : X) :
      ‖spectralHeat b rate hrate (time x) (v x)-spectralHeat b rate hrate (time a) (v a)‖ ≤
        ‖v x-v a‖ +
          ‖spectralHeat b rate hrate (time x) (v a)-spectralHeat b rate hrate (time a) (v a)‖ := by
    calc
      _ ≤ ‖spectralHeat b rate hrate (time x) (v x)-spectralHeat b rate hrate (time x) (v a)‖ +
          ‖spectralHeat b rate hrate (time x) (v a)-spectralHeat b rate hrate (time a) (v a)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add_right (by rw [← map_sub]; exact spectralHeat_norm _ _ _ _ _) _
  have hbase : Tendsto (fun x => spectralHeat b rate hrate (time x) (v a)) (𝓝 a)
      (𝓝 (spectralHeat b rate hrate (time a) (v a))) :=
    ((spectralHeat_continuous b rate hrate (v a)).comp htime).continuousAt.tendsto
  have hlim := (tendsto_iff_norm_sub_tendsto_zero.mp
    (hv.continuousAt (x := a)).tendsto).add (tendsto_iff_norm_sub_tendsto_zero.mp hbase)
  exact squeeze_zero (fun _ => norm_nonneg _) hbound (by simpa only [zero_add] using hlim)

/-- The adjoint of a realized real spatial multiplier after a symmetric
operator, on any vector for which the multiplied input lies in L². -/
theorem adjoint_real_weighted_column
    (A S : ComplexRadialL2 →L[ℂ] ComplexRadialL2) (hS : S.toLinearMap.IsSymmetric)
    (M : ℝ → ℝ)
    (hA : ∀ x, ∀ᵐ r ∂radialMeasure, A x r = (M r : ℂ) * S x r)
    (v w : ComplexRadialL2) (hw : ∀ᵐ r ∂radialMeasure, w r = (M r : ℂ) * v r) :
    A.adjoint v = S w := by
  apply ext_inner_right ℂ
  intro x
  have hS' : ⟪S w, x⟫_ℂ = ⟪w, S x⟫_ℂ := hS w x
  rw [ContinuousLinearMap.adjoint_inner_left, hS', L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA x, hw] with r ha hw'
  rw [ha, hw']
  change ⟪v r, (M r : ℂ) • S x r⟫_ℂ = ⟪(M r : ℂ) • v r, S x r⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_comm]

theorem retained_weighted_basis_memLp {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℝ) (A : ComplexRadialL2 →L[ℂ] ComplexRadialL2)
    (hA : ∀ x, ∀ᵐ r ∂radialMeasure, A x r =
      weightedCollarMultiplier F 1 r * complexRadialHeat hc b e he 1 x r) (i : ι) :
    MemLp (fun r => (Real.sqrt (F r) : ℂ) * complexRadialBasis b i r) 2 radialMeasure := by
  let B := complexRadialBasis b
  let rate := (e i)⁻¹
  let f (r : ℝ) := (Real.exp (rate+r^2/2) : ℂ) * A (B i) r
  have hm : MemLp f 2 radialMeasure := by
    apply (Lp.memLp (A (B i))).of_le_mul (c := Real.exp (rate+1/2))
    · have hcont : Continuous (fun r : ℝ => (Real.exp (rate+r^2/2) : ℂ)) := by fun_prop
      exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (A (B i)))
    · filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have hr2 : r^2 ≤ 1 := pow_le_one₀ hr.1.le hr.2
      linarith
  have hmode : complexRadialHeat hc b e he 1 (B i) =
      (Real.exp (-rate) : ℂ) • B i := by
    simpa only [B, rate, complexRadialBasis_apply, one_mul] using
      complexRadialHeat_on_mode hc b e he (by norm_num : (0 : ℝ) ≤ 1) i
  refine MemLp.ae_eq ?_ hm
  filter_upwards [hA (B i), Lp.coeFn_smul (Real.exp (-rate) : ℂ) (B i)] with r ha hs
  dsimp only [f]
  rw [ha, hmode, hs, Pi.smul_apply, smul_eq_mul]
  have hcancel : Real.exp (rate+r^2/2) * Real.exp (-r^2/2) * Real.exp (-rate) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    rw [show rate+r^2/2 + -r^2/2 + -rate = 0 by ring, Real.exp_zero]
  change (Real.exp (rate+r^2/2) : ℂ) *
    (((Real.sqrt (F r) * Real.exp (-r^2/(2*1)) : ℝ) : ℂ) *
      ((Real.exp (-rate) : ℂ) * B i r)) = (Real.sqrt (F r) : ℂ) * B i r
  rw [mul_one, Complex.ofReal_mul]
  calc
    _ = ((Real.exp (rate+r^2/2) * Real.exp (-r^2/2) * Real.exp (-rate) : ℝ) : ℂ) *
        ((Real.sqrt (F r) : ℂ) * B i r) := by push_cast; ring
    _ = _ := by rw [hcancel, Complex.ofReal_one, one_mul]

theorem retained_adjoint_column_continuous {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℝ) (A : ℝ → ComplexRadialL2 →L[ℂ] ComplexRadialL2)
    (hA : ∀ t : ℝ, 0 < t → ∀ x, ∀ᵐ r ∂radialMeasure,
      A t x r = weightedCollarMultiplier F t r * complexRadialHeat hc b e he t x r) (i : ι) :
    Continuous (fun t : Ioi (0 : ℝ) => (A t).adjoint (complexRadialBasis b i)) := by
  have hm := retained_weighted_basis_memLp hc b e he F (A 1) (hA 1 (by norm_num)) i
  let v : ComplexRadialL2 := hm.toLp
    (fun r => (Real.sqrt (F r) : ℂ) * complexRadialBasis b i r)
  have hv : ∀ᵐ r ∂radialMeasure, v r =
      (Real.sqrt (F r) : ℂ) * complexRadialBasis b i r := hm.coeFn_toLp
  have htime : Continuous (fun t : Ioi (0 : ℝ) => (2*(t : ℝ))⁻¹) :=
    (continuous_const.mul continuous_subtype_val).inv₀
      (fun t => (mul_pos (by norm_num) t.property).ne')
  have hG := (gaussianRadialVector_continuous v).comp htime
  have hheat : Continuous (fun t : Ioi (0 : ℝ) =>
      complexRadialHeat hc b e he t (gaussianRadialVector v ((2*(t : ℝ))⁻¹))) :=
    spectralHeat_continuous_apply (complexRadialBasis b) (fun i => (e i)⁻¹) _
      (fun t : Ioi (0 : ℝ) => (t : ℝ)) continuous_subtype_val _ hG
  apply hheat.congr
  intro t
  symm
  apply adjoint_real_weighted_column (A t) (complexRadialHeat hc b e he t)
    (spectralHeat_symmetric _ _ _ _) (fun r => Real.sqrt (F r)*Real.exp (-r^2/(2*(t : ℝ))))
    (hA t t.property) (complexRadialBasis b i) (gaussianRadialVector v ((2*(t : ℝ))⁻¹))
  filter_upwards [gaussianRadialVector_time_coe v t.property, hv] with r hg hv'
  rw [hg, hv', Complex.ofReal_mul]
  ring

/-- Extended nonnegative diagonal trace of the actual prepared
operator. Positivity and finite trace are proved below, not built into
the definition. -/
def preparedRadialTrace {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (A D : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re

theorem preparedRadialTrace_adjoint {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (A D : H →L[ℂ] H) :
    preparedRadialTrace b A D =
      ∑' i, ENNReal.ofReal (⟪D (A.adjoint (b i)), A.adjoint (b i)⟫_ℂ).re := by
  apply tsum_congr
  intro i
  exact congrArg (fun z : ℂ => ENNReal.ofReal z.re)
    (ContinuousLinearMap.adjoint_inner_right A (D (A.adjoint (b i))) (b i)).symm

theorem actual_prepared_trace_measurable {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℝ) (A : ℝ → ComplexRadialL2 →L[ℂ] ComplexRadialL2)
    (hA : ∀ t : ℝ, 0 < t → ∀ x, ∀ᵐ r ∂radialMeasure,
      A t x r = weightedCollarMultiplier F t r * complexRadialHeat hc b e he t x r)
    (D : ComplexRadialL2 →L[ℂ] ComplexRadialL2) :
    Measurable (fun t : Ioi (0 : ℝ) => preparedRadialTrace (complexRadialBasis b) (A t) D) := by
  letI : Countable ι := actual_green_index_countable hc b e he
  simp only [preparedRadialTrace_adjoint]
  apply Measurable.ennreal_tsum
  intro i
  have h := retained_adjoint_column_continuous hc b e he F A hA i
  exact ((Complex.continuous_re.comp ((D.continuous.comp h).inner h)).measurable).ennreal_ofReal

theorem preparedRadialTrace_eq_real_trace {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (A D : H →L[ℂ] H) (hD : D.IsPositive)
    (hs : Summable (fun i => (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re)) :
    preparedRadialTrace b A D =
      ENNReal.ofReal (∑' i, (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re) := by
  have hnonneg (i : ι) : 0 ≤ (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_right A (D (A.adjoint (b i))) (b i)]
    exact hD.re_inner_nonneg_left _
  unfold preparedRadialTrace
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs]

theorem preparedRadialTrace_pos_le {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (A D : H →L[ℂ] H) (hA : Summable (fun i => ‖A (b i)‖^2))
    (hAI : Function.Injective A) (hD : D.IsPositive) (hDn : D ≠ 0) :
    0 < preparedRadialTrace b A D ∧
      preparedRadialTrace b A D ≤ ENNReal.ofReal ‖D‖ *
        ∑' i, ENNReal.ofReal (‖A (b i)‖^2) := by
  obtain ⟨_hpos, hs, htrace, hbound⟩ :=
    UV.ExpandedHilbertSchmidt.bounded_positive_density b A D hA hAI hD hDn
  rw [preparedRadialTrace_eq_real_trace b A D hD hs,
    ← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖A (b i)‖) hA,
    ← ENNReal.ofReal_mul (norm_nonneg D)]
  exact ⟨ENNReal.ofReal_pos.mpr htrace, ENNReal.ofReal_le_ofReal hbound⟩

/-- The actual collars admit a finite and strictly positive joint
normalization for every nonzero bounded positive incoming operator.
The only spatial-growth premise is the displayed condition on the
literal multiplier; no kernel, trace or time-measurability identification
is assumed. -/
theorem exists_actual_prepared_joint_collar {ι : Type*} {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℝ) (hF : AEStronglyMeasurable F radialMeasure)
    (hFpos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < F r)
    (hFb : ∀ r ∈ Ioc (0 : ℝ) 1, F r ≤ Real.exp (logWeight C r)) :
    ∃ A : ℝ → ComplexRadialL2 →L[ℂ] ComplexRadialL2,
      (∀ t : ℝ, 0 < t →
        (∀ x, ∀ᵐ r ∂radialMeasure, A t x r =
          weightedCollarMultiplier F t r * complexRadialHeat hc b e he t x r) ∧
        Summable (fun i => ‖A t (complexRadialBasis b i)‖^2)) ∧
      ∀ D : ComplexRadialL2 →L[ℂ] ComplexRadialL2,
        D.IsPositive → D ≠ 0 → ∀ T : ℝ, 0 < T →
          0 < (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (1/(2*Real.pi*t)) *
            preparedRadialTrace (complexRadialBasis b) (A t) D) ∧
          (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (1/(2*Real.pi*t)) *
            preparedRadialTrace (complexRadialBasis b) (A t) D) ≠ ⊤ := by
  obtain ⟨A, hA, hJoint⟩ := exists_actual_joint_retained_collar hc hC b e he F hF
    (fun r hr => (hFpos r hr).le) hFb
  have hAI (t : ℝ) (ht : 0 < t) : Function.Injective (A t) := by
    apply weighted_heat_injective hc b e he t (weightedCollarMultiplier F t) _ (A t)
      (hA t ht).1
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    change ((Real.sqrt (F r)*Real.exp (-r^2/(2*t)) : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr
      (mul_pos (Real.sqrt_pos.mpr (hFpos r hr)) (Real.exp_pos _)).ne'
  refine ⟨A, (fun t ht => ⟨(hA t ht).1, (hA t ht).2.1⟩), ?_⟩
  intro D hD hDn T hT
  let J (t : ℝ) := ENNReal.ofReal (1/(2*Real.pi*t)) *
    preparedRadialTrace (complexRadialBasis b) (A t) D
  have hPoint (t : ℝ) (ht : 0 < t) :
      0 < preparedRadialTrace (complexRadialBasis b) (A t) D ∧
        preparedRadialTrace (complexRadialBasis b) (A t) D ≤
          ENNReal.ofReal ‖D‖ * collarHSSq (complexRadialBasis b) (A t) :=
    preparedRadialTrace_pos_le (complexRadialBasis b) (A t) D
      (hA t ht).2.1 (hAI t ht) hD hDn
  have hmTrace : AEMeasurable
      (fun t : ℝ => preparedRadialTrace (complexRadialBasis b) (A t) D)
      ((volume : Measure ℝ).restrict (Ioc 0 T)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
      (actual_prepared_trace_measurable hc b e he F A (fun t ht => (hA t ht).1) D)).mono_measure
        (Measure.restrict_mono_set volume Ioc_subset_Ioi_self)
  have hJmeas : AEMeasurable J ((volume : Measure ℝ).restrict (Ioc 0 T)) := by
    have hreturn : Measurable (fun t : ℝ => ENNReal.ofReal (1/(2*Real.pi*t))) := by fun_prop
    exact hreturn.aemeasurable.mul hmTrace
  have hJpos : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 T)), 0 < J t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    exact ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.ofReal_pos.mpr (by positivity), (hPoint t ht0).1⟩
  haveI : (ae ((volume : Measure ℝ).restrict (Ioc 0 T))).NeBot :=
    ae_restrict_neBot.mpr (by
      simpa only [Real.volume_Ioc, sub_zero] using (ENNReal.ofReal_pos.mpr hT).ne')
  have hJnotzero : ¬ J =ᵐ[((volume : Measure ℝ).restrict (Ioc 0 T))] 0 := by
    intro hz
    obtain ⟨t, ht, hzero⟩ := (hJpos.and hz).exists
    exact ht.ne' hzero
  have hJpositive : 0 < ∫⁻ t in Ioc (0 : ℝ) T, J t :=
    bot_lt_iff_ne_bot.mpr ((lintegral_eq_zero_iff' hJmeas).not.mpr hJnotzero)
  have hupper : (∫⁻ t in Ioc (0 : ℝ) T, J t) ≤ ENNReal.ofReal ‖D‖ *
      (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (1/(2*Real.pi*t)) *
        collarHSSq (complexRadialBasis b) (A t)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (mul_le_mul_left' (hPoint t ht.1).2
      (ENNReal.ofReal (1/(2*Real.pi*t)))).trans_eq (by ac_rfl)
  exact ⟨hJpositive, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hJoint T)) hupper⟩

end UV.ExpandedRadialOperator

end Preparation

/-! ## ExpandedPositiveRadialKernel -/

/-!
Pointwise positivity of a continuous kernel follows from preservation of
the actual nonnegative L² cone. Both hypotheses are explicit here; the
actual charged or neutral heat construction supplies them separately.
No positivity assumption about the kernel is used.
-/

noncomputable section PositiveRadialKernel

open Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.ExpandedPositiveRadialKernel

theorem continuous_nonnegative_of_ae (f : ℝ → ℝ) (hf : Continuous f)
    (hn : ∀ᵐ r ∂radialMeasure, 0 ≤ f r) :
    ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ f r := by
  have heq : (fun r => max (f r) 0) =ᵐ[radialMeasure] f := by
    filter_upwards [hn] with r hr
    exact max_eq_left hr
  have hpoint := Measure.eqOn_of_ae_eq heq
    (hf.max continuous_const).continuousOn hf.continuousOn
    (Ioc_subset_closure_interior (0 : ℝ) 1)
  intro r hr
  exact (le_max_right (f r) 0).trans_eq (hpoint hr)

theorem continuous_kernel_response (K : ℝ → ℝ → ℝ)
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (M : ℝ) (hM : ∀ r s, ‖K r s‖ ≤ M)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun r => ∫ s, K r s*f s ∂radialMeasure) := by
  apply continuous_of_dominated (bound := fun s => M*‖f s‖)
  · intro r
    exact ((hK.comp (continuous_const.prodMk continuous_id)).mul hf).aestronglyMeasurable
  · intro r
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM r s) (norm_nonneg _)
  · exact ((hf.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul M
  · exact Eventually.of_forall (fun s =>
      (hK.comp (continuous_id.prodMk continuous_const)).mul continuous_const)

theorem continuous_response_nonnegative
    (T : RealRadialL2 →L[ℝ] RealRadialL2)
    (hT : ∀ f : RealRadialL2, nonnegativeRadial f → nonnegativeRadial (T f))
    (K : ℝ → ℝ → ℝ)
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (M : ℝ) (hM : ∀ r s, ‖K r s‖ ≤ M)
    (hrep : ∀ f : RealRadialL2, ∀ᵐ r ∂radialMeasure,
      T f r = ∫ s, K r s*f s ∂radialMeasure)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ r, 0 ≤ f r) :
    ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ ∫ s, K r s*f s ∂radialMeasure := by
  have hnon : nonnegativeRadial (regularRadial f hf) := by
    filter_upwards [regularRadial_coe f hf] with r hr
    rw [hr]
    exact hf0 r
  apply continuous_nonnegative_of_ae _ (continuous_kernel_response K hK M hM f hf)
  filter_upwards [hT _ hnon, hrep (regularRadial f hf)] with r hn hr
  have heq : (∫ s, K r s*regularRadial f hf s ∂radialMeasure) =
      ∫ s, K r s*f s ∂radialMeasure := by
    apply integral_congr_ae
    filter_upwards [regularRadial_coe f hf] with s hs
    rw [hs]
  rwa [hr, heq] at hn

/-- An actual bounded operator that preserves nonnegative inputs has a
nonnegative bounded continuous kernel at every interior point. The test
function is the negative part of the fixed kernel row. -/
theorem continuous_kernel_nonnegative
    (T : RealRadialL2 →L[ℝ] RealRadialL2)
    (hT : ∀ f : RealRadialL2, nonnegativeRadial f → nonnegativeRadial (T f))
    (K : ℝ → ℝ → ℝ)
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (M : ℝ) (hM : ∀ r s, ‖K r s‖ ≤ M)
    (hrep : ∀ f : RealRadialL2, ∀ᵐ r ∂radialMeasure,
      T f r = ∫ s, K r s*f s ∂radialMeasure) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ K r s := by
  intro r hr
  let f : ℝ → ℝ := fun s => max (-K r s) 0
  have hf : Continuous f :=
    (hK.comp (continuous_const.prodMk continuous_id)).neg.max continuous_const
  have hf0 (s : ℝ) : 0 ≤ f s := le_max_right _ _
  have hprod (s : ℝ) : K r s*f s = -(f s)^2 := by
    dsimp only [f]
    by_cases hk : K r s ≤ 0
    · rw [max_eq_left (neg_nonneg.mpr hk)]
      ring
    · rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge hk))]
      ring
  have hpair : (∫ s, K r s*f s ∂radialMeasure) = -∫ s, (f s)^2 ∂radialMeasure := by
    simp_rw [hprod]
    rw [integral_neg]
  have hpositive := continuous_response_nonnegative T hT K hK M hM hrep f hf hf0 r hr
  have hzero : (∫ s, (f s)^2 ∂radialMeasure) = 0 := by
    rw [hpair] at hpositive
    exact le_antisymm (by linarith) (integral_nonneg (fun s => sq_nonneg _))
  have hfi : Integrable (fun s => (f s)^2) radialMeasure :=
    (hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsquare := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun s => sq_nonneg (f s))) hfi).mp hzero
  have hfeq : f =ᵐ[radialMeasure] 0 := by
    filter_upwards [hsquare] with s hs
    have hs' : (f s)^2 = 0 := hs
    exact pow_eq_zero hs'
  have hpoint := Measure.eqOn_of_ae_eq hfeq hf.continuousOn continuousOn_const
    (Ioc_subset_closure_interior (0 : ℝ) 1)
  intro s hs
  have hle : -K r s ≤ 0 := (le_max_left (-K r s) 0).trans_eq (hpoint hs)
  linarith

end UV.ExpandedPositiveRadialKernel

end PositiveRadialKernel

/-! The strict source gate also checks the complete shared-state axiom
closure of the explicitly inventoried heat declarations. -/

run_cmd do
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedRadialOperator.greenEigenmode,
    `UV.ExpandedRadialOperator.greenEigenmodeGradient,
    `UV.ExpandedRadialOperator.greenEigenmode_continuous,
    `UV.ExpandedRadialOperator.greenEigenmode_dirichlet,
    `UV.ExpandedRadialOperator.greenEigenmode_coe,
    `UV.ExpandedRadialOperator.greenEigenmode_ode,
    `UV.ExpandedRadialOperator.greenEigenmode_uniform_bound,
    `UV.ExpandedRadialOperator.greenEigenmode_low_energy_bound,
    `UV.ExpandedRadialOperator.fourth_power_exp_neg_le,
    `UV.ExpandedRadialOperator.heat_polynomial_bound,
    `UV.ExpandedRadialOperator.actual_green_eigenvalues_square_summable,
    `UV.ExpandedRadialOperator.spectralHeatDiagonal,
    `UV.ExpandedRadialOperator.actual_heat_diagonal_summable,
    `UV.ExpandedRadialOperator.actual_heat_diagonal_two_scale_bound,
    `UV.ExpandedRadialOperator.exists_actual_heat_diagonal_two_scale_bound,
    `UV.ExpandedRadialOperator.sequenceMultiplier,
    `UV.ExpandedRadialOperator.sequenceMultiplier_apply,
    `UV.ExpandedRadialOperator.sequenceMultiplier_norm,
    `UV.ExpandedRadialOperator.spectralMultiplier,
    `UV.ExpandedRadialOperator.spectralMultiplier_repr,
    `UV.ExpandedRadialOperator.spectralMultiplier_norm,
    `UV.ExpandedRadialOperator.spectralMultiplier_on_basis,
    `UV.ExpandedRadialOperator.spectralMultiplier_one,
    `UV.ExpandedRadialOperator.spectralMultiplier_mul,
    `UV.ExpandedRadialOperator.spectralMultiplier_tendsto,
    `UV.ExpandedRadialOperator.heatCoefficient,
    `UV.ExpandedRadialOperator.heatCoefficient_nonneg,
    `UV.ExpandedRadialOperator.heatCoefficient_le_one,
    `UV.ExpandedRadialOperator.heatCoefficient_of_nonneg,
    `UV.ExpandedRadialOperator.heatCoefficient_continuous,
    `UV.ExpandedRadialOperator.heatCoefficient_norm_le_one,
    `UV.ExpandedRadialOperator.spectralHeat,
    `UV.ExpandedRadialOperator.spectralHeat_repr,
    `UV.ExpandedRadialOperator.spectralHeat_norm,
    `UV.ExpandedRadialOperator.spectralHeat_injective,
    `UV.ExpandedRadialOperator.spectralHeat_on_basis,
    `UV.ExpandedRadialOperator.spectralHeat_zero,
    `UV.ExpandedRadialOperator.spectralHeat_add,
    `UV.ExpandedRadialOperator.spectralHeat_continuous,
    `UV.ExpandedRadialOperator.spectralHeat_symmetric,
    `UV.ExpandedRadialOperator.spectralHeat_energy,
    `UV.ExpandedRadialOperator.spectralHeat_nonneg,
    `UV.ExpandedRadialOperator.complexRadialHeat,
    `UV.ExpandedRadialOperator.complexRadialHeat_repr,
    `UV.ExpandedRadialOperator.complexRadialHeat_on_mode,
    `UV.ExpandedRadialOperator.complexRadialHeat_injective,
    `UV.ExpandedRadialOperator.heatRowCoefficient,
    `UV.ExpandedRadialOperator.heatRowCoefficient_norm_sq,
    `UV.ExpandedRadialOperator.heatRowSequence,
    `UV.ExpandedRadialOperator.complexHeatRow,
    `UV.ExpandedRadialOperator.complexHeatRow_repr,
    `UV.ExpandedRadialOperator.complexHeatRow_inner,
    `UV.ExpandedRadialOperator.complexHeatRow_norm_sq,
    `UV.ExpandedRadialOperator.complexRadialHeat_column_coe,
    `UV.ExpandedRadialOperator.exists_weighted_complexRadialHeat,
    `UV.ExpandedRadialOperator.actual_green_index_countable,
    `UV.ExpandedRadialOperator.spectralHeatDiagonal_nonneg,
    `UV.ExpandedRadialOperator.actual_heat_mode_uniform_bound,
    `UV.ExpandedRadialOperator.actual_heat_diagonal_continuous,
    `UV.ExpandedRadialOperator.actual_heat_diagonal_global_bound,
    `UV.ExpandedRadialOperator.actual_heat_diagonal_dirichlet,
    `UV.ExpandedRadialOperator.log_growth_weighted_heat_integrable,
    `UV.ExpandedRadialOperator.exists_log_growth_weighted_complexRadialHeat,
    `UV.ExpandedRadialOperator.log_growth_norm_implies_sq_growth,
    `UV.ExpandedRadialOperator.weighted_heat_injective,
    `UV.ExpandedRadialOperator.exists_actual_retained_collar,
    `UV.ExpandedRadialOperator.logWeight_subcubic_envelope,
    `UV.ExpandedRadialOperator.retained_two_scale_scalar_bound,
    `UV.ExpandedRadialOperator.actual_heat_diagonal_global_two_scale_bound,
    `UV.ExpandedRadialOperator.actual_retained_diagonal_bound,
    `UV.ExpandedRadialOperator.actual_retained_diagonal_joint_finite,
    `UV.ExpandedRadialOperator.exists_actual_joint_retained_collar,
    `UV.ExpandedRadialOperator.row_pairing_graph_closed,
    `UV.ExpandedRadialOperator.operator_row_representation_of_basis,
    `UV.ExpandedRadialOperator.complexRadialHeat_coe,
    `UV.ExpandedRadialOperator.normalizedHeatSlope,
    `UV.ExpandedRadialOperator.normalizedHeatSlope_bound,
    `UV.ExpandedRadialOperator.normalizedHeatSlope_tendsto,
    `UV.ExpandedRadialOperator.complexRadialHeat_generator,
    `UV.ExpandedCollarEnvelope.logEnvelope_le_logWeight,
    `UV.ExpandedCollarEnvelope.source_envelope_implies_heat_weight,
    `UV.ExpandedCollarEnvelope.weighted_determinant_envelope,
    `UV.ExpandedRadialOperator.nonnegativeRadial,
    `UV.ExpandedRadialOperator.nonnegativeRadial_iff_posPart,
    `UV.ExpandedRadialOperator.nonnegativeRadial_isClosed,
    `UV.ExpandedRadialOperator.regularRadial_posPart,
    `UV.ExpandedRadialOperator.bounded_operator_nonnegative_of_continuous_forcing,
    `UV.ExpandedRadialOperator.resolventCoefficient,
    `UV.ExpandedRadialOperator.resolventCoefficient_nonneg,
    `UV.ExpandedRadialOperator.resolventCoefficient_le_one,
    `UV.ExpandedRadialOperator.resolventCoefficient_norm,
    `UV.ExpandedRadialOperator.spectralResolvent,
    `UV.ExpandedRadialOperator.spectralResolvent_repr,
    `UV.ExpandedRadialOperator.spectralResolvent_iterate_repr,
    `UV.ExpandedRadialOperator.symmetric_real_basis_coeff,
    `UV.ExpandedRadialOperator.spectralResolvent_green_identity,
    `UV.ExpandedRadialOperator.shifted_dirichlet_ode_nonnegative,
    `UV.ExpandedRadialOperator.realRadialResolvent,
    `UV.ExpandedRadialOperator.realRadialResolvent_repr,
    `UV.ExpandedRadialOperator.greenOperator_basis_coeff,
    `UV.ExpandedRadialOperator.realRadialResolvent_green_identity,
    `UV.ExpandedRadialOperator.realRadialResolvent_continuous_nonnegative,
    `UV.ExpandedRadialOperator.realRadialResolvent_nonnegative,
    `UV.ExpandedRadialOperator.realRadialHeat,
    `UV.ExpandedRadialOperator.realRadialResolvent_iterate_repr,
    `UV.ExpandedRadialOperator.resolventCoefficient_euler_limit,
    `UV.ExpandedRadialOperator.spectralHeat_euler_limit,
    `UV.ExpandedRadialOperator.spectralHeat_mem_of_resolvent,
    `UV.ExpandedRadialOperator.realRadialHeat_euler_limit,
    `UV.ExpandedRadialOperator.realRadialHeat_nonnegative,
    `UV.ExpandedRadialOperator.complexRadialBasis_embed_coeff,
    `UV.ExpandedRadialOperator.complexRadialHeat_complexEmbed,
    `UV.ExpandedRadialOperator.gaussianRadialVector,
    `UV.ExpandedRadialOperator.gaussianRadialVector_coe,
    `UV.ExpandedRadialOperator.gaussianRadialVector_norm_sub,
    `UV.ExpandedRadialOperator.gaussianRadialVector_continuous,
    `UV.ExpandedRadialOperator.gaussianRadialVector_time_coe,
    `UV.ExpandedRadialOperator.spectralHeat_continuous_apply,
    `UV.ExpandedRadialOperator.adjoint_real_weighted_column,
    `UV.ExpandedRadialOperator.retained_weighted_basis_memLp,
    `UV.ExpandedRadialOperator.retained_adjoint_column_continuous,
    `UV.ExpandedRadialOperator.preparedRadialTrace,
    `UV.ExpandedRadialOperator.preparedRadialTrace_adjoint,
    `UV.ExpandedRadialOperator.actual_prepared_trace_measurable,
    `UV.ExpandedRadialOperator.preparedRadialTrace_eq_real_trace,
    `UV.ExpandedRadialOperator.preparedRadialTrace_pos_le,
    `UV.ExpandedRadialOperator.exists_actual_prepared_joint_collar,
    `UV.ExpandedPositiveRadialKernel.continuous_nonnegative_of_ae,
    `UV.ExpandedPositiveRadialKernel.continuous_kernel_response,
    `UV.ExpandedPositiveRadialKernel.continuous_response_nonnegative,
    `UV.ExpandedPositiveRadialKernel.continuous_kernel_nonnegative]
  for name in roots do
    unless env.contains name do throwError "Missing heat declaration {name}"
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let prefixes : Array Lean.Name := #[`UV.ExpandedRadialOperator,
    `UV.ExpandedCollarEnvelope, `UV.ExpandedPositiveRadialKernel]
  let generated := env.constants.toList.filterMap fun (name, _) =>
    if prefixes.any (·.isPrefixOf name) ||
        name.toString.startsWith "_private.UV.ExpandedRadialOperator" ||
        name.toString.startsWith "_private.UV.ExpandedPositiveRadialKernel" then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
    for name in generated do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless allowed.contains dependency do
      throwError "Unapproved heat axiom {dependency}"
  Lean.logInfo m!"Heat root inventory passed: {roots.size} declarations"
  Lean.logInfo m!"Heat namespace audit passed: {generated.length} declarations"
  Lean.logInfo m!"Heat transitive axioms: {state.axioms.toList}"
