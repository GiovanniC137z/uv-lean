import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Differentiation of the complete even weight on a fixed reference domain.
The coefficient algebra is commutative and may have nilpotents. -/
noncomputable section
open Filter MeasureTheory NormedSpace ContinuousLinearMap Metric
open scoped Topology

namespace UV.Pushforward

variable {U Ω A : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace Ω] [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Directional derivative along a fixed commuting source direction. -/
def variation (i : U) (G : U → A) (x : U) : A := fderiv ℝ G x i

def pushed (μ : Measure Ω) (w : U → Ω → A) (x : U) : A := ∫ z, w x z ∂μ

/-- In the manuscript's declared order of integration the fixed linear
pairing commutes with each admitted integral. This statement only uses
the inner sections and their outer integral. -/
theorem induced_iterated_source {J X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (ν : Measure Ω) (pair : E →L[ℝ] A)
    (w : J → X → Ω → E) (vac j : J)
    (hj : (∀ᵐ u ∂μ, Integrable (w j u) ν) ∧ Integrable (fun u => ∫ z, w j u z ∂ν) μ)
    (h₀ : (∀ᵐ u ∂μ, Integrable (w vac u) ν) ∧ Integrable (fun u => ∫ z, w vac u z ∂ν) μ)
    (hu : IsUnit (pair (∫ u, ∫ z, w vac u z ∂ν ∂μ))) :
    let W := fun (j₁ : J) (u : X) => ∫ z, pair (w j₁ u z) ∂ν
    let Z := fun j₁ => (∫ u, W j₁ u ∂μ) * Ring.inverse (∫ u, W vac u ∂μ)
    (∫ u, W j u ∂μ) = pair (∫ u, ∫ z, w j u z ∂ν ∂μ) ∧
    Z j = pair (∫ u, ∫ z, w j u z ∂ν ∂μ) * Ring.inverse (pair (∫ u, ∫ z, w vac u z ∂ν ∂μ)) ∧
    Z vac = 1 := by
  have he (s : J) (h : (∀ᵐ u ∂μ, Integrable (w s u) ν) ∧ Integrable (fun u => ∫ z, w s u z ∂ν) μ) :
      (∫ u, ∫ z, pair (w s u z) ∂ν ∂μ) = pair (∫ u, ∫ z, w s u z ∂ν ∂μ) := by
    rw [←pair.integral_comp_comm h.2]
    exact integral_congr_ae (h.1.mono fun _ hInt => pair.integral_comp_comm hInt)
  dsimp only
  rw [he j hj,he vac h₀,Ring.mul_inverse_cancel _ hu]
  exact ⟨rfl,rfl,rfl⟩

/-- Integrating out the eliminated variables on the common reference
domain and applying a fixed boundary/Berezin coefficient pairing gives
the same source as pairing the full product integral. One invertible
vacuum coefficient normalizes all source values, including the vacuum. -/
theorem induced_common_vacuum {J X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (ν : Measure Ω) [SFinite μ] [SFinite ν] (pair : E →L[ℝ] A)
    (w : J → X × Ω → E) (vac j : J) (hj : Integrable (w j) (μ.prod ν))
    (h₀ : Integrable (w vac) (μ.prod ν)) (hu : IsUnit (pair (∫ p, w vac p ∂(μ.prod ν)))) :
    let W := fun (J₁ : J) (u : X) => pair (∫ z, w J₁ (u,z) ∂ν)
    let Z := fun J₁ => (∫ u, W J₁ u ∂μ) * Ring.inverse (∫ u, W vac u ∂μ)
    (∫ u, W j u ∂μ) = pair (∫ p, w j p ∂(μ.prod ν)) ∧
    Z j = pair (∫ p, w j p ∂(μ.prod ν)) * Ring.inverse (pair (∫ p, w vac p ∂(μ.prod ν))) ∧
    Z vac = 1 := by
  have he (s : J) (h : Integrable (w s) (μ.prod ν)) :
      (∫ u, pair (∫ z, w s (u,z) ∂ν) ∂μ) = pair (∫ p, w s p ∂(μ.prod ν)) := by
    rw [pair.integral_comp_comm h.integral_prod_left, integral_prod _ h]
  dsimp only
  rw [he j hj,he vac h₀,Ring.mul_inverse_cancel _ hu]
  exact ⟨rfl,rfl,rfl⟩

/-- Local Bochner assumptions on the original integrand and its actual
Fréchet derivative. In finite coefficient dimension an integrable bound
for each coefficient yields a bound in any fixed norm. -/
structure DominatedVariation (μ : Measure Ω) (w : U → Ω → A) (x : U) : Prop where
  measurable : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (w u) μ
  value : Integrable (w x) μ
  derivative_measurable : AEStronglyMeasurable (fun z => fderiv ℝ (w · z) x) μ
  local_bound : ∃ r > 0, ∃ g : Ω → ℝ, Integrable g μ ∧
    ∀ᵐ z ∂μ, ∀ u ∈ ball x r, DifferentiableAt ℝ (w · z) u ∧ ‖fderiv ℝ (w · z) u‖ ≤ g z

omit [CompleteSpace A] in
theorem DominatedVariation.derivative {μ : Measure Ω} {w : U → Ω → A} {x : U}
    (H : DominatedVariation μ w x) :
    HasFDerivAt (pushed μ w) (∫ z, fderiv ℝ (w · z) x ∂μ) x ∧
      Integrable (fun z => fderiv ℝ (w · z) x) μ := by
  obtain ⟨r,hr,g,hg,hall⟩ := H.local_bound
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le hr H.measurable H.value H.derivative_measurable
    (hall.mono fun z hz u hu => (hz u hu).2) hg (hall.mono fun z hz u hu => (hz u hu).1.hasFDerivAt),?_⟩
  exact hg.mono' H.derivative_measurable (hall.mono fun z hz => (hz x (mem_ball_self hr)).2)

omit [CompleteSpace A] in
theorem DominatedVariation.direction {μ : Measure Ω} {w : U → Ω → A} {x : U}
    (H : DominatedVariation μ w x) (i : U) :
    variation i (pushed μ w) x = ∫ z, variation i (w · z) x ∂μ := by
  unfold variation
  rw [H.derivative.1.fderiv,integral_apply H.derivative.2]

omit [CompleteSpace A] in
/-- Both variations pass through the same pushforward. A single majorant
on the actual grouped mixed variation suffices at this stage. -/
theorem mixed_pushforward_variation {μ : Measure Ω} {w : U → Ω → A} {x : U} (i j : U)
    (H₁ : ∀ᶠ u in 𝓝 x, DominatedVariation μ w u)
    (H₂ : DominatedVariation μ (fun u z => variation i (w · z) u) x) :
    DifferentiableAt ℝ (variation i (pushed μ w)) x ∧
    variation j (variation i (pushed μ w)) x =
      ∫ z, variation j (variation i (w · z)) x ∂μ := by
  have he : variation i (pushed μ w) =ᶠ[𝓝 x] pushed μ (fun u z => variation i (w · z) u) :=
    H₁.mono fun _ h => h.direction i
  have hd := H₂.derivative.1.congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,?_⟩
  change fderiv ℝ (variation i (pushed μ w)) x j = _
  rw [hd.fderiv,integral_apply H₂.derivative.2]
  rfl

private theorem variation_exp {Q : U → A} {x : U} (hQ : DifferentiableAt ℝ Q x) (i : U) :
    variation i (fun u => exp ℝ (Q u)) x = exp ℝ (Q x) * variation i Q x := by
  have hd := (hasFDerivAt_exp (𝕂 := ℝ) (x := Q x)).comp x hQ.hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv i

private theorem variation_neg_exp {Q : U → A} {x : U} (hQ : DifferentiableAt ℝ Q x) (i : U) :
    variation i (fun u => exp ℝ (-Q u)) x = -(exp ℝ (-Q x) * variation i Q x) := by
  rw [variation_exp (Q := fun u => -Q u) hQ.neg]
  simp [variation]

private theorem inverse_log_variation (W L : U → A) (i : U) {x : U}
    (hL : DifferentiableAt ℝ L x) (he : (fun u => exp ℝ (-L u)) =ᶠ[𝓝 x] W) :
    variation i L x = -exp ℝ (L x) * variation i W x := by
  have hw : variation i W x = -(W x * variation i L x) := by
    rw [← he.self_of_nhds]
    exact (DFunLike.congr_fun he.symm.fderiv_eq i).trans (variation_neg_exp hL i)
  rw [hw,← he.self_of_nhds,neg_mul_neg,←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]

/-- A choice of a base logarithm gives a differentiable local negative-log
chart. Inverting the Banach-algebra exponential includes the nilpotent
coefficients and does not require a global logarithm. -/
theorem exists_negative_log_chart (a₀ : A) :
    ∃ ℓ : A → A, ℓ (exp ℝ a₀) = -a₀ ∧
      ∀ᶠ a in 𝓝 (exp ℝ a₀), DifferentiableAt ℝ ℓ a ∧ exp ℝ (-ℓ a) = a := by
  let F : A →L[ℝ] A := exp ℝ a₀ • (1 : A →L[ℝ] A)
  let G : A →L[ℝ] A := exp ℝ (-a₀) • (1 : A →L[ℝ] A)
  have hFG : Function.LeftInverse G F := by
    intro y
    change exp ℝ (-a₀) * (exp ℝ a₀ * y) = y
    rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul]
  have hGF : Function.RightInverse G F := by
    intro y
    change exp ℝ a₀ * (exp ℝ (-a₀) * y) = y
    rw [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]
  let e := ContinuousLinearEquiv.equivOfInverse F G hFG hGF
  have hD : HasFDerivAt (exp ℝ) (e : A →L[ℝ] A) a₀ := hasFDerivAt_exp
  have hC : ContDiffAt ℝ 1 (exp ℝ) a₀ := (exp_analytic a₀).contDiffAt
  let L := hC.localInverse hD le_rfl
  have hL : ContDiffAt ℝ 1 L (exp ℝ a₀) := hC.to_localInverse hD le_rfl
  have hr : ∀ᶠ a in 𝓝 (exp ℝ a₀), exp ℝ (L a) = a :=
    (hC.hasStrictFDerivAt' hD le_rfl).eventually_right_inverse
  refine ⟨fun a => -L a,congrArg Neg.neg (hC.localInverse_apply_image hD le_rfl),?_⟩
  filter_upwards [hL.eventually (by simp),hr] with a hd ha
  exact ⟨(hd.differentiableAt le_rfl).neg,by simpa using ha⟩

/-- Grouped Hessian with no pointwise logarithm of the microscopic weight.
The chart is any local negative logarithm of the even integrated body with
its germ of differentiability; no derivative values of that chart are given. -/
theorem grouped_log_pushforward {μ : Measure Ω} {w : U → Ω → A} {x : U}
    (i j : U) (ℓ : A → A)
    (hℓ : ∀ᶠ a in 𝓝 (pushed μ w x), DifferentiableAt ℝ ℓ a ∧ exp ℝ (-ℓ a) = a)
    (H₁ : ∀ᶠ u in 𝓝 x, DominatedVariation μ w u)
    (H₂ : DominatedVariation μ (fun u z => variation i (w · z) u) x) :
    let R := Ring.inverse (pushed μ w x)
    variation j (variation i (fun u => ℓ (pushed μ w u))) x =
      -R * (∫ z, variation j (variation i (w · z)) x ∂μ) + R^2 *
        (∫ z, variation i (w · z) x ∂μ) * (∫ z, variation j (w · z) x ∂μ) := by
  let W := pushed μ w
  let L := fun u => ℓ (W u)
  have hw := H₁.self_of_nhds.derivative.1
  have hloc := hw.continuousAt.tendsto.eventually hℓ
  have hL : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ L u := by
    filter_upwards [hloc,H₁] with u hu hdom
    exact hu.1.comp u hdom.derivative.1.differentiableAt
  have he : (fun u => exp ℝ (-L u)) =ᶠ[𝓝 x] W := hloc.mono fun _ hu => hu.2
  have hvi : variation i L =ᶠ[𝓝 x] fun u => -exp ℝ (L u) * variation i W u := by
    filter_upwards [hL,eventually_eventually_nhds.mpr he] with u hd hu
    exact inverse_log_variation W L i hd hu
  have h₂ := mixed_pushforward_variation i j H₁ H₂
  have hDe := (hasFDerivAt_exp (𝕂 := ℝ) (x := L x)).comp x hL.self_of_nhds.hasFDerivAt
  have hp := (hDe.neg.fun_mul h₂.1.hasFDerivAt).congr_of_eventuallyEq hvi
  have heR : exp ℝ (L x) = Ring.inverse (W x) := by
    rw [←he.self_of_nhds,Ring.inverse_exp,neg_neg]
  change fderiv ℝ (variation i L) x j = _
  rw [hp.fderiv]
  change -(exp ℝ (L x)) * variation j (variation i W) x +
    variation i W x * -(exp ℝ (L x) * variation j L x) = _
  rw [inverse_log_variation W L j hL.self_of_nhds he,heR,h₂.2,H₁.self_of_nhds.direction i,
    H₁.self_of_nhds.direction j]
  ring

/-- Differentiating the pointwise weight in a commuting local log chart.
The mixed score includes its direct second variation and product of firsts. -/
theorem exponential_weight_scores {Q : U → A} {x : U} (i j : U)
    (hQ : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ Q u)
    (hQi : DifferentiableAt ℝ (variation i Q) x) :
    variation j (variation i (fun u => exp ℝ (-Q u))) x =
      exp ℝ (-Q x) * (variation i Q x * variation j Q x - variation j (variation i Q) x) := by
  let w := fun u => exp ℝ (-Q u)
  have hw := (hasFDerivAt_exp (𝕂 := ℝ) (x := -Q x)).comp x hQ.self_of_nhds.hasFDerivAt.neg
  have he : variation i w =ᶠ[𝓝 x] fun u => -(w u * variation i Q u) :=
    hQ.mono fun _ h => variation_neg_exp h i
  have h := (hw.fun_mul hQi.hasFDerivAt).neg.congr_of_eventuallyEq he
  change fderiv ℝ (variation i w) x j = _
  rw [h.fderiv]
  change -(w x * variation j (variation i Q) x + variation i Q x *
    (w x * -(variation j Q x))) = _
  change _ = w x * _
  ring

/-- The actual complete weighted direct mark, minus the connected pair of
first marks. Microscopic negative logarithms need only agree with the weight
as germs for almost every integration point. The split score integrals
have separate integrability premises. -/
theorem source_score_hessian {μ : Measure Ω} (w Q : U → Ω → A) (x i j : U) (ℓ : A → A)
    (hweight : ∀ᵐ z ∂μ, (w · z) =ᶠ[𝓝 x] fun u => exp ℝ (-Q u z))
    (hQ : ∀ᵐ z ∂μ, (∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (Q · z) u) ∧
      DifferentiableAt ℝ (variation i (Q · z)) x)
    (hℓ : ∀ᶠ a in 𝓝 (pushed μ w x), DifferentiableAt ℝ ℓ a ∧ exp ℝ (-ℓ a) = a)
    (H₁ : ∀ᶠ u in 𝓝 x, DominatedVariation μ w u)
    (H₂ : DominatedVariation μ (fun u z => variation i (w · z) u) x)
    (hdirect : Integrable (fun z => w x z * variation j (variation i (Q · z)) x) μ)
    (hpair : Integrable (fun z => w x z * (variation i (Q · z) x * variation j (Q · z) x)) μ) :
    let R := Ring.inverse (pushed μ w x)
    let mean := fun F : Ω → A => R * ∫ z, w x z * F z ∂μ
    variation j (variation i (fun u => ℓ (pushed μ w u))) x =
      mean (fun z => variation j (variation i (Q · z)) x) -
      mean (fun z => variation i (Q · z) x * variation j (Q · z) x) +
      mean (fun z => variation i (Q · z) x) * mean (fun z => variation j (Q · z) x) := by
  dsimp only
  rw [grouped_log_pushforward i j ℓ hℓ H₁ H₂]
  have hfirst (k : U) : (∫ z, variation k (w · z) x ∂μ) =
      -(∫ z, w x z * variation k (Q · z) x ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hQ,hweight] with z hz he
    have hwx : w x z = exp ℝ (-Q x z) := he.self_of_nhds
    rw [hwx]
    exact (DFunLike.congr_fun he.fderiv_eq k).trans (variation_neg_exp hz.1.self_of_nhds k)
  have hsecond : (∫ z, variation j (variation i (w · z)) x ∂μ) =
      (∫ z, w x z * (variation i (Q · z) x * variation j (Q · z) x) ∂μ) -
      (∫ z, w x z * variation j (variation i (Q · z)) x ∂μ) := by
    rw [← integral_sub hpair hdirect]
    apply integral_congr_ae
    filter_upwards [hQ,hweight] with z hz he
    have he' : variation i (w · z) =ᶠ[𝓝 x] variation i (fun u => exp ℝ (-Q u z)) := by
      filter_upwards [eventually_eventually_nhds.mpr he] with v hv
      have hv' : (w · z) =ᶠ[𝓝 v] fun u => exp ℝ (-Q u z) := hv
      exact DFunLike.congr_fun hv'.fderiv_eq i
    have hv := (DFunLike.congr_fun he'.fderiv_eq j).trans (exponential_weight_scores i j hz.1 hz.2)
    have hwx : w x z = exp ℝ (-Q x z) := he.self_of_nhds
    rw [hwx]
    simpa only [mul_sub] using hv
  rw [hsecond,hfirst i,hfirst j]
  ring

end UV.Pushforward
