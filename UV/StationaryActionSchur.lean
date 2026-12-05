import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! The Hessian on a local stationary branch of the gauge-reduced bosonic
action. The invertible eliminated block supplies the branch derivative. -/
noncomputable section
open Filter ContinuousLinearMap
open scoped Topology
namespace UV.StationaryAction

variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two components of a linear first variation add on the product chart. -/
private theorem split_direction (F : U × Z →L[ℝ] V) (h : U) (k : Z) :
    F (h,k) = F (h,0) + F (0,k) := by
  rw [← map_add]
  congr 1
  simp

/-- The inverse chart for the map (u,z) ↦ (u,F(u,z)) near a regular
stationary point. Its two local identities control selection and existence. -/
private theorem stationarity_chart [CompleteSpace U] [CompleteSpace Z]
    (F : U × Z → V) (u : U) (z₀ : Z) (B : Z ≃L[ℝ] V)
    (hF : ContDiffAt ℝ 1 F (u,z₀)) (hzero : F (u,z₀) = 0)
    (hB : ∀ k : Z, fderiv ℝ F (u,z₀) (0,k) = B k) :
    ∃ L : U × V → U × Z, ContDiffAt ℝ 1 L (u,0) ∧
      (∀ᶠ p in 𝓝 (u,z₀), L (p.1,F p) = p) ∧
      (∀ᶠ q in 𝓝 (u,(0 : V)), ((L q).1,F (L q)) = q) := by
  let P (p : U × Z) := (p.1, F p)
  let A := (fderiv ℝ F (u,z₀)).comp (inl ℝ U Z)
  let J := (ContinuousLinearEquiv.refl ℝ U).skewProd B A
  have hP : ContDiffAt ℝ 1 P (u,z₀) := contDiffAt_fst.prodMk hF
  have hJ : HasFDerivAt P (J : (U × Z) →L[ℝ] U × V) (u,z₀) := by
    have hder := (hasFDerivAt_fst (𝕜 := ℝ) (p := (u,z₀))).prodMk
      (hF.differentiableAt le_rfl).hasFDerivAt
    refine hder.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext
    · rfl
    · change fderiv ℝ F (u,z₀) q = B q.2 + fderiv ℝ F (u,z₀) (q.1,0)
      rw [show fderiv ℝ F (u,z₀) q = _ from split_direction _ q.1 q.2,hB,add_comm]
  let L := hP.localInverse hJ le_rfl
  have hL : ContDiffAt ℝ 1 L (u,(0 : V)) := by
    have h := hP.to_localInverse hJ le_rfl
    simpa only [P,hzero] using h
  refine ⟨L,hL,(hP.hasStrictFDerivAt' hJ le_rfl).eventually_left_inverse,?_⟩
  have hr := (hP.hasStrictFDerivAt' hJ le_rfl).eventually_right_inverse
  simpa only [P,hzero] using hr

/-- Invertibility of the eliminated block at the reference solution gives
local C¹ regularity of the selected continuous branch and fixes its tangent. -/
theorem implicit_stationary_tangent [CompleteSpace U] [CompleteSpace Z]
    (F : U × Z → V) (z : U → Z) (u : U) (B : Z ≃L[ℝ] V)
    (hF : ContDiffAt ℝ 1 F (u,z u)) (hz : ContinuousAt z u)
    (hzero : ∀ᶠ v in 𝓝 u, F (v,z v) = 0)
    (hB : ∀ k : Z, fderiv ℝ F (u,z u) (0,k) = B k) :
    ContDiffAt ℝ 1 z u ∧ ∀ h : U,
      fderiv ℝ z u h = -B.symm (fderiv ℝ F (u,z u) (h,0)) := by
  obtain ⟨L,hL,hleft,_⟩ := stationarity_chart F u (z u) B hF hzero.self_of_nhds hB
  have hgraph : ContinuousAt (fun v => (v,z v)) u := continuousAt_id.prodMk hz
  have hleft' := hgraph.tendsto.eventually hleft
  have he : z =ᶠ[𝓝 u] fun v => (L (v,(0 : V))).2 := by
    filter_upwards [hzero,hleft'] with v hv hl
    change L (v,F (v,z v)) = (v,z v) at hl
    rw [hv] at hl
    exact (congrArg Prod.snd hl).symm
  have hzC : ContDiffAt ℝ 1 z u :=
    ((hL.comp u (contDiffAt_id.prodMk contDiffAt_const)).snd).congr_of_eventuallyEq he
  have hG := (hF.differentiableAt le_rfl).hasFDerivAt.comp u
    ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hzC.differentiableAt le_rfl).hasFDerivAt)
  have heq : (fun _ : U => (0 : V)) =ᶠ[𝓝 u] (F ∘ fun x => (id x,z x)) := hzero.mono fun _ hv => hv.symm
  have hz' := hG.congr_of_eventuallyEq heq
  have hz0 := hz'.unique (hasFDerivAt_const (𝕜 := ℝ) (0 : V) u)
  refine ⟨hzC, fun h => ?_⟩
  have heval := DFunLike.congr_fun hz0 h
  change fderiv ℝ F (u,z u) (h, fderiv ℝ z u h) = 0 at heval
  rw [split_direction, hB] at heval
  apply B.injective
  rw [map_neg, B.apply_symm_apply]
  exact eq_neg_of_add_eq_zero_right heval

/-- Commuting retained photon variations in the chosen gauge-reduced chart. -/
def retainedDerivative (S : U × Z → ℝ) (p : U × Z) : U →L[ℝ] ℝ :=
  (fderiv ℝ S p).comp (inl ℝ U Z)

/-- The eliminated bosonic stationarity covector. -/
def eliminatedDerivative (S : U × Z → ℝ) (p : U × Z) : Z →L[ℝ] ℝ :=
  (fderiv ℝ S p).comp (inr ℝ U Z)

/-- Actual mixed second derivative of the reduced action. Both directions
are free, and all four Hessian blocks are evaluated at the same stationary
point. Local C² regularity of the action and invertibility of its eliminated
Hessian block suffice on any continuous stationary branch through that point. -/
theorem reduced_action_schur [CompleteSpace U] [CompleteSpace Z]
    (S : U × Z → ℝ) (z : U → Z) (u : U) (B : Z ≃L[ℝ] (Z →L[ℝ] ℝ))
    (hS : ContDiffAt ℝ 2 S (u,z u)) (hz : ContinuousAt z u)
    (hstat : ∀ᶠ v in 𝓝 u, eliminatedDerivative S (v,z v) = 0)
    (hB : ∀ k : Z, fderiv ℝ (eliminatedDerivative S) (u,z u) (0,k) = B k)
    (h k : U) :
    fderiv ℝ (fderiv ℝ (fun v => S (v,z v))) u h k =
      fderiv ℝ (retainedDerivative S) (u,z u) (h,0) k -
      fderiv ℝ (retainedDerivative S) (u,z u)
        (0,B.symm (fderiv ℝ (eliminatedDerivative S) (u,z u) (h,0))) k := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ S) (u,z u) := hS.fderiv_right (by norm_num)
  have hE : ContDiffAt ℝ 1 (eliminatedDerivative S) (u,z u) :=
    (((compL ℝ Z (U × Z) ℝ).flip (inr ℝ U Z)).contDiff.contDiffAt.comp _ hD)
  have hR : ContDiffAt ℝ 1 (retainedDerivative S) (u,z u) :=
    (((compL ℝ U (U × Z) ℝ).flip (inl ℝ U Z)).contDiff.contDiffAt.comp _ hD)
  obtain ⟨hzC,htan⟩ := implicit_stationary_tangent _ z u B hE hz hstat hB
  have hgraph : ContinuousAt (fun v => (v,z v)) u := continuousAt_id.prodMk hz
  have he : fderiv ℝ (fun v => S (v,z v)) =ᶠ[𝓝 u] fun v => retainedDerivative S (v,z v) := by
    filter_upwards [hgraph.tendsto.eventually (hS.eventually (by simp)),
      hzC.eventually (by simp), hstat] with v hSv hzv hzero
    have hd := (hSv.differentiableAt (by norm_num)).hasFDerivAt.comp v
      ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hzv.differentiableAt le_rfl).hasFDerivAt)
    change fderiv ℝ (S ∘ fun x => (id x,z x)) v = _
    rw [hd.fderiv]
    ext d
    change fderiv ℝ S (v,z v) (d, fderiv ℝ z v d) = fderiv ℝ S (v,z v) (d,0)
    rw [split_direction]
    have hn := DFunLike.congr_fun hzero (fderiv ℝ z v d)
    change fderiv ℝ S (v,z v) (0, fderiv ℝ z v d) = 0 at hn
    rw [hn,add_zero]
  have hred := ((hR.differentiableAt le_rfl).hasFDerivAt.comp u
    ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hzC.differentiableAt le_rfl).hasFDerivAt)).congr_of_eventuallyEq he
  rw [hred.fderiv]
  change fderiv ℝ (retainedDerivative S) (u,z u) (h,fderiv ℝ z u h) k = _
  rw [split_direction, htan]
  simp only [add_apply]
  have hn (b : Z) : fderiv ℝ (retainedDerivative S) (u,z u) (0,-b) =
      -(fderiv ℝ (retainedDerivative S) (u,z u) (0,b)) := by
    rw [← map_neg]
    simp
  rw [hn]
  rfl

/-- From a single stationary point and an invertible eliminated Hessian,
construct the local stationary branch and calculate its reduced Hessian.
No preselected solution curve is needed. -/
theorem exists_reduced_action_schur [CompleteSpace U] [CompleteSpace Z]
    (S : U × Z → ℝ) (u : U) (z₀ : Z) (B : Z ≃L[ℝ] (Z →L[ℝ] ℝ))
    (hS : ContDiffAt ℝ 2 S (u,z₀)) (hzero : eliminatedDerivative S (u,z₀) = 0)
    (hB : ∀ k : Z, fderiv ℝ (eliminatedDerivative S) (u,z₀) (0,k) = B k) :
    ∃ z : U → Z, z u = z₀ ∧ ContDiffAt ℝ 1 z u ∧
      (∀ᶠ v in 𝓝 u, eliminatedDerivative S (v,z v) = 0) ∧
      ∀ h k : U, fderiv ℝ (fderiv ℝ (fun v => S (v,z v))) u h k =
        fderiv ℝ (retainedDerivative S) (u,z₀) (h,0) k -
        fderiv ℝ (retainedDerivative S) (u,z₀)
          (0,B.symm (fderiv ℝ (eliminatedDerivative S) (u,z₀) (h,0))) k := by
  let F := eliminatedDerivative S
  have hD : ContDiffAt ℝ 1 (fderiv ℝ S) (u,z₀) := hS.fderiv_right (by norm_num)
  have hF : ContDiffAt ℝ 1 F (u,z₀) :=
    (((compL ℝ Z (U × Z) ℝ).flip (inr ℝ U Z)).contDiff.contDiffAt.comp _ hD)
  obtain ⟨L,hL,hleft,hright⟩ := stationarity_chart F u z₀ B hF hzero hB
  let z := fun v => (L (v,(0 : Z →L[ℝ] ℝ))).2
  have hz₀ : z u = z₀ := by
    have h := hleft.self_of_nhds
    change L (u,eliminatedDerivative S (u,z₀)) = (u,z₀) at h
    rw [hzero] at h
    exact congrArg Prod.snd h
  have hz : ContDiffAt ℝ 1 z u :=
    (hL.comp u (contDiffAt_id.prodMk contDiffAt_const)).snd
  have hgraph : ContinuousAt (fun v : U => (v,(0 : Z →L[ℝ] ℝ))) u :=
    continuousAt_id.prodMk continuousAt_const
  have hstat : ∀ᶠ v in 𝓝 u, F (v,z v) = 0 := by
    filter_upwards [hgraph.tendsto.eventually hright] with v hv
    have hfst := congrArg Prod.fst hv
    have hsnd := congrArg Prod.snd hv
    change (L (v,0)).1 = v at hfst
    change F (L (v,0)) = 0 at hsnd
    change F (v,(L (v,0)).2) = 0
    conv_lhs => arg 1; arg 1; rw [← hfst]
    exact hsnd
  refine ⟨z,hz₀,hz,hstat,fun h k => ?_⟩
  simpa only [hz₀] using reduced_action_schur S z u B (hz₀.symm ▸ hS) hz.continuousAt
    hstat (hz₀.symm ▸ hB) h k

end UV.StationaryAction
