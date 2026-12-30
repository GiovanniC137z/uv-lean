import UV.MovingSeamMaxBounds

/-! At unit weight the primitive is the difference from the initial radius observation. Add its stationary moment to bound the maximum of the observable itself. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

def uniformWeight (T : ℝ) : Weight T where
  h _ := 1
  d _ := 0
  diff _ := hasDerivAt_const _ _
  smooth := continuous_const
  bound _ _ := (abs_one).le

theorem uniform_primitive (T : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    (uniformWeight T).primitive u t = u t - u 0 := by
  simp [Weight.primitive,uniformWeight]

def spaceMax (φ : ℝ → ℝ) (p : M.Path) := height M.T (pathValue M φ p)

theorem spaceMax_m (hc : Continuous φ) : Measurable (spaceMax M φ) :=
  height_m M.ht (path_continuous M hc) (path_at M hc)

theorem spaceMax_nn (hc : Continuous φ) (p : M.Path) : 0 ≤ spaceMax M φ p :=
  height_nn M.ht (path_continuous M hc p)

theorem sample_initial (hφ : Small φ) (hs : 0 ≤ s) :
    MomentLE (f.charged M.ht) s (fun p => |pathValue M φ p 0|) (moment f.marginalLaw φ s) := by
  have hm : (f.charged M.ht).map (fun p => p.val 0) = f.marginalLaw := M.at_zero f
  have hh := hφ.rpow hs
  refine MomentLE.of_integral ((hh.comp (observe 0)).integrable _) (fun _ => abs_nonneg _) ?_
  unfold moment
  rw [←hm,integral_map (observe _).aemeasurable hh.m.aestronglyMeasurable]
  exact le_rfl

theorem space_le (hc : Continuous φ) (p : M.Path) :
    spaceMax M φ p ≤ prefixMax M (uniformWeight M.T) φ p + |pathValue M φ p 0| := by
  have h := path_continuous M hc p
  obtain ⟨x,hx,he⟩ := height_at M.ht h
  have hn := height_ge ((uniformWeight M.T).continuous_primitive h) hx
  rw [uniform_primitive] at hn
  unfold spaceMax
  rw [he,←Real.norm_eq_abs]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hn le_rfl)

def initialBudget (φ σ : ℝ → ℝ) (s : ℝ) :=
  (2:ℝ)^s * (prefixConstant s * (√M.T)^s * moment f.marginalLaw σ s + moment f.marginalLaw φ s)

theorem spatial (P : Probe) (hs : 2 ≤ s) (hc : Continuous P.H.f) (hσ : Small σ)
    (ha : P.agrees σ) :
    MomentLE (f.charged M.ht) s (spaceMax M P.H.f) (initialBudget f M P.H.f σ s) := by
  have h0 : 0 ≤ s := by linarith
  have h1 := prefix_maximal f M (uniformWeight M.T) P hs hc hσ ha
  have h2 := sample_initial f M (test_small P.H) h0
  have h3 := h1.add h2 h0
    (mul_nonneg (mul_nonneg (prefixConstant_pos hs).le (by positivity)) (moment_nn ..))
    (moment_nn ..) (prefixMax_m M _ hc) (prefixMax_nn M _ hc) (fun _ => abs_nonneg _)
  exact h3.dom_all h0 (fun p => ⟨spaceMax_nn M hc p,space_le M hc p⟩)

end UV.MovingChargedDepth.Maximal
