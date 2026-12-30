import UV.MovingSeamMaxExtension

/-! The cutoff primitive reproduces each original function on the core, up to one constant independent of the radius. Its derivative cost does not increase. -/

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
namespace Interior
variable (n : ℕ) (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1))

theorem agrees : (bounded n hc).agrees (restrictRadial (slope σ n)) := by
  intro r hr
  rw [restrictRadial,retract_eq (Ioo_subset_Icc_self hr)]
  rfl

theorem budget (hs : 0 ≤ s) (hi : Integrable (fun x => |σ x|^s) f.marginalLaw) :
    moment f.marginalLaw (restrictRadial (slope σ n)) s ≤ moment f.marginalLaw σ s := by
  refine integral_mono_of_nonneg (ae_of_all _ (fun r =>
    Real.rpow_nonneg (abs_nonneg (restrictRadial (slope σ n) r)) _)) hi ?_
  filter_upwards [charged_interior f] with x hx
  apply Real.rpow_le_rpow (abs_nonneg _) _ hs
  rw [restrictRadial,retract_eq (Ioo_subset_Icc_self hx),slope,abs_mul,
    abs_of_nonneg (window n).nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) (window n).le_one

theorem recover (d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt φ (σ x) x) {r : ℝ} (hr : r ∈ core n) :
    (bounded n hc).H.f r = φ r + (shift n hc - φ middle) := by
  have h : value σ n r = φ r - φ middle := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      ((regular n hc).continuous.intervalIntegrable _ _)
    intro x hx
    have he := core_segment hr hx
    rw [slope,(window n).one_of_mem_closedBall he,one_mul]
    exact d x (core_inside n he)
  rw [(bounded n hc).read r (core_inside n hr)]
  change value σ n r + shift n hc = _
  rw [h]; ring

theorem path_c (d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt φ (σ x) x)
    (p : M.Path) (hp : ∀ t ∈ Icc (0:ℝ) M.T, p.val t ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (pathValue M φ p) (Icc (0:ℝ) M.T) := fun t ht =>
  ((d _ (hp t ht)).continuousAt.comp p.val.continuous.continuousAt).continuousWithinAt

theorem constant_shift (h : Weight T) {u v : ℝ → ℝ} (hc : ContinuousOn u (Icc (0:ℝ) T))
    (k : ℝ) (he : ∀ x ∈ Icc (0:ℝ) T, v x = u x + k)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) : h.primitive v x = h.primitive u x := by
  have h₀ := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hI : (∫ t in (0:ℝ)..x, h.d t * v t) =
      (∫ t in (0:ℝ)..x, h.d t * u t + h.d t * k) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [he t (uIcc_subset_Icc h₀ hx ht),mul_add]
  have hU := (h.smooth.continuousOn.mul hc).mono (uIcc_subset_Icc h₀ hx)
  rw [Weight.primitive,Weight.primitive,he x hx,he 0 h₀,hI,
    intervalIntegral.integral_add (hU.intervalIntegrable)
      ((h.smooth.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => h.diff t) (h.smooth.intervalIntegrable _ _)]
  ring

end Interior

end UV.MovingChargedDepth.Maximal
