import UV.LockedKernelComparison
import UV.AdditionalMomentPower
import UV.CompactWeightedGaussian
import UV.WeightedRoutingSpectralBound

/-! The Euclidean comparison on a single fixed sector plane. The first
component is the coefficient of the carrier unit. The row index runs over
lines, independently of the selected basis and the support sector. -/
noncomputable section
open MeasureTheory Set Real Matrix
open scoped ENNReal Matrix Kronecker Matrix.Norms.L2Operator
namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (diamond : Plane E)

def Plane.lineSquare (q : LoopMomentum) : ℝ :=
  diamond.doubletEuclideanX (q 0, WithLp.toLp 2 (fun i : Fin 3 => q i.succ))

theorem Plane.lineSquare_norm (q : LoopMomentum) :
    diamond.lineSquare q = ‖q‖^2 := by
  unfold Plane.lineSquare Plane.doubletEuclideanX
  simp only [norm_smul, diamond.Ghat.property, mul_one, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_succ (n := 3)]
  rfl

theorem Plane.line_moment_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hn : ρ (Iio 0) = 0) (hz : ρ {0} = 0) {β a : ℝ}
    (hb : 0 < β) (ha : 0 < a) (hm : inverseMoment ρ β < ⊤)
    {q : LoopMomentum} (hq : q ≠ 0) :
    laplace ρ (a^2 * diamond.lineSquare q) ≤
      (β / exp 1)^β * (inverseMoment ρ β).toReal * a^(-2*β) * ‖q‖^(-2*β) := by
  rw [diamond.lineSquare_norm]
  have h := norm_pos_iff.mpr hq
  have hbnd := laplace_moment_power_bound ρ hn hz hb (by positivity : 0 < a^2 * ‖q‖^2) hm
  rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ←Real.rpow_natCast_mul ha.le,
    ←Real.rpow_natCast_mul h.le] at hbnd
  convert hbnd using 1
  norm_num
  ring_nf

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : Matrix I J ℝ) (w : I → ℝ) (R : Fin 4 → I → ℝ)
    (k : EuclideanSpace ℝ (J × Fin 4))

def routedMomentum (i : I) : LoopMomentum :=
  WithLp.toLp 2 (fun c => (C *ᵥ WithLp.ofLp (euclideanBlockSlice k c)) i + R c i)

omit [DecidableEq I] [DecidableEq J] in
theorem Plane.locked_phase :
    (∑ i, w i * diamond.lineSquare (routedMomentum C R k i)) = weightedFourPhase C w R k := by
  simp_rw [Plane.lineSquare_norm, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

theorem Plane.locked_completion (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) :
    (∑ i, w i * diamond.lineSquare (routedMomentum C R k i)) =
      inner ℝ (k + weightedFourShift C w R)
        ((Matrix.toEuclideanCLM (n := J × Fin 4) (𝕜 := ℝ))
          (weightedRoutingGram C w ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ))
          (k + weightedFourShift C w R)) +
        ∑ c, weightedRoutingResidual C w (R c) ∧
    0 ≤ ∑ c, weightedRoutingResidual C w (R c) := by
  rw [diamond.locked_phase]
  exact ⟨weightedFour_complete_square C w R hw hC k,
    weightedRouting_components_residual_nonneg C w R (fun i => (hw i).le)⟩

/-- Use precisely the nonsingular bases in the source sum. -/
theorem invertible_shift_mixture (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) :
    let B := Finset.univ.filter (fun s : RoutingRowSet I J => (routingBasisMatrix C s).det ≠ 0)
    (∑ s ∈ B, routingBasisProbability C w s) = 1 ∧
    weightedFourShift C w R =
      ∑ s ∈ B, routingBasisProbability C w s • routingFourBasisSolution C R s := by
  classical
  dsimp only
  rw [weightedFourShift_convex_mixture C w R hw hC, ←routingBasisProbability_sum C w hw hC]
  constructor
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s hs hn
    exact routingBasisProbability_singular C w s
      (by simpa [hs] using hn)
  · symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s hs hn
    rw [routingBasisProbability_singular C w s (by simpa [hs] using hn), zero_smul]

/-- One constant works for all strictly positive widths, including
simultaneous degenerations at different rates, on every locked copy. -/
theorem locked_parameter_bound [Nonempty J] {P : Type*} [TopologicalSpace P]
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (hC : Function.Injective C.mulVec)
    (S : P → Fin 4 → I → ℝ) (hS : ∀ c i, Continuous (fun p => S p c i))
    {K : Set P} (hK : IsCompact K)
    (N : P → EuclideanSpace ℝ (J × Fin 4) → F) (hN : ∀ p ∈ K, Measurable (N p))
    {CN D : ℝ} (hCN : 0 ≤ CN) (hD : 0 ≤ D)
    (hNB : ∀ p ∈ K, ∀ k, ‖N p k‖ ≤ CN * (1 + ‖k‖ ^ D))
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det ≠ 0) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ (diamond : Plane E) (w B : I → ℝ),
      (∀ i, 0 < w i) → (∀ i, 0 ≤ B i) → ∀ p ∈ K,
      let f := fun k => ‖N p k‖ * exp (-(∑ i, w i * diamond.lineSquare (routedMomentum C (S p) k i)))
      Integrable f ∧ (∏ i, B i) * (∫ k, f k) ≤
        CG * (∏ i, B i) * (∏ i ∈ s.1, (w i) ^ (-2 : ℝ)) *
          (1 + ∑ i ∈ s.1, (w i) ^ (-(D / 2))) := by
  obtain ⟨c,hc,h⟩ := weightedFour_parameter_uniform_compact C hC S hS hK N hN hCN hD hNB s hs
  obtain ⟨_,_,hg⟩ := weightedFour_gaussian_uniform_compact C hC S hS hK N hN hCN hD hNB
  refine ⟨c,hc,fun d w B hw hb p hp => ?_⟩
  simp only [Plane.locked_phase]
  exact ⟨(hg w hw p hp).1,h w B hw hb p hp⟩

end UV.SectorPlane
