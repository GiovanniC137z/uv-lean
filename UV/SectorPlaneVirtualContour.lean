import UV.SectorPlaneContourSpectrum
import UV.ScalarLineSide
import UV.ContinueCutBoundary

/-! The canonical stable-half virtual contour on one sector plane.
Its numerator uses the oriented contour sign on the whole massive momentum
space. The pole and the square root use the same finite-height vectorial shift. -/
noncomputable section

namespace UV.SectorPlane
open Filter MeasureTheory Set UV.Carrier
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- The tested canonical virtual line. The source test is embedded in the
same directed real algebra as the stable numerator and pole inverse. -/
def Plane.virtualContourPair (d : Plane E) (α : Evolution) (a m : ℝ)
    (f : MassiveMomentum → ℝ) (h : Height) : QuotientCarrier :=
  let ε := d.s.contourBranch α
  ∫ q : MassiveMomentum, directed ((evolutionSign α : ℂ) * Complex.I) *
    (d.stableHalfNumerator ε h a (shellSquare q.1 q.2) *
      d.poleInverse ε h (massiveD m q)) * directed (f q : ℂ)

theorem contour_numerator_unit (α : Evolution) :
    directed ((evolutionSign α : ℂ) * Complex.I) =
      algebraMap ℂ QuotientCarrier (evolutionSign α : ℂ) * directedUnit := by
  cases α <;> simp [evolutionSign, directedUnit, directed_as_real_plus_root]

private theorem Plane.virtual_test_integrable (d : Plane E) (ε : Evolution)
    (h : Height) (a m : ℝ) {f : MassiveMomentum → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun q : MassiveMomentum =>
      (d.stableHalfCoefficient ε a (shellSquare q.1 q.2) h * d.poleCoefficient ε h (massiveD m q)) *
      (f q : ℂ)) := by
  have hc := ((d.stable_half_coefficient_continuous ε a h).comp shellSquare_continuous).mul
    ((d.pole_coefficient_continuous ε h).comp (massiveD_continuous m))
  exact (hc.mul (Complex.continuous_ofReal.comp hf)).integrable_of_hasCompactSupport
    ((hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left (f := _))

theorem Plane.virtual_contour_pair_readout (d : Plane E) (α : Evolution) (a m : ℝ)
    {f : MassiveMomentum → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (h : Height) :
    d.virtualContourPair α a m f h = directed (((evolutionSign α : ℂ) * Complex.I) *
      d.massiveStablePairing (d.s.contourBranch α) a m f h) := by
  let ε := d.s.contourBranch α
  unfold Plane.virtualContourPair Plane.massiveStablePairing
  rw [dif_pos h.property, ← integral_const_mul,
    ← directed_integral ((d.virtual_test_integrable ε h a m hf hs).const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  dsimp only
  rw [← d.massive_stable_integrand_directed (d.s.contourBranch α) h a m q,
    ← directed_mul, ← directed_mul, mul_assoc]

/-- Canonical boundary on either physical contour branch, on compact
Lipschitz tests. Subtraction at the mass shell produces an ordinary
integral with the full boundary phase. -/
theorem Plane.virtual_contour_boundary (d : Plane E) (α : Evolution)
    {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m) {f : MassiveMomentum → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hs : HasCompactSupport f) :
    let η := evolutionSign α
    let F := stableSideValue η a
    Tendsto (d.virtualContourPair α a m f) poleBoundaryHeights
      (𝓝 (directed (((η : ℂ) * Complex.I) *
        (F (m ^ 2) * ((massiveShellPV (m ^ 2 / 4) m f : ℂ) -
          Complex.I * (η : ℂ) * ((Real.pi * fullShellTest m f : ℝ) : ℂ)) +
          ∫ q : MassiveMomentum, ((F (shellSquare q.1 q.2) - F (m ^ 2)) *
            (massiveD m q : ℂ)⁻¹) * (f q : ℂ))))) := by
  dsimp only
  let ε := d.s.contourBranch α
  let F := stableSideValue (d.eta ε) a
  let K (h : Height) (w : ℝ) := d.stableHalfCoefficient ε a w h
  let P (h : Height) (q : MassiveMomentum) := d.poleCoefficient ε h (massiveD m q)
  let w (q : MassiveMomentum) := shellSquare q.1 q.2
  let R (h : Height) (q : MassiveMomentum) := ((K h (w q) - K h (m ^ 2)) * P h q) * (f q : ℂ)
  have H := d.stable_half_positive_mass_kernel_bounds ε ha hm
  have hPc (h : Height) : Continuous (P h) := (d.pole_coefficient_continuous ε h).comp (massiveD_continuous m)
  have hRi (h : Height) : Integrable (R h) :=
    (((((H.continuous_heights h).comp shellSquare_continuous).sub continuous_const).mul (hPc h)).mul
      (Complex.continuous_ofReal.comp hf.continuous)).integrable_of_hasCompactSupport
      ((hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left (f := _))
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn shellSquare_continuous.continuousOn
  obtain ⟨C, hC, hbound⟩ := H.local_bound B
  have hr : Tendsto (fun h : Height => ∫ q, R h q) poleBoundaryHeights
      (𝓝 (∫ q, ((F (w q) - F (m ^ 2)) * (massiveD m q : ℂ)⁻¹) * (f q : ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun q => C * ‖f q‖)
      (Eventually.of_forall fun h => (hRi h).aestronglyMeasurable) _ ((hf.continuous.integrable_of_hasCompactSupport hs).norm.const_mul _)
    · filter_upwards [massiveD_nonzero_ae m] with q hq
      exact (((H.boundary (w q)).sub (H.boundary (m ^ 2))).mul
        (d.pole_coefficient_off_shell_limit ε hq)).mul_const _
    · filter_upwards [hbound] with h hh
      refine Eventually.of_forall fun q => ?_
      by_cases hq : f q = 0
      · simp [R, hq]
      · dsimp only [R]
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hh _ (hB q (subset_tsupport f hq))) (norm_nonneg _)
  have hb := (d.bare_massive_pairing_limit ε (m := m) (b := m ^ 2 / 4) (by positivity)
    (by linarith [sq_nonneg m]) hf hs).comp (tendsto_comap (f := fun h : Height => (h : ℝ)))
  have htotal := ((H.boundary (m ^ 2)).mul hb).add hr
  have hsplit (h : Height) : K h (m ^ 2) * d.bareMassivePairing ε m f h + ∫ q, R h q =
      d.massiveStablePairing ε a m f h := by
    have hi : Integrable (fun q : MassiveMomentum => P h q * (f q : ℂ)) :=
      ((hPc h).mul (Complex.continuous_ofReal.comp hf.continuous)).integrable_of_hasCompactSupport
        ((hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left (f := _))
    simp only [Plane.bareMassivePairing, Plane.massiveStablePairing, dif_pos h.property]
    rw [← integral_const_mul, ← integral_add (hi.const_mul (K h (m ^ 2))) (hRi h)]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => by dsimp [K, R, w, P]; ring
  have ht := (htotal.congr hsplit).const_mul ((evolutionSign α : ℂ) * Complex.I)
  have hd := directed_shell_readout_continuous.continuousAt.tendsto.comp ht
  simp only [F, ε, d.contour_branch_side] at hd
  exact hd.congr fun h => (d.virtual_contour_pair_readout α a m hf.continuous hs h).symm

/-- The sum of the two canonical orderers is real in the directed
algebra. Its shell delta includes both axial sheets. -/
theorem Plane.virtual_contour_sum (d : Plane E) {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    {f : MassiveMomentum → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hs : HasCompactSupport f) :
    Tendsto (fun h => d.virtualContourPair .ascending a m f h + d.virtualContourPair .descending a m f h)
      poleBoundaryHeights (𝓝 (directed (((-2 * stableMassiveSinePV (m ^ 2 / 4) a m f +
        2 * Real.pi * Real.cos (a * m) * fullShellTest m f : ℝ) : ℂ)))) := by
  have hj := (d.massive_stable_jump_canonical (d.s.contourBranch .ascending) (d.s.contourBranch .descending)
    (d.contour_branch_side .ascending) (d.contour_branch_side .descending) ha hm hf hs).comp
    (tendsto_comap (f := fun h : Height => (h : ℝ)))
  have H := hj.const_mul Complex.I
  have hlim (p s : ℝ) : Complex.I * (2 * Complex.I * (p : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I * (Real.cos (a * m) : ℂ) * (s : ℂ)) =
      ((-2 * p + 2 * Real.pi * Real.cos (a * m) * s : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination (2 * (p : ℂ) - 2 * (Real.pi : ℂ) * (Real.cos (a * m) : ℂ) * (s : ℂ)) * Complex.I_mul_I
  rw [hlim] at H
  refine (directed_shell_readout_continuous.continuousAt.tendsto.comp H).congr fun h => ?_
  rw [d.virtual_contour_pair_readout _ a m hf.continuous hs h,
    d.virtual_contour_pair_readout _ a m hf.continuous hs h]
  simp only [evolutionSign, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]
  apply quotientCharacterEquiv.injective
  simp [directed, sub_eq_add_neg]
  constructor <;> ring

/-- Subtracting the two virtual orderings from the unit-residue physical
shell fixes the sum of the corrections on every admitted test. -/
theorem Plane.virtual_contour_defect (d : Plane E) {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    {f : MassiveMomentum → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hs : HasCompactSupport f) :
    Tendsto (fun h => directed ((2 * Real.pi * fullShellTest m f : ℝ) : ℂ) -
        (d.virtualContourPair .ascending a m f h + d.virtualContourPair .descending a m f h))
      poleBoundaryHeights (𝓝 (directed (((2 * stableMassiveSinePV (m ^ 2 / 4) a m f +
        2 * Real.pi * (1 - Real.cos (a * m)) * fullShellTest m f : ℝ) : ℂ)))) := by
  have H := (d.virtual_contour_sum ha hm hf hs).const_sub (directed ((2 * Real.pi * fullShellTest m f : ℝ) : ℂ))
  rw [← directed_sub] at H
  convert H using 2
  apply congrArg directed
  push_cast
  ring

end UV.SectorPlane
