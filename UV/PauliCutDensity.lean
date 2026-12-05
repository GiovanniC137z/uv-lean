import UV.PauliCutSpin
import UV.ContinuePairBoostSpin

/-! The normalized two-particle phase space and spin-resolved optical
density on one physical sector plane. The couplings may be complex
boundary values and the transverse and axial magnetic rows may differ. -/
noncomputable section
namespace UV.PauliCut
open Real Matrix MeasureTheory Set
open scoped Matrix ENNReal ComplexConjugate

def current (i : Fin 3) (f g d : ℂ) : Op :=
  f • alphaMatrix i + g • spaceMatrix i + d • (spaceMatrix i * helicityMatrix)

def spinSum (x : ℝ) (f gT gL d : ℂ) : ℝ := ∑ i : Fin 3,
  intensity (row (large x) (small x) (current i f (if i=2 then gL else gT) d))

def density (x : ℝ) (f gT gL d : ℂ) := speed x * spinSum x f gT gL d / (24*π^2)

/-- Disintegration of the actual invariant measure for an invariant spin
sum W. The factor 2 reinstates the two spin labels and 1/3 averages the
three spatial currents. The boost center retains its original normalization. -/
theorem spectral_normalization (basis : PairCurvature.PairSpatialFrame) {M : ℝ} (hM : 0<M)
    (p : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) (W : ℝ → ℝ)
    (hW : Measurable W) (positive : ∀ s∈Ioi (4*M^2),0≤W s) :
    (∫⁻ k : ChargeSpatialMomentum,
      let s := PairCurvature.invariantMassSq M (p • basis 0) k
      F s * ENNReal.ofReal (2*s*W s/(3*(2*π)^3)) *
        ENNReal.ofReal ((4*FurtherOptical.energy M k*FurtherOptical.energy M (p • basis 0-k))⁻¹)) =
    ∫⁻ s in Ioi (4*M^2), F s * ENNReal.ofReal (s/(2*Real.sqrt (p^2+s)) *
      (Real.sqrt (1-4*M^2/s)*W s/(24*π^2))) := by
  have meas : Measurable (fun s => F s * ENNReal.ofReal (2*s*W s/(3*(2*π)^3))) := by fun_prop
  rw [PairCurvature.pair_invariant_mass_disintegration basis hM p _ meas]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have pos : 0<s := (by positivity : 0<4*M^2).trans hs
  have Wpos := positive s hs
  dsimp only
  rw [mul_assoc,←ENNReal.ofReal_mul (by positivity : 0≤2*s*W s/(3*(2*π)^3))]
  congr 2
  field_simp
  ring

theorem resolved_current {x : ℝ} (hx : 0≤x) (hx' : x≤1) (i : Fin 3) (f g d : ℂ) :
    row (large x) (small x) (current i f g d) =
    (if i=2 then (x:ℂ)*f+g else f+(x:ℂ)*g) • pauli i +
    (if i=2 then -(speed x:ℂ)*d else 0) • (1:Two) := by
  obtain ⟨v,m,t⟩ := polarized_rows hx hx' i
  have split : row (large x) (small x) (current i f g d) =
      f • row (large x) (small x) (alphaMatrix i) +
      g • row (large x) (small x) (spaceMatrix i) +
      d • row (large x) (small x) (spaceMatrix i * helicityMatrix) := by
    simp only [row,current,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  rw [split,v,m,t]
  split_ifs <;> module

theorem spin_sum_formula {x : ℝ} (hx : 0≤x) (hx' : x≤1) (f gT gL d : ℂ) :
    spinSum x f gT gL d = 2*Complex.normSq (f+(x:ℂ)*gT) +
      Complex.normSq ((x:ℂ)*f+gL) + speed x^2 * Complex.normSq d := by
  unfold spinSum
  simp_rw [resolved_current hx hx',orthogonal_intensities]
  simp [Fin.sum_univ_succ,Complex.normSq_mul,Complex.normSq_ofReal,pow_two]
  ring

end UV.PauliCut
