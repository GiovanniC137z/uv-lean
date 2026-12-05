import UV.SectorPlaneNormalCoarea
import UV.FourierLockingTempered
import UV.ExtendOpeningBorelExp

/-! Coordinate-locking Fourier deltas and translations generated on a fixed
sector plane. Raw component labels are parameters of the test and are held
fixed when the transverse coordinate deltas are evaluated. -/
noncomputable section

open MeasureTheory Filter Set
open scoped SchwartzMap Topology RealInnerProductSpace

namespace UV.SectorPlane

/-- Testing the raw equal-coordinate deltas against the ambient Fourier
transform produces exactly the delta at the sum of the Fourier variables.
The finite sum has a free `n`-component tail, even when it is zero. -/
theorem raw_component_fourier_delta (n : ℕ)
    (labels : Fin (n + 1) → Sector × ℝ)
    (φ : (Fin (n + 1) → Sector × ℝ) → 𝓢(LockingSpace n, ℂ)) :
    (∫ t : ℝ, ∫ y : Fin n → ℝ,
      bareFourierTransform n (φ labels) (WithLp.toLp 2 (Fin.cons t y))
      ∂Measure.pi (fun _ => Measure.dirac t)) =
    (2 * Real.pi) • ∫ y : LockingTail n, φ labels (lockingZeroSum n y) := by
  simp_rw [coordinate_dirac_product, integral_dirac]
  have he (t : ℝ) : WithLp.toLp 2 (Fin.cons t (fun _ : Fin n => t)) = lockingDiagonal n t := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  simp_rw [he, lockingZeroSum_apply]
  exact fourier_locking_distribution n (φ labels)

/-- Every translation with zero total Fourier coefficient leaves the
momentum-side distribution invariant. This is stronger than checking
the Fourier integral directly on covectors aligned with the unit carrier. -/
theorem momentum_sum_delta_translation (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ))
    (v : LockingSpace n) (hv : ∑ i, v i = 0) :
    (∫ y : LockingTail n, φ (lockingZeroSum n y + v)) = coordinateSumDelta n φ := by
  let b : LockingTail n := fun j => v j.succ
  have hb : lockingZeroSum n b = v := by
    rw [lockingZeroSum_apply]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change -∑ i, b i = v 0
      rw [Fin.sum_univ_succ] at hv
      dsimp [b]
      linarith
    · rfl
  rw [← hb]
  simp_rw [← map_add]
  exact integral_add_right_eq_self (fun y => φ (lockingZeroSum n y)) b

/-- Prescribing the coefficient sum and all remaining components prescribes
one and only one ambient momentum, with no sector-selected sheet. -/
theorem unrestricted_fourier_fibres (n : ℕ) (s : ℝ) (tail : LockingTail n) :
    ∃! κ : LockingSpace n, (∑ i, κ i) = s ∧ (∀ j, κ j.succ = tail j) := by
  refine ⟨lockingShear n (s,tail), ⟨lockingShear_sum n _, fun _ => rfl⟩, ?_⟩
  intro κ hκ
  ext i
  refine Fin.cases ?_ (fun j => hκ.2 j) i
  change κ 0 = s - ∑ j, tail j
  have hs := hκ.1
  rw [Fin.sum_univ_succ] at hs
  simpa only [hκ.2] using (eq_sub_of_add_eq hs)

variable {E H : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The measured energy is the contraction of the calibrated drift vector
with the actual branch-normalized geo-momentum vector. -/
theorem Plane.geo_momentum_readout [InnerProductSpace ℝ E] (d : Plane E) (cGT : ℝ) (Y : E) :
    ⟪d.drift cGT,Y⟫ = cGT * d.orientedGT ⟪(d.poleUnit : E),Y⟫ := by
  simp only [Plane.drift, real_inner_smul_left, Plane.orientedGT, Plane.poleUnit]
  ring

/-- The generators in the two exponential arguments are the same partially
defined complex operator, on the same domain, including unbounded generators. -/
theorem Plane.geo_translation_exponent (d : Plane E) (Y : H →ₗ.[ℂ] H) (t ℏ : ℝ) :
    (-Complex.I * (t : ℂ) / (ℏ : ℂ)) • Y =
      (-Complex.I * (d.orientedGT t : ℂ) / (ℏ : ℂ)) • ((sectorSign d.s : ℂ) • Y) := by
  unfold Plane.orientedGT
  cases d.s <;> simp [sectorSign, smul_smul, neg_div]

variable [CompleteSpace H]

/-- The bounded complex spectral exponential for a real (possibly
unbounded) spectral coordinate in the given spectral realization. -/
def geoTranslation {P : SourcePVM H} (C : SourceBorelCalculus P)
    (t ℏ : ℝ) (Y : ℝ → ℝ) : H →L[ℂ] H :=
  openingComplexBorel C (fun x => Complex.exp (-Complex.I * ((t * Y x / ℏ : ℝ) : ℂ)))

/-- Applying the bounded spectral exponential on the admitted resolution
gives the displayed operator identity. It is valid at all spectral values,
without bounded support or a finite-dimensionality hypothesis. -/
theorem Plane.geo_translation_spectral (d : Plane E) {Y : H →ₗ.[ℂ] H}
    (R : SourceSpectralResolution Y) (t ℏ : ℝ) :
    geoTranslation R.calculus t ℏ id =
      geoTranslation R.calculus (d.orientedGT t) ℏ d.orientedGT := by
  unfold geoTranslation Plane.orientedGT
  cases d.s <;> simp [sectorSign]

/-- The spectral readout agrees with the ordinary operator exponential on
every bounded real spectral band of the admitted calculus. -/
theorem geo_translation_bounded_exp {P : SourcePVM H} (C : SourceBorelCalculus P)
    {f : ℝ → ℝ} (hf : sourceBoundedBorel f) (t ℏ : ℝ) :
    geoTranslation C t ℏ f = NormedSpace.exp ℂ ((-Complex.I * (t : ℂ) / (ℏ : ℂ)) • C.operator f) := by
  unfold geoTranslation
  have he (x : ℝ) : -Complex.I * ((t * f x / ℏ : ℝ) : ℂ) =
      (-Complex.I * (t : ℂ) / (ℏ : ℂ)) * (f x : ℂ) := by push_cast; ring
  simp_rw [he]
  exact openingBorel_exponential C f hf _

private theorem geo_translation_trig {P : SourcePVM H} (C : SourceBorelCalculus P)
    (t ℏ : ℝ) (f : ℝ → ℝ) :
    geoTranslation C t ℏ f =
      C.operator (fun x => Real.cos (-(t * f x / ℏ))) +
        Complex.I • C.operator (fun x => Real.sin (-(t * f x / ℏ))) := by
  simp [geoTranslation, openingComplexBorel, Complex.exp_re, Complex.exp_im,
    Complex.mul_re, Complex.mul_im]

/-- Even for an unbounded real spectral coordinate, the two bounded
trigonometric multipliers give an actual unitary operator. -/
theorem geo_translation_unitary {P : SourcePVM H} (C : SourceBorelCalculus P)
    (t ℏ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    geoTranslation C t ℏ f ∈ unitary (H →L[ℂ] H) := by
  let c (x : ℝ) := Real.cos (-(t * f x / ℏ))
  let s (x : ℝ) := Real.sin (-(t * f x / ℏ))
  have hc : sourceBoundedBorel c := ⟨by dsimp [c]; fun_prop, 1, zero_le_one, fun x => Real.abs_cos_le_one _⟩
  have hs : sourceBoundedBorel s := ⟨by dsimp [s]; fun_prop, 1, zero_le_one, fun x => Real.abs_sin_le_one _⟩
  let A := C.operator c
  let B := C.operator s
  have hcomm : A * B = B * A := by
    rw [← C.mul _ _ hc hs, ← C.mul _ _ hs hc]
    congr 1; funext x; exact mul_comm _ _
  have hone : C.operator (fun _ => 1) = 1 := by
    simpa only [indicator_univ, P.univ] using C.indicator univ MeasurableSet.univ
  have hab : A * A + B * B = 1 := by
    rw [← C.mul _ _ hc hc, ← C.mul _ _ hs hs, ← C.add _ _ (sourceBoundedBorel_mul hc hc) (sourceBoundedBorel_mul hs hs), ← hone]
    congr 1; funext x
    simpa [c,s,pow_two] using Real.cos_sq_add_sin_sq (-(t * f x / ℏ))
  rw [geo_translation_trig]
  change A + Complex.I • B ∈ unitary (H →L[ℂ] H)
  have hA : star A = A := C.selfAdjoint c hc
  have hB : star B = B := C.selfAdjoint s hs
  rw [unitary.mem_iff]
  simp only [star_add, star_smul, hA, hB, Complex.star_def, Complex.conj_I,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, neg_mul, mul_neg,
    Complex.I_mul_I, one_smul, neg_smul, smul_neg, neg_neg, hcomm]
  rw [← hab]
  constructor <;> abel

/-- Strong continuity in the displacement on the full Hilbert space,
using the bounded convergence axiom of the admitted spectral calculus. -/
theorem continuous_geo_translation {P : SourcePVM H} (C : SourceBorelCalculus P)
    (ℏ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (v : H) :
    Continuous (fun t => geoTranslation C t ℏ f v) := by
  apply continuous_iff_seqContinuous.mpr
  intro T t hT
  have hc := C.strong_limit (fun n x => Real.cos (-(T n * f x / ℏ)))
    (fun x => Real.cos (-(t * f x / ℏ))) 1 (fun n => by fun_prop) (by fun_prop) zero_le_one
    (fun n x => Real.abs_cos_le_one _) (fun x => Real.continuous_cos.continuousAt.tendsto.comp
      (((hT.mul_const (f x)).div_const ℏ).neg)) v
  have hs := C.strong_limit (fun n x => Real.sin (-(T n * f x / ℏ)))
    (fun x => Real.sin (-(t * f x / ℏ))) 1 (fun n => by fun_prop) (by fun_prop) zero_le_one
    (fun n x => Real.abs_sin_le_one _) (fun x => Real.continuous_sin.continuousAt.tendsto.comp
      (((hT.mul_const (f x)).div_const ℏ).neg)) v
  simp_rw [geo_translation_trig, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  exact hc.add (tendsto_const_nhds.smul hs)

/-- Displacements compose additively in the unitary spectral representation,
including generators with unbounded spectrum. -/
theorem geo_translation_add {P : SourcePVM H} (C : SourceBorelCalculus P)
    (t u ℏ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    geoTranslation C (t + u) ℏ f = geoTranslation C t ℏ f * geoTranslation C u ℏ f := by
  let c (v x : ℝ) := Real.cos (-(v * f x / ℏ))
  let s (v x : ℝ) := Real.sin (-(v * f x / ℏ))
  have hc (v : ℝ) : sourceBoundedBorel (c v) := ⟨by dsimp [c]; fun_prop, 1, zero_le_one, fun _ => Real.abs_cos_le_one _⟩
  have hs (v : ℝ) : sourceBoundedBorel (s v) := ⟨by dsimp [s]; fun_prop, 1, zero_le_one, fun _ => Real.abs_sin_le_one _⟩
  have hcadd : C.operator (c (t+u)) = C.operator (c t) * C.operator (c u) -
      C.operator (s t) * C.operator (s u) := by
    have he : c (t+u) = fun x => c t x * c u x + (-1) * (s t x * s u x) := by
      funext x
      simp only [c,s, show -((t+u)*f x/ℏ) = -(t*f x/ℏ) + -(u*f x/ℏ) by ring, Real.cos_add, neg_one_mul, sub_eq_add_neg]
    rw [he, C.add _ _ (sourceBoundedBorel_mul (hc t) (hc u))
        (sourceBoundedBorel_smul (-1) (sourceBoundedBorel_mul (hs t) (hs u))),
      C.smul _ _ (sourceBoundedBorel_mul (hs t) (hs u)), C.mul _ _ (hc t) (hc u), C.mul _ _ (hs t) (hs u)]
    simp [sub_eq_add_neg]
  have hsadd : C.operator (s (t+u)) = C.operator (s t) * C.operator (c u) +
      C.operator (c t) * C.operator (s u) := by
    have he : s (t+u) = fun x => s t x * c u x + c t x * s u x := by
      funext x
      simp only [c,s,show -((t+u)*f x/ℏ) = -(t*f x/ℏ) + -(u*f x/ℏ) by ring, Real.sin_add]
    rw [he, C.add _ _ (sourceBoundedBorel_mul (hs t) (hc u)) (sourceBoundedBorel_mul (hc t) (hs u)),
      C.mul _ _ (hs t) (hc u), C.mul _ _ (hc t) (hs u)]
  simp only [geo_translation_trig]
  change C.operator (c (t+u)) + Complex.I • C.operator (s (t+u)) =
    (C.operator (c t) + Complex.I • C.operator (s t)) * (C.operator (c u) + Complex.I • C.operator (s u))
  rw [hcadd, hsadd]
  simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul]
  abel

theorem geo_translation_zero {P : SourcePVM H} (C : SourceBorelCalculus P)
    (ℏ : ℝ) (f : ℝ → ℝ) : geoTranslation C 0 ℏ f = 1 := by
  have hone : C.operator (fun _ => 1) = 1 := by
    simpa only [indicator_univ, P.univ] using C.indicator univ MeasurableSet.univ
  simp [geo_translation_trig, sourceBorel_zero, hone]

end UV.SectorPlane
