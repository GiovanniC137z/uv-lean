import UV.ContinueOrderedCurrentMatterSeries

/-! The Fourier derivatives of the full matter logarithm equal the absolutely
summable integrals of the marked, signed closed hopping words, for every
finite list of momenta and unit polarizations. -/

noncomputable section

open MeasureTheory

namespace UV.SectorPlane.OrderedTwoBandPath

def fourierWeight (q : ℝ) {a : ℝ} (ha : 0 ≤ a) : List ElectricMark → MatterWeight
  | [] => .one
  | j::xs =>
    let W := fourierWeight q ha xs
    let A := realProbeWeight q (j.tests a).1 (fun n d => (test_bounds j ha n d).1)
    let D := realProbeWeight q (j.tests a).2 (fun n d => (test_bounds j ha n d).2)
    (W.mul A).add ((MatterWeight.const Complex.I).mul (W.mul D))

theorem fourier_weight_value (q : ℝ) {a : ℝ} (ha : 0 ≤ a) (xs : List ElectricMark)
    (n : ℕ) (d : Fin n → OrderedHopStep) :
    (fourierWeight q ha xs).value n d =
      (-Complex.I*(q:ℂ))^xs.length *
        (xs.map (fun j => (Real.exp (-a*‖j.momentum‖):ℂ)*j.current (returnPath d))).prod := by
  induction xs with
  | nil => simp [fourierWeight,MatterWeight.one]
  | cons j xs ih =>
    simp only [fourierWeight,MatterWeight.add,MatterWeight.mul,MatterWeight.const,realProbeWeight,
      ih,List.length_cons,List.map_cons,List.prod_cons,pow_succ,ElectricMark.tests,mode_connection_integral,
      Complex.reCLM_apply,Complex.imCLM_apply]
    let z := Real.exp (-a*‖j.momentum‖) • j.current (returnPath d)
    have hz : (Real.exp (-a*‖j.momentum‖):ℂ)*j.current (returnPath d) = (z.re:ℂ) + Complex.I*(z.im:ℂ) := by
      rw [mul_comm Complex.I,Complex.re_add_im]
      exact Complex.real_smul.symm
    rw [hz]
    ring

theorem MatterSeries.total_fourier_variation (S : MatterSeries) (q : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (xs : List ElectricMark) (B : RealConnection) :
    mixedVariation (xs.map fun j => j.tests a) (S.total MatterWeight.one q) B =
      S.total (fourierWeight q ha xs) q B := by
  induction xs generalizing B with
  | nil => rfl
  | cons j xs ih =>
    let W := fourierWeight q ha xs
    let h₁ := fun n d => (test_bounds j ha n d).1
    let h₂ := fun n d => (test_bounds j ha n d).2
    simp only [List.map_cons,mixedVariation,ih]
    rw [(S.direction W q B _ h₁).deriv,(S.direction W q B _ h₂).deriv]
    rw [fourierWeight,S.total_add,S.total_const_mul]

/-- The based charged contribution before any insertions, keeping its signed
two-slot trace and its native 1/N coefficient on every summand. -/
def MatterSeries.logarithm (S : MatterSeries) (q : ℝ) (B : RealConnection) : ℂ :=
  ∑' n, ∫ d, orderedHopLogWord S.m S.σ S.g (backgroundPhases q (S.φ n) B) d

theorem MatterSeries.logarithm_eq (S : MatterSeries) (q : ℝ) :
    S.logarithm q = S.total MatterWeight.one q := by
  funext B
  simp only [MatterSeries.logarithm,MatterSeries.total,log_word_phase,MatterSeries.term,
    MatterWeight.one,one_mul,MatterSeries.word]

/-- With any real continuous background, the actual ordinary Fourier
variations can be taken inside both the length sum and displacement integrals. -/
theorem MatterSeries.marked_logarithm (S : MatterSeries) (q : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (xs : List ElectricMark) (B : RealConnection) :
    mixedVariation (xs.map fun j => j.tests a) (S.logarithm q) B =
      ∑' n, ∫ d, ((-Complex.I*(q:ℂ))^xs.length *
        (xs.map (fun j => (Real.exp (-a*‖j.momentum‖):ℂ)*j.current (returnPath d))).prod) *
        orderedHopLogWord S.m S.σ S.g (backgroundPhases q (S.φ n) B) d := by
  simp only [S.logarithm_eq,S.total_fourier_variation q ha,total,term,fourier_weight_value,
    log_word_phase,word,mul_assoc]

/-- Absolute convergence holds for the actual source coefficients, including
all repeated and coincident Fourier probes, at the same hopping gap. -/
theorem MatterSeries.marked_logarithm_absolute (S : MatterSeries) (q : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (xs : List ElectricMark) (B : RealConnection) :
    let F := fun n (d : Fin n → OrderedHopStep) =>
      ((-Complex.I*(q:ℂ))^xs.length *
        (xs.map (fun j => (Real.exp (-a*‖j.momentum‖):ℂ)*j.current (returnPath d))).prod) *
        orderedHopLogWord S.m S.σ S.g (backgroundPhases q (S.φ n) B) d
    (∀ n, Integrable (F n)) ∧ Summable (fun n => ∫ d, ‖F n d‖) := by
  let W := fourierWeight q ha xs
  apply And.intro
  · intro n
    simpa only [W,term,fourier_weight_value,log_word_phase,word,mul_assoc] using
      (show Integrable (fun d => S.term W q B n d) from S.term_integrable W q B n)
  · simpa only [W,term,fourier_weight_value,log_word_phase,word,mul_assoc] using S.term_summable W q B

end UV.SectorPlane.OrderedTwoBandPath
