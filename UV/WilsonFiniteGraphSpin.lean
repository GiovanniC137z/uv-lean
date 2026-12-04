import UV.WilsonFiniteGraphProjection

/-! The full spin entry in the original Wilson action and its complete
finite kinetic/scalar expansion under the single history integral. -/

noncomputable section
namespace UV.WilsonCharge.VisitGraph

open Classical Finset Set MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ContDiff ENNReal ComplexOrder

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

abbrev SpinLabel (s : Fin 4 → ℕ) (r : Fin t → ℕ) (c : Fin o → ℕ) := VisitSlot s r c → Fin 4

def kineticCount (kin : VisitSlot s r c → Bool) (j : Fin 4) :=
  ∑ v : VisitSlot s r c, if G.axis v = j then (if kin v then 1 else 0 : ℕ) else 0

def spinConstant (m w : ℝ) (a b : SpinLabel s r c) (kin : VisitSlot s r c → Bool) : ℂ :=
  ∏ v, ((m:ℂ) + 4*w)⁻¹ * visitSpinCoefficient (G.axis v) (G.direction v) (kin v) w (a v) (b v)

def fullIntegrand (u : ℝ → ℂ) (m w : ℝ) (a b : SpinLabel s r c)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode)
    (h : Fin 4 → ℝ) : ℂ :=
  (∏ j, u (h j)) * ∏ v, finiteVisitSpin id m w h (a v, G.rowMode p k l v) (b v, G.colMode p k l v)
    (G.axis v,G.direction v) * G.projectedHop p k l h v

private theorem spin_entry_expansion (m w : ℝ) (a b : SpinLabel s r c) (p : Fin n → TorusMode)
    (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode) (h : Fin 4 → ℝ) (v : VisitSlot s r c) :
    finiteVisitSpin id m w h (a v, G.rowMode p k l v) (b v, G.colMode p k l v) (G.axis v,G.direction v) =
      ∑ kin : Bool, (wilsonChargedFactor (G.rowMode p k l v) : ℂ) *
        (((m:ℂ)+4*w)⁻¹*visitSpinCoefficient (G.axis v) (G.direction v) kin w (a v) (b v)) /
          (h (G.axis v) : ℂ) ^ (if kin then 1 else 0 : ℕ) := by
  rw [finiteVisitSpin, visit_spin_length_expansion, mul_sum]
  apply sum_congr rfl
  intro kin _
  simp only [id_eq, wilsonPrincipal, wilsonChargedFactor, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, div_eq_mul_inv, Complex.ofReal_inv, mul_inv_rev]
  ring

private theorem length_powers (h : Fin 4 → ℝ) (kin : VisitSlot s r c → Bool) :
    (∏ v, (h (G.axis v) : ℂ) ^ (if kin v then 1 else 0 : ℕ)) = ∏ j, (h j : ℂ) ^ G.kineticCount kin j := by
  rw [← prod_fiberwise univ G.axis]
  apply prod_congr rfl
  intro j _
  rw [kineticCount, ← sum_filter, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

theorem full_integrand_expansion (u : ℝ → ℂ) (m w : ℝ) (a b : SpinLabel s r c)
    {p : Fin n → TorusMode} (ok : G.Conserved p) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (h : Fin 4 → ℝ) :
    G.fullIntegrand u m w a b p k l h = ∑ kin : VisitSlot s r c → Bool,
      (G.spinConstant m w a b kin * ∏ v, (wilsonChargedFactor (G.rowMode p k l v) : ℂ)) *
        G.historyIntegrand u (G.kineticCount kin) p k l h := by
  unfold fullIntegrand
  rw [prod_mul_distrib]
  simp_rw [G.spin_entry_expansion]
  rw [prod_univ_sum, Fintype.piFinset_univ, sum_mul, mul_sum]
  apply sum_congr rfl
  intro kin _
  rw [← G.projected_history u (G.kineticCount kin) ok k l h]
  simp only [spinConstant, prod_div_distrib, prod_mul_distrib]
  rw [G.length_powers]
  ring

private theorem history_integrable {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1 : ℝ) 2) (b : Fin 4 → ℕ)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode) :
    Integrable (G.historyIntegrand u b p k l) (Measure.pi (fun _ : Fin 4 => volume)) := by
  have expansion := funext (G.history_integrand_expansion u b p k l)
  rw [expansion]
  apply integrable_finset_sum
  intro e _
  apply Integrable.const_mul
  apply Integrable.fintype_prod
  intro j
  obtain ⟨hc,hd⟩ := wilson_length_window hu hs (G.zeroPower p j).val (b j)
  apply (hd.continuous.integrable_of_hasCompactSupport hc).bdd_mul
  · apply Continuous.aestronglyMeasurable
    unfold wilsonMarkCharacter
    fun_prop
  · refine ⟨1, fun z => ?_⟩
    simpa only [wilsonMarkCharacter, Complex.ofReal_mul, Complex.ofReal_intCast] using
      (Complex.norm_exp_ofReal_mul_I ((G.phaseAt p k l j + G.endFrequency e p j : ℤ) * z)).le

/-- A single Wick contraction of the charged determinant at fixed spin
indices. It uses the actual signed interval at every marked visit, the
principal free inverse of the action and the unreduced covariance entries. -/
def fullAmplitude (u : ℝ → ℂ) (m w : ℝ) (a b : SpinLabel s r c)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (C : ℂ)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode) : ℂ :=
  if G.Conserved p then C * (∫ h, G.fullIntegrand u m w a b p k l h ∂Measure.pi (fun _ : Fin 4 => volume)) *
    ∏ i, G.bareEdge D p i else 0

theorem full_amplitude_expansion {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1 : ℝ) 2) (m w : ℝ) (a b : SpinLabel s r c)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (C : ℂ) (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) :
    G.fullAmplitude u m w a b D C p k l = ∑ kin, G.amplitude u (G.kineticCount kin) D
      (C * G.spinConstant m w a b kin) p k l := by
  by_cases ok : G.Conserved p
  · simp only [fullAmplitude, amplitude, if_pos ok]
    simp_rw [G.full_integrand_expansion u m w a b ok k l]
    rw [integral_finset_sum _ (fun kin _ => (G.history_integrable hu hs (G.kineticCount kin) p k l).const_mul _)]
    simp only [integral_const_mul, mul_sum, sum_mul]
    apply sum_congr rfl
    intro kin _
    ring
  · simp [fullAmplitude, amplitude, ok]

end UV.WilsonCharge.VisitGraph
