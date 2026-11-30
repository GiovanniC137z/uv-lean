import UV.WilsonWienerContact

/-! A fixed transverse two-photon test distinguishes the two orders
of integration with the very same physical oriented Wilson loop. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus MeasureTheory AddCircle
open scoped Matrix.Norms.L2Operator ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance twoMarkCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance twoMarkCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The unshifted matrix of the actual oriented two-mark term on the
period cell. Its charged translation character is supplied by its length
Fourier coefficient at the negative signed shift. -/
def twoMarkIntegrand (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (j : Fin 4) (s : Bool)
    (p k : Frequency) (x : LengthTorus) : DiracMatrix :=
  let h := cellLength x
  let l := (wilsonHopSign s:ℝ)*h j
  let S := ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k h)⁻¹
  let spin := wilsonVisitSpin j (wilsonHopSign s) (h j) w
  (preparedVacuum m w ρ x:ℂ) • (S*(((-Complex.I)^2*wilsonSegmentMark (p j) l*wilsonSegmentMark (-(p j)) l) • spin))

private theorem two_mark_estimates {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (j : Fin 4) (s : Bool) (p : Frequency) :
    (∀ k, Continuous (twoMarkIntegrand m w ρ j s p k)) ∧
    (∑' k : Frequency, ENNReal.ofReal ‖mFourierCoeff (twoMarkIntegrand m w ρ j s p k)
      (Pi.single j (-(wilsonHopSign s*k j)))‖)<⊤ := by
  let P := fun i : Fin 2 => if i=0 then p else -p
  have same (k) : twoMarkIntegrand m w ρ j s p k=contactCell m w ρ j s P k := by
    funext x
    simp [twoMarkIntegrand,contactCell,P,Fin.prod_univ_two]
  obtain ⟨K,finite,budget⟩ := contact_matrix_budget hm hw ρ sm supp 2
  obtain ⟨regular,bd⟩ := budget j s P
  simp_rw [same]
  exact ⟨regular,bd.trans_lt (ENNReal.mul_lt_top finite ENNReal.ofReal_lt_top)⟩

theorem averaged_two_mark {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (j : Fin 4) (s : Bool) (p : Frequency) :
    (∑' k : Frequency, ENNReal.ofReal ‖mFourierCoeff (twoMarkIntegrand m w ρ j s p k)
      (Pi.single j (-(wilsonHopSign s*k j)))‖)<⊤ :=
  (two_mark_estimates hm hw ρ sm supp j s p).2

/-- Absolute charged-momentum convergence of the trace of the actual oriented hop
carrying both marks, averaged against the full four-length preparation.
The measure is normalized Haar on the length cell of period 2π. -/
theorem averaged_two_mark_trace {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (j : Fin 4) (s : Bool) (p : Frequency) :
    (∑' k : Frequency, ENNReal.ofReal ‖∫ x : LengthTorus,
      wilsonMarkCharacter (wilsonHopSign s*k j) (cellLength x j) *
        (twoMarkIntegrand m w ρ j s p k x).trace‖)<⊤ := by
  obtain ⟨regular,finite⟩ := two_mark_estimates hm hw ρ sm supp j s p
  let F := twoMarkIntegrand m w ρ j s p
  let q := fun k : Frequency => (Pi.single j (-(wilsonHopSign s*k j)) : Frequency)
  have read (k) := shifted_trace_integral (F k) (regular k) j (wilsonHopSign s*k j)
  change (∑' k : Frequency, ENNReal.ofReal ‖∫ x : LengthTorus, wilsonMarkCharacter
    (wilsonHopSign s*k j) (cellLength x j) * (F k x).trace‖)<⊤
  simp_rw [read]
  calc
    _ ≤ ∑' k, (4:ℝ≥0∞)*ENNReal.ofReal ‖mFourierCoeff (F k) (q k)‖ := by
      apply ENNReal.tsum_le_tsum
      intro k
      simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal (wilson_trace_le_opnorm (mFourierCoeff (F k) (q k)))
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (by norm_num) finite

end UV.WilsonWiener
