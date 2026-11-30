import UV.WilsonWienerJointFrequency

/-! The actual shared preparation and vacuum determinant in the marginal
one-vertex loops. Further Fourier factors may correlate all four lengths. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus
open scoped Matrix.Norms.L2Operator ENNReal

def cellLength (x : LengthTorus) (j : Fin 4) := 2*π*chartRep x j

theorem cell_read (x : LengthTorus) :
    (∀ j,cellLength x j∈Ioc (0:ℝ) (2*π)) ∧ lengthPoint (cellLength x)=x := by
  constructor
  · intro j
    obtain ⟨lo,hi⟩ := (AddCircle.equivIoc (1:ℝ) 0 (x j)).2
    exact ⟨mul_pos (by positivity) lo,(mul_le_mul_of_nonneg_left (show chartRep x j≤1 by
      simpa only [zero_add] using hi) (by positivity : 0≤2*π)).trans_eq (mul_one _)⟩
  · apply Eq.trans _ (chart_rep x)
    funext j
    apply congrArg (fun t : ℝ => (t:UnitAddCircle))
    change 2*π*chartRep x j/(2*π)=chartRep x j
    field_simp

def preparedVacuum (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (x : LengthTorus) : ℝ :=
  (∏ j,ρ j (cellLength x j))*wilsonZeroPhotonWeight m w (cellLength x)

theorem prepared_vacuum_symbol {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (hs : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2) :
    ∃ B : ℝ, Represents B (fun x => realSpin (preparedVacuum m w ρ x)) := by
  obtain ⟨F,B,rep,read⟩ := physical_density_weight hm hw ρ sm hs
  refine ⟨B,?_⟩
  have eq (x : LengthTorus) : F x=preparedVacuum m w ρ x := by
    obtain ⟨cell,lift⟩ := cell_read x
    exact (congrArg F lift).symm.trans (read (cellLength x) cell)
  exact (funext eq) ▸ rep

/-- A single determinant weights all marginal loops. Momentum offsets
and path orientations are arbitrary. An interleaved Fourier multiplier
costs its Wiener budget; the constant is independent of that multiplier. -/
theorem prepared_leading_loops {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ w) (r : Fin 4 → ℕ)
    (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j))
    (hs : ∀ j, Function.support (ρ j) ⊆ Icc (1:ℝ) 2) :
    ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ (B : ℝ) (G : Symbol), Represents B G →
      ∀ (s : (j : Fin 4) → Fin (r j) → Bool) (q : Frequency),
      (∑' k : (j : Fin 4) → Fin (r j) → Frequency,
        ENNReal.ofReal ‖mFourierCoeff (fun x => realSpin (preparedVacuum m w ρ x)*G x)
          (fun j => signedFrequency j (s j) (k j) (q j))‖ *
        ∏ j, ∏ i, ENNReal.ofReal ((wilsonPrincipal m w (k j i))⁻¹)) ≤ C*ENNReal.ofReal B := by
  obtain ⟨A,vac⟩ := prepared_vacuum_symbol hm hw ρ sm hs
  have A0 : 0≤A := (norm_nonneg _).trans (vac.bound 0)
  obtain ⟨D,finite,bound⟩ := principal_loops_uniform hm hw r
  refine ⟨D*ENNReal.ofReal A,ENNReal.mul_lt_top finite ENNReal.ofReal_lt_top,fun B G g s q => ?_⟩
  have exactBound := bound (A*B) _ (vac.product g) s q
  simpa only [ENNReal.ofReal_mul A0,mul_assoc] using exactBound

end UV.WilsonWiener
