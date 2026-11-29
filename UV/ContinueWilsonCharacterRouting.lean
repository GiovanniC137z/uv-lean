import UV.ContinueWilsonVisitedMatrix

/-! The absolute carrier sum of a routed Wilson character term. The
four length windows are signed Fourier integrals of the same smooth
density; a zero axial mark changes its integer power. Momentum conservation
may remove terms from this sum, and open charged lines carry fixed routes. -/

noncomputable section
open Finset Real MeasureTheory Set
open scoped ENNReal ComplexOrder ContDiff
open UV.FurtherCurvatureShell (TorusMode)
namespace UV

/-- Independent charged and photon routing data for one term in the
finite expansion in marks, hop directions and spin coefficients. -/
structure WilsonCharacterRouting (n t o : ℕ) (r : Fin 4 → ℕ) (extra : Fin t → ℕ) (N : Fin 4 → ℕ) where
  incomingAxis : Fin n → Fin 4
  outgoingAxis : Fin n → Fin 4
  incomingOrientation : Fin n → Bool
  outgoingOrientation : Fin n → Bool
  incomingEndpoint : Fin n → Bool
  outgoingEndpoint : Fin n → Bool
  shortOrientation : (j : Fin 4) → Fin (r j) → Bool
  lengthPower : (Fin n → TorusMode) → (j : Fin 4) → Fin (N j+1)
  axialOffset : (Fin n → TorusMode) → (Fin t → TorusMode) → Fin 4 → ℤ
  firstShift : (Fin n → TorusMode) → Fin t → TorusMode
  secondShift : (Fin n → TorusMode) → Fin t → TorusMode
  furtherShift : (Fin n → TorusMode) → (i : Fin t) → Fin (extra i) → TorusMode
  openMomentum : (Fin n → TorusMode) → Fin o → TorusMode
  admitted : (Fin n → TorusMode) → (Fin t → TorusMode) →
    ((j : Fin 4) → Fin (r j) → TorusMode) → Bool

open WilsonCharacterRouting

variable {n t o : ℕ} {r : Fin 4 → ℕ} {extra : Fin t → ℕ} {N : Fin 4 → ℕ}
variable (R : WilsonCharacterRouting n t o r extra N)

/-- The length power from zero marks varies with the momenta; the fixed
inverse power records the chosen finite spin term in the hopping operator. -/
def WilsonCharacterRouting.lengthWeight (u : ℝ → ℂ) (a b : ℕ) (q : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖wilsonLengthCharacter (fun h : ℝ => u h*(h:ℂ)^a/(h:ℂ)^b) q‖

def WilsonCharacterRouting.shortTrace (u : ℝ → ℂ) (b : Fin 4 → ℕ) (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (j : Fin 4) (l : Fin (r j) → TorusMode) : ℝ≥0∞ :=
  lengthWeight u (R.lengthPower p j) (b j)
    ((∑ i, if R.shortOrientation j i then l i j else -(l i j))+R.axialOffset p k j) *
  ∏ i, ENNReal.ofReal (wilsonChargedFactor (l i))

def WilsonCharacterRouting.longTrace (p : Fin n → TorusMode) (i : Fin t) (k : TorusMode) : ℝ≥0∞ :=
  ENNReal.ofReal (wilsonChargedFactor (k+R.firstShift p i) * wilsonChargedFactor (k+R.secondShift p i) *
    ∏ l, wilsonChargedFactor (k+R.furtherShift p i l))

def WilsonCharacterRouting.chargedSum (u : ℝ → ℂ) (b : Fin 4 → ℕ) (p : Fin n → TorusMode) : ℝ≥0∞ :=
  ∑' k : Fin t → TorusMode, (∏ i, R.longTrace p i (k i)) *
    ∑' l : (j : Fin 4) → Fin (r j) → TorusMode,
      (if R.admitted p k l then ∏ i, ENNReal.ofReal (wilsonChargedFactor (R.openMomentum p i)) else 0) *
        ∏ j, R.shortTrace u b p k j (l j)

def WilsonCharacterRouting.absoluteSum (u : ℝ → ℂ) (b : Fin 4 → ℕ) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) : ℝ≥0∞ :=
  ∑' p : Fin n → TorusMode, R.chargedSum u b p * ∏ i, wilsonPhotonCharacter D (p i)
    (R.incomingAxis i) (R.outgoingAxis i) (R.incomingOrientation i) (R.outgoingOrientation i)
    (R.incomingEndpoint i) (R.outgoingEndpoint i)

theorem WilsonCharacterRouting.charged_uniform {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1:ℝ) 2)
    (b : Fin 4 → ℕ) : ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ p, R.chargedSum u b p ≤ C := by
  let W := fun (j : Fin 4) (q : ℤ) => ∑ a : Fin (N j+1), lengthWeight u a (b j) q
  have hW (j) : (∑' q,W j q)<⊤ := by
    have he : (∑' q,W j q) = ∑ a : Fin (N j+1), ∑' q,lengthWeight u a (b j) q := by
      simpa only [tsum_fintype,W] using (ENNReal.tsum_comm (f:=fun (q : ℤ) (a : Fin (N j+1)) => lengthWeight u a (b j) q))
    rw [he]
    exact ENNReal.sum_lt_top.mpr fun a _ => wilson_weighted_window_fourier hu hs a (b j)
  obtain ⟨C,hC,ha⟩ := wilson_all_charged_graph_bound t r extra W hW
  refine ⟨C,hC,fun p => le_trans (ENNReal.tsum_le_tsum (fun k => mul_le_mul_left' (ENNReal.tsum_le_tsum (fun l => ?_)) _))
    (ha R.shortOrientation (R.axialOffset p) (R.firstShift p) (R.secondShift p) (R.furtherShift p))⟩
  change (if R.admitted p k l then ∏ i, ENNReal.ofReal (wilsonChargedFactor (R.openMomentum p i)) else 0) *
    (∏ j,R.shortTrace u b p k j (l j)) ≤ _
  apply (mul_le_of_le_one_left' (show (if R.admitted p k l then ∏ i,
    ENNReal.ofReal (wilsonChargedFactor (R.openMomentum p i)) else 0) ≤ 1 from ?_)).trans
  · apply prod_le_prod'
    intro j _
    apply mul_le_mul_right'
    exact single_le_sum (f:=fun a : Fin (N j+1) => lengthWeight u a (b j) _) (fun _ _ => zero_le _) (mem_univ (R.lengthPower p j))
  · split
    · apply prod_le_one' (fun i _ => ?_)
      exact (ENNReal.ofReal_le_ofReal (wilson_charged_factor_range _).2).trans_eq ENNReal.ofReal_one
    · exact zero_le _

/-- One constant controls the full joint sum at every positive-semidefinite
photon covariance. The same routing and charged windows work at every depth. -/
theorem WilsonCharacterRouting.joint_budget {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1:ℝ) 2)
    (b : Fin 4 → ℕ) : ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ p,p≠0 → (D p).PosSemidef) → R.absoluteSum u b D ≤ C*(8*wilsonPhotonBudget D)^n := by
  obtain ⟨C,hC,h⟩ := R.charged_uniform hu hs b
  exact ⟨C,hC,fun D hD => wilson_joint_character_graph hD _ _ _ _ _ _ _ h⟩

theorem WilsonCharacterRouting.marked_return_finite {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1:ℝ) 2)
    (b : Fin 4 → ℕ) {d : ℝ} (hd : 0<d) :
    (∫⁻ L in Ioi (0:ℝ), R.absoluteSum u b (wilsonVisitedMatrix L) ∂wilsonNormalReturnMeasure d) < ⊤ := by
  obtain ⟨C,hC,h⟩ := R.joint_budget hu hs b
  exact wilson_derived_graph_depth hd n _ hC fun L hL => h _ fun p _ => wilson_visited_matrix_positive hL.le p

end UV
