import UV.ParityFinishAtom
import UV.ParityFinishComparison

/-! The optical implication in the manuscript's spectral coordinates.
Both the inclusive cut and the unsubtracted heat integral below are
functions of the *same* matrix covariance. No bounded phase, gap estimate,
normalized Dirac weight or spectral inequality for a scalar phase is an
input. The physical inclusivity test remains a hypothesis, exactly as in
the proposition. This does not posit that general matrix covariances pass it.
-/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace UV.ParityFinish
variable {n r : ℕ} {G : Covariance n} {m X ε : ℝ}

/-- The two-current density with the common external shell factor. -/
def Covariance.cut (G : Covariance n) (S : ℝ) (z : ℂ) :=
  ‖z‖^2 * (parityPhaseCut G.phase S / (2*π^2))

/-- The unsubtracted quadratic coefficient, tested at the original lower
proper-time endpoint ε. No infrared or large-time cutoff is inserted. -/
def Covariance.bare (G : Covariance n) (X ε : ℝ) :=
  (∫ t in Ioi ε, parityHeatPolarization G.phase X t)/(2*π^2)

def Covariance.observed (G : Covariance n) (X ε : ℝ) (z : ℂ) :=
  ‖z‖^2 * G.bare X ε

/-- Inclusion of the actual r crossed channels and nonnegativity off
threshold. Vanishing of the common readout at isolated energies is harmless. -/
def Optical (A : Atom G m r) (f : ℝ → ℂ) :=
  ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)), f S ≠ 0 ∧
    (if 4*m^2 < S then A.crossed S (f S) else 0) ≤ G.cut S (f S)

theorem optical_includes (A : Atom G m r) (hm : 0 < m) (f : ℝ → ℂ) (h : Optical A f) :
    Includes G.phase m r := by
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with S hh hS
  obtain ⟨hz,hc⟩ := hh
  have hp : 0 < ‖f S‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have he : 0 < 2*π^2 := by positivity
  rw [Covariance.cut] at hc
  by_cases ht : 4*m^2 < S
  · rw [if_pos ht,A.crossed_eq hm ht.le] at hc
    have h₁ := (le_of_mul_le_mul_left hc hp)
    have h₂ := (div_le_div_iff₀ (by positivity) he).mp h₁
    rw [step_cut _ hS]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 12*π^2)
    linarith only [h₂]
  · rw [if_neg ht] at hc
    rw [step_cut_low hS (le_of_not_gt ht),mul_zero]
    simpa using (le_div_iff₀ he).mp (nonneg_of_mul_nonneg_right hc hp)

theorem Covariance.heat_upper (G : Covariance n) (hX : 0 < X)
    (he : 0 < ε) (h₁ : ε ≤ 1) :
    |G.bare X ε| ≤ (n:ℝ)/(2*π^2)*log (ε⁻¹) + |G.bare X 1| := by
  unfold bare
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < 2*π^2)]
  exact (div_le_div_of_nonneg_right (heat_growth G.measurable G.bound hX he h₁)
    (by positivity : 0 ≤ 2*π^2)).trans_eq (by ring)

/-- The leading lower coefficient at every inverse cutoff R, matching
upper logarithmic order, and divergence. Rank one already suffices.
The last clause exhibits the exact exception for a vanishing exterior
readout at the chosen spacelike momentum. -/
theorem optical_log (A : Atom G m r) (hm : 0 < m) (hr : 1 ≤ r)
    (f : ℝ → ℂ) (h : Optical A f) (hX : 0 < X) :
    (∀ ε > 0, IntegrableOn (parityHeatPolarization G.phase X) (Ioi ε)) ∧
    (∃ C : ℝ, ∀ R ≥ 4*m^2,
      (r:ℝ)/(12*π^2)*log (R/(4*m^2)) - C ≤ G.bare X (R⁻¹)) ∧
    (∀ ε > 0, ε ≤ 1 → |G.bare X ε| ≤ (n:ℝ)/(2*π^2)*log (ε⁻¹)+|G.bare X 1|) ∧
    Tendsto (G.bare X) (𝓝[>] 0) atTop ∧
    (∀ z : ℂ, z ≠ 0 → Tendsto (fun ε => G.observed X ε z) (𝓝[>] 0) atTop) ∧
    (∀ ε, G.observed X ε 0 = 0) := by
  have hi := optical_includes A hm f h
  have hd := diverges G.measurable G.bound hm hX hr hi
  exact ⟨fun ε he => (heat_cutoff G.measurable G.bound hX he).1,
    ⟨_,fun R hR => log_lower G.measurable G.bound hm hX hi hR⟩,
    fun _ => G.heat_upper hX,hd,
    fun _ hz => hd.const_mul_atTop (sq_pos_of_pos (norm_pos_iff.mpr hz)),
    fun ε => by simp [Covariance.observed]⟩

end UV.ParityFinish
