import UV.PhotonLimitWindowLaplace
import UV.PhotonLimitWindowNoGap

/-! A bound for any positive Laplace representation of one transverse mode of the neutral stationary process. The unweighted fraction refers to the original finite measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonBand.Window

set_option maxHeartbeats 1500000

open UV.PhotonBand

open UV.PhotonLimit.Spectral Real
variable {δ k : ℝ} {F : ℝ → ℝ} (M : Mode F k δ)

def portion (δ : ℝ) := √(ratio δ) * floorMass δ * (1-δ)

theorem portion_pos (hd : 0 ≤ δ) (hw : δ < 1) : 0 < portion δ :=
  mul_pos (mul_pos (Real.sqrt_pos.mpr (ratio_pos hd hw)) (floor_pos hd)) (sub_pos.mpr hw)

include M in
theorem equal_time :
    1 / (2*k*(1+δ)) ≤ F 0 ∧ F 0 ≤ 1 / (2*k*(1-δ)) := by
  have h := M.both (fun _:Unit => 0) (fun _ => 1)
  simpa [toe,base,one_div,mul_inv_rev] using h

variable (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ E ∂μ, 0 ≤ E)
  (he : ∀ t, 0 ≤ t → lap μ t = F t)

include M hs he in
theorem mode_weight :
    floorMass δ ≤ (squared μ).real (window (ratio δ) (k^2)) ∧
    √(ratio δ) * floorMass δ / (2*k) ≤ μ.real (interval (ratio δ) k) ∧
    portion δ * μ.real univ ≤ μ.real (interval (ratio δ) k) := by
  have h := M.stieltjes μ hs he
  have hm := original_mass μ M.pos hs M.nn M.small h
  refine ⟨central _ M.pos (supported μ) M.nn M.small h,hm,?_⟩
  have h0 : μ.real univ = F 0 := by simpa [lap] using he 0 le_rfl
  rw [h0]
  have hx := sub_pos.mpr M.small
  have hk := M.pos
  refine (mul_le_mul_of_nonneg_left (equal_time M).2 (portion_pos M.nn M.small).le).trans
    (le_trans (le_of_eq ?_) hm)
  unfold portion
  field_simp

include M in
theorem mode_exists :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ E ∂μ, 0 < E) ∧
      (∀ t, 0 ≤ t → lap μ t = F t) ∧
      floorMass δ ≤ (squared μ).real (window (ratio δ) (k^2)) ∧
      √(ratio δ) * floorMass δ / (2*k) ≤ μ.real (interval (ratio δ) k) ∧
      portion δ * μ.real univ ≤ μ.real (interval (ratio δ) k) := by
  obtain ⟨ν,hν,hp,hl,_⟩ := M.spectrum
  exact ⟨ν,hν,hp,hl,mode_weight M ν (hp.mono fun _ h => h.le) hl⟩

end UV.PhotonBand.Window
