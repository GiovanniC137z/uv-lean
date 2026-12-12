import UV.LockedDepthTail
import UV.ScalarFinitePart

/-! Both virtual lines are read on the same copy and have the same
depth parameter. These statements concern the scalar comparison. -/
noncomputable section
open MeasureTheory Real
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (diamond : Plane E)

def Plane.bubbleSample (a M m : ℝ) (n : ℕ) (P q : LoopMomentum) :=
  let x := diamond.lineSquare q
  let y := diamond.lineSquare (q + P)
  let H := depthProfile M x + depthProfile M y
  H^n * exp (-(a*H)) / ((x+m^2)*(y+m^2))

theorem Plane.bubble_sample_eq (a M m : ℝ) (n : ℕ) (P : LoopMomentum) :
    diamond.bubbleSample a M m n P = scalarDepthWeighted n a M m P := by
  funext q
  rw [scalarDepthWeighted,scalarBubbleIntegrand_exponential]
  simp only [Plane.bubbleSample,Plane.lineSquare_norm,scalarDepthSum,mul_div_assoc]

theorem Plane.bubble_depth {a M m : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hm : 0 < m)
    (n : ℕ) (P : LoopMomentum) :
    Integrable (diamond.bubbleSample a M m n P) ∧
    (-1:ℝ)^n * iteratedDeriv n (fun b => scalarBubble b M m P) a =
      (2*π)^(-4:ℤ) * (∫ q, diamond.bubbleSample a M m n P q) ∧
    0 < (2*π)^(-4:ℤ) * (∫ q, diamond.bubbleSample a M m n P q) := by
  rw [diamond.bubble_sample_eq,scalarBubble_iteratedDeriv ha hM hm,
    ←mul_assoc,←mul_pow]
  norm_num
  exact ⟨scalarDepthWeighted_integrable ha hM hm n P,rfl,scalarBubbleMoment_pos ha hM hm n P⟩

theorem Plane.bubble_product {a : ℝ} (ha : 0 < a) (M m : ℝ) (P q : LoopMomentum) :
    let f := diamond.momentDensity (oqedMeasure (a*M)) a m 0
    diamond.bubbleSample a M m 0 P q = f q * f (q + P) := by
  dsimp only
  rw [diamond.bubble_sample_eq,(diamond.oqed_line ha le_rfl M m).1]
  simp [scalarDepthWeighted,scalarBubbleIntegrand,scalarCovariance,oneLineIntegrand]

/-- A two-sided interval using only the leading term, depth and masses. -/
theorem bubble_finite_part_interval {a M m : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hm : 0 < m) :
    let L := scalarFinitePartLeading a m
    let ε := ((2+π/4)*(2*a*m))/(8*π^2)
    scalarBubble a M m 0 ∈ Set.Icc (L-ε) (exp (2*a*M)*(L+ε)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (scalarBubble_zero_mass_finite_part ha hm)
  obtain ⟨hx,hy⟩ := scalarBubble_kernel_mass_sandwich ha hM hm
  dsimp only
  exact ⟨by linarith,by linarith [mul_le_mul_of_nonneg_left hu (exp_pos (2*a*M)).le]⟩

end UV.SectorPlane
