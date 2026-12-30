import UV.PairPlaneFrameChange

/-! Transport of the formal inverse and all its coefficients under a change of angular basis. The compatibility premise is imposed only on the positive orders of the original response. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

def readAt (r : ℝ) (e : Direction) : Response Direction →+* Mat :=
  (show C(ℝ × Direction,ℂ) →+* ℂ from
    { toFun := fun f => f (r,e)
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }).mapMatrix

theorem readAt_value (r : ℝ) (e : Direction) (A : Response Direction) :
    readAt r e A = readMatrix A r e := rfl

namespace Axes
variable {e : Direction} (U V : Axes e) (F G : ℕ → Response Direction)
    (r : ℝ)

theorem inverse_covariant
    (h : ∀ n, n ≠ 0 → readMatrix (F n) r e = U.change V (readMatrix (G n) r e))
    (n : ℕ) : readMatrix (residue F n) r e =
      U.change V (readMatrix (residue G n) r e) := by
  let ρ := readAt r e
  let σ := (U.change V).comp ρ
  have eq : PowerSeries.map ρ (series F) = PowerSeries.map σ (series G) := by
    ext1 j
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map,series,series,
      PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    split
    · rw [map_one,map_one]
    next hj => exact h j hj
  have inv : PowerSeries.map ρ (resolvent F) = PowerSeries.map σ (resolvent G) := by
    apply left_inv_eq_right_inv (a:=PowerSeries.map ρ (series F))
    · rw [←map_mul,(inverse F).2.1,map_one]
    rw [eq,←map_mul,(inverse G).1,map_one]
  have hn := congrArg (PowerSeries.coeff n) inv
  rw [PowerSeries.coeff_map,PowerSeries.coeff_map] at hn
  exact hn

theorem tensor_covariant
    (h : ∀ n, n ≠ 0 → readMatrix (F n) r e = U.change V (readMatrix (G n) r e))
    (n : ℕ) (x y : Q) :
    U.lift (readMatrix (residue F n) r e) x y =
      V.lift (readMatrix (residue G n) r e) x y := by
  rw [U.inverse_covariant V F G r h,U.lift_change]

end Axes

end UV.PairPlane.Diagonal.Screen
