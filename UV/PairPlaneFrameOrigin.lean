import UV.PairPlaneFrameCovariance

/-! Basis independence at the soft endpoint follows from agreement of the undivided tensors on positive radii alone. Only three by three physical test pairs are needed at each fixed unit direction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

namespace Axes
variable {e : Direction} (U V : Axes e) (F G : ℕ → Response Direction)

theorem continuous_lift (A : Response Direction) (x y : Q) :
    Continuous (fun r => U.lift (readMatrix A r e) x y) := by
  simp only [lift,readMatrix,Matrix.of_apply]
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact (continuous_const.mul ((A i j).continuous.comp
    (continuous_id.prodMk continuous_const))).mul continuous_const

def Compatible := ∀ n, n ≠ 0 → ∀ r : ℝ, 0 < r → ∀ i j,
  U.lift ((r:ℂ)^2 • readMatrix (F n) r e) (U.pol i).val (U.pol j).val =
  V.lift ((r:ℂ)^2 • readMatrix (G n) r e) (U.pol i).val (U.pol j).val

theorem origin_change (h : U.Compatible V F G)
    (n : ℕ) (hn : n ≠ 0) :
    readMatrix (F n) 0 e = U.change V (readMatrix (G n) 0 e) := by
  ext i j
  rw [←U.lift_at (readMatrix (F n) 0 e) i j,
    ←U.lift_at (U.change V _) i j,U.lift_change]
  let x := (U.pol i).val
  let y := (U.pol j).val
  have a := ((U.continuous_lift (F n) x y).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have b := ((V.continuous_lift (G n) x y).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  refine tendsto_nhds_unique a (b.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have p : 0 < r := hr
  have eq := h n hn r p i j
  rw [←lift_scale,←lift_scale] at eq
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne')) eq).symm

theorem same_residue (h : U.Compatible V F G)
    (n : ℕ) (x y : Q) :
    U.lift (readMatrix (residue F n) 0 e) x y =
      V.lift (readMatrix (residue G n) 0 e) x y :=
  U.tensor_covariant V F G 0 (U.origin_change V F G h) n x y

end Axes

end UV.PairPlane.Diagonal.Screen
