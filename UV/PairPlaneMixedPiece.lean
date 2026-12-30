import UV.PairPlaneMixedAlternating
import UV.PairPlaneMixedJoint

/-! A single interpolation cube serves every summand. Each direction retains its own switched source label. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def offset (q : Wave n) (v : Word j n) (z : Split j) (θ : Times n) : Row j :=
  affine (base q v z) (dir q v z) (fun i => θ (proj v z i))

theorem offset_continuous (q : Wave n) (v : Word j n) (z : Split j) :
    Continuous (offset q v z) := by
  unfold offset affine
  fun_prop

def piece (a : Axes n) (q : Wave n) (v : Word j n) (z : Split j)
    (t : ℝ) (θ : Times n) (u : Times j) (k : Momentum) :=
  spinTrace a q v z *
    (markedRow (profile v z) (axes a v) (offset q v z θ) (dir q v z) t u k : ℂ)

theorem piece_continuous (a : Axes n) (q : Wave n) (v : Word j n) (z : Split j) :
    Continuous (fun x : ℝ × Times n × Times j × Momentum =>
      piece a q v z x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have ho := offset_continuous q v z
  have hp : Continuous (fun x : ℝ × Times n × Times j × Momentum =>
      ((x.1,x.2.2.1),(x.2.2.2,offset q v z x.2.1))) := by fun_prop
  have h := (marked_joint (profile v z) (axes a v) (dir q v z)).comp hp
  simp only [Function.comp_def] at h
  exact continuous_const.mul (Complex.continuous_ofReal.comp h)

theorem piece_integral (a : Axes n) (q : Wave n) {v : Word j n} (hv : multilinear v)
    (z : Split j) (t : ℝ) (u : Times j) (k : Momentum) :
    (∫ θ, piece a q v z t θ u k ∂cube (Fin n)) =
      ∑ y : Split n, (parity y : ℂ) * (spinTrace a (toggle q y) v z *
        (row (profile v z) (axes a v) t u
          (fun l => k + route (toggle q y) v l) : ℂ)) := by
  rw [alternating a q hv,← difference_global (row_smooth _ _ _ _) _ _ (proj_injective hv z)]
  unfold piece
  rw [integral_const_mul, integral_complex_ofReal]
  congr 2
  apply integral_congr_ae
  filter_upwards with θ
  have hp : (fun l => k + offset q v z θ l) =
      affine (starting q v z k) (dir q v z) (fun i => θ (proj v z i)) := by
    ext1 l
    simp only [offset,affine,starting,Pi.add_apply,add_assoc]
  unfold markedRow mixed
  rw [hp]

end UV.PairPlane.Rooted
