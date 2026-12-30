import UV.PairPlaneMixedPiece
import UV.PairPlaneMixedKernel

/-! The cube integral recovers the root-subtracted square-free coefficient of the genuine ordered Duhamel evolution. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def insertion (a : Axes n) (q : Wave n) (v : Word j n)
    (t : ℝ) (θ : Times n) (u : Times j) (k : Momentum) :=
  if multilinear v then ∑ z : Split j, piece a q v z t θ u k else 0

def vertex (a : Axes n) (q : Wave n)
    (t : ℝ) (θ : Times n) (u : Times j) (k : Momentum) :=
  ∑ v : Word j n, insertion a q v t θ u k

theorem insertion_continuous (a : Axes n) (q : Wave n) (v : Word j n) :
    Continuous (fun x : ℝ × Times n × Times j × Momentum =>
      insertion a q v x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  by_cases h : multilinear v
  · simp only [insertion,if_pos h]
    exact continuous_finset_sum _ fun z _ => piece_continuous a q v z
  · simp only [insertion,if_neg h]
    exact continuous_const

theorem insertion_integral (a : Axes n) (q : Wave n) (v : Word j n)
    (t : ℝ) (u : Times j) (k : Momentum) :
    (∫ θ, insertion a q v t θ u k ∂cube (Fin n)) =
      ∑ y : Split n, (parity y : ℂ) *
        (if multilinear v then closed a (toggle q y) v t u k else 0) := by
  by_cases hv : multilinear v
  · simp only [insertion,if_pos hv]
    have h (z : Split j) : Integrable (fun θ => piece a q v z t θ u k) (cube (Fin n)) := by
      have hh := (piece_continuous a q v z).comp
        (show Continuous (fun θ : Times n => (t,θ,u,k)) by fun_prop)
      simp only [Function.comp_def] at hh
      exact cube_integrable hh
    rw [integral_finset_sum _ (fun z _ => h z)]
    simp_rw [piece_integral a q hv,closed_split,Finset.mul_sum]
    exact Finset.sum_comm
  · simp [insertion,hv]

theorem vertex_integral (a : Axes n) (q : Wave n) (t : ℝ) (u : Times j) (k : Momentum) :
    (∫ θ, vertex a q t θ u k ∂cube (Fin n)) =
      ∑ y : Split n, (parity y : ℂ) *
        MvPolynomial.coeff (order n) (series a (toggle q y) 1 (gaps t u) k (fun _ => 1)) := by
  have h (v : Word j n) : Integrable (fun θ => insertion a q v t θ u k) (cube (Fin n)) := by
      have hh := (insertion_continuous a q v).comp
        (show Continuous (fun θ : Times n => (t,θ,u,k)) by fun_prop)
      simp only [Function.comp_def] at hh
      exact cube_integrable hh
  unfold vertex
  rw [integral_finset_sum _ (fun v _ => h v)]
  simp_rw [insertion_integral,selected,Finset.mul_sum]
  exact Finset.sum_comm

end UV.PairPlane.Rooted
