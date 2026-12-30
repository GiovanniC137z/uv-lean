import UV.PairPlaneMixedMatrix
import UV.PairPlaneMixedLeibniz

/-! Equality to the fixed-time Dirac heat kernel before any estimates or momentum conservation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

theorem row_exp (a : Axes n) (v : Word j n) (z : Split j) (t : ℝ)
    (u : Times j) (x : Row j) :
    row (profile v z) (axes a v) t u x =
      (∏ i, ⟪(axis a (v i)).val,x i.castSucc⟫ ^ orb (v i) (z i)) *
        exp (-(∑ i, gaps t u i * ‖x i‖^2)) := by
  unfold row atom
  rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib,
    Fin.prod_univ_castSucc]
  simp [axes,degree,profile]

def closed (a : Axes n) (q : Wave n) (v : Word j n) (t : ℝ)
    (u : Times j) (k : Momentum) :=
  Diagonal.trace (UV.ChargedWord.kernel a q v (gaps t u) 1 k)

theorem closed_split (a : Axes n) (q : Wave n) (v : Word j n) (t : ℝ)
    (u : Times j) (k : Momentum) :
    closed a q v t u k =
    ∑ z : Split j, spinTrace a q v z *
      (row (profile v z) (axes a v) t u (fun l => k + route q v l) : ℂ) := by
  unfold closed UV.ChargedWord.kernel spin
  simp_rw [symbol_split]
  rw [matrix_sum,Finset.smul_sum,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [matrix_smul,map_smul,map_smul,row_exp,Complex.ofReal_mul,Complex.ofReal_prod,
    smul_eq_mul,smul_eq_mul,neg_one_mul]
  unfold spinTrace spinProduct
  ring

theorem selected (a : Axes n) (q : Wave n) (t : ℝ) (u : Times j) (k : Momentum) :
    MvPolynomial.coeff (order n) (series a q 1 (gaps t u) k (fun _ => 1)) =
    ∑ v : Word j n, if multilinear v then closed a q v t u k else 0 := by
  rw [series,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro v _
  have he : UV.ChargedWord.degree ((List.ofFn v).flatMap legs) = order n ↔ multilinear v := by
    rw [order,UV.ChargedWord.degree,UV.ChargedWord.degree,Multiset.toFinsupp.injective.eq_iff,
      Multiset.coe_eq_coe]
    rfl
  simp only [MvPolynomial.coeff_monomial,he,Matrix.mul_one]
  rfl

end UV.PairPlane.Rooted
