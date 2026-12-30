import UV.PairPlaneMixedSlot

/-! Multinomial expansion for the full row derivative, including hits to the orbital numerators. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def row (e : Fin j → ℕ) (a : Pol j) (t : ℝ) (u : Times j) (x : Row j) :=
  ∏ i, atom (degree e i) (a i) (gaps t u i) (x i)

theorem row_smooth (e : Fin j → ℕ) (a : Pol j) (t : ℝ) (u : Times j) :
    ContDiff ℝ ∞ (row e a t u) := by
  unfold row
  apply contDiff_prod
  intro i _
  exact (atom_smooth (degree e i) (a i) (gaps t u i)).comp (coord i).contDiff

def leibnizPrice (j d : ℕ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin (j+1))).sym d,
    ((p : Multiset (Fin (j+1))).multinomial:ℝ) * ∏ i, C ((p : Multiset (Fin (j+1))).count i)

theorem leibnizPrice_nn (j d : ℕ) : 0 ≤ leibnizPrice j d := by
  unfold leibnizPrice
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun _ _ => C_nn _)

theorem row_bound (e : Fin j → ℕ) (he : ∀ i, e i ≤ 1)
    (a : Pol j) {t : ℝ} {u : Times j} (hu : u ∈ simplex j t) (x : Row j) (d : ℕ) :
    ‖iteratedFDeriv ℝ d (row e a t u) x‖ ≤ leibnizPrice j d * (√t)^d * weight e u *
      exp (-(∑ i,gaps t u i * ‖x i‖^2)/2) := by
  have hsum : ∑ i, gaps t u i = t := by rw [Fin.sum_univ_castSucc]; simp [gaps]
  have hp := (longest_gap hu).1
  have hd (i) : degree e i ≤ 1 := by
    induction i using Fin.lastCases with
    | last => simp [degree]
    | cast k => simpa [degree] using he k
  have hvt (i) : gaps t u i ≤ t :=
    (Finset.single_le_sum (f:=gaps t u) (fun l _ => (hp l).le) (Finset.mem_univ i)).trans_eq hsum
  let f := fun i => atom (degree e i) (a i) (gaps t u i) ∘ coord i
  have hs (i) (_ : i ∈ Finset.univ) : ContDiff ℝ ∞ (f i) :=
    (atom_smooth _ _ _).comp (coord i).contDiff
  apply (norm_iteratedFDeriv_prod_le (x:=x) (n:=d) hs (by exact_mod_cast le_top)).trans
  unfold leibnizPrice
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  have hcount : (∑ i, (p : Multiset (Fin (j+1))).count i) = d :=
    (Multiset.sum_count_eq_card (fun i _ => Finset.mem_univ i)).trans Sym.card_coe
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => norm_nonneg _)
    (fun i _ => atom_bound (a i) (hd i) (hp i) (hvt i) i x
      ((p : Multiset (Fin (j+1))).count i))) (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,hcount,←Real.exp_sum,←Finset.sum_div,Finset.sum_neg_distrib]
  have heq : (∏ i, √(gaps t u i)^(degree e i)) = ∏ i, √(u i)^(e i) := by
    rw [Fin.prod_univ_castSucc]
    simp [gaps,degree]
  rw [heq,div_eq_mul_inv]
  unfold weight
  ring

end UV.PairPlane.Rooted
