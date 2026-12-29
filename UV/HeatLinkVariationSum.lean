import UV.HeatLinkVariationLift

/-! Every period translate is summed absolutely. The quadratic remainder survives the sum and the spin kernel bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {hr : 0 < R} {b : Frame}
variable (F B : Connection b) (e : ℝ)

def jet (n : ℕ) (a q : ℝ) (x y : V) (i j : Fin 4) :=
  ∑' w : Net b, term F B e n a q x ((w:V)+(y-x)) i j

theorem jet_zero (t : ℝ) (x y : V) (i j : Fin 4) :
    jet F B e 0 a (e*t) x y i j = entry b (shift F B t).toField 0 a e x y i j :=
  tsum_congr fun _ => term_zero F B e t x _ i j

variable (ha : 0 < a)
include ha

theorem jet_budget (n : ℕ) (q : ℝ) (x y : V) (i j : Fin 4) :
    HasSum (fun w : Net b => term F B e n a q x ((w:V)+(y-x)) i j)
      (jet F B e n a q x y i j) ∧
    ‖jet F B e n a q x y i j‖ ≤ B.M^n * UV.BoundedHop.cost b ha n := by
  obtain ⟨hs,hb⟩ := (uniform_lift_sum b (wider ha)).choose_spec.2 (y-x)
  have g := hs.mul_left (B.M^n * liftCost a n)
  have h (w : Net b) : ‖term F B e n a q x ((w:V)+(y-x)) i j‖ ≤
      B.M^n * liftCost a n * liftSize (2*a) ((w:V)+(y-x)) := by
    rw [term,norm_mul,chordPhase_norm,one_mul]
    exact mark_estimate ha B.hm B.hb ..
  have u := g.of_nonneg_of_le (fun _ => norm_nonneg _) h
  refine ⟨u.of_norm.hasSum,(norm_tsum_le_tsum_norm u).trans ((u.tsum_le_tsum h g).trans ?_)⟩
  rw [tsum_mul_left,UV.BoundedHop.cost,←mul_assoc (B.M^n) (liftCost a n) (liftSum b ha)]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (pow_nonneg B.hm _) (lift_cost_pos a n))

theorem jet_error (n : ℕ) (q h : ℝ) (x y : V) (i j : Fin 4) :
    ‖jet F B e n a (q+h) x y i j - jet F B e n a q x y i j -
      h • jet F B e (n+1) a q x y i j‖ ≤
      (3 * B.M^(n+2) * UV.BoundedHop.cost b ha (n+2)) * ‖h‖^2 := by
  obtain ⟨hs,hb⟩ := (uniform_lift_sum b (wider ha)).choose_spec.2 (y-x)
  have s := ((jet_budget F B e ha n (q+h) x y i j).1.sub
    (jet_budget F B e ha n q x y i j).1).sub
    ((jet_budget F B e ha (n+1) q x y i j).1.const_smul h)
  have z := (hs.mul_left (B.M^(n+2) * liftCost a (n+2))).mul_left (3*‖h‖^2)
  rw [←s.tsum_eq]
  refine (norm_tsum_le_tsum_norm s.summable.norm).trans ((s.summable.norm.tsum_le_tsum
    (fun w : Net b => term_error F B e ha n q h x ((w:V)+(y-x)) i j) z).trans ?_)
  rw [tsum_mul_left,tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (pow_nonneg B.hm (n+2)) (lift_cost_pos a (n+2))))
    (show 0 ≤ 3*‖h‖^2 by positivity)).trans_eq
  unfold UV.BoundedHop.cost liftSum
  ring


end UV.HeatBulk.Variation
