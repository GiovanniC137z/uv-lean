import UV.ZeroKuboDistanceBudget
import UV.ZeroKuboWound

/-! Apply the diagonal gauge cancellation to the very same quadrature as the physical determinant. The single scalar shift controls the entire second difference. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open FiniteHop
open scoped ComplexConjugate
variable {R a m ε U : ℝ} {hr : 0<R} {F B G H : Connection (frame hr)}
    {I : Type} (P : Partition (frame hr) ε I)
    (hb : Spaced (frame hr)) (ha : 0<a) (hm : 0<m)
    (hp : ∀ p,G.A p=F.A p+B.A p) (hn : ∀ p,H.A p=F.A p-B.A p)
    (e : ℝ)
include hb ha hp hn

theorem model_anchor (y : V) (o : I × Fin 4) :
    Anchored (chooseRates a hm) (mesh P) (model P y e F.A a m)
      (model P y e G.A a m) (model P y e H.A a m) (fees P B a m e o y) := by
  let p (i : I × Fin 4) := pivot R e B.A (P.pt o.1) (P.pt i.1) y
  have hg : pureGauge p := by
    intro i
    simp [p,pivot,angle]
  let plus := twist p (model P y e G.A a m)-model P y e F.A a m
  let minus := twist (-p) (model P y e H.A a m)-model P y e F.A a m
  let K := bare (chooseRates a hm) (mesh P)
  let Q := fees P B a m e o y
  have h (i j) : ‖plus i j‖^2≤K i j*Q i j ∧ ‖minus i j‖^2≤K i j*Q i j ∧
      ‖plus i j+minus i j‖≤Q i j := by
    have hd : 0≤toll B e (P.pt o.1) (P.pt i.1) (P.pt j.1) a y :=
      tsum_nonneg (fun _ => price_nn ..)
    have hg := scale_estimate (factor_pos P hm i j) hd (weighted_lifts P ha hm hb i j)
      (wound_estimate hb ha hp hn e (P.pt o.1) (P.pt i.1) (P.pt j.1) y i.2 j.2)
    simp only [plus,minus,Matrix.sub_apply,twist_apply,Pi.neg_apply,
      model_entry P y e G,model_entry P y e H,model_entry P y e F]
    simpa only [K,Q,fees,Matrix.of_apply,sample,p,mul_sub,mul_left_comm (factor P m i j:ℂ)]
      using hg
  exact ⟨p,hg,fun i j => (h i j).1,fun i j => (h i j).2.1,fun i j => (h i j).2.2⟩

theorem selected [Fintype I] [DecidableEq I] (he : ε≤1) (hB : Controlled B U) :
    ∃ y, |radial (model P y e G.A a m) 1+radial (model P y e H.A a m) 1 -
      2*radial (model P y e F.A a m) 1| ≤
      4*rate (chooseRates a hm)*(budgetConstant a hm*e^2*U) := by
  exact shift_estimate (D:=chooseRates a hm) (cell_ne (frame hr))
    (mesh_row P (show (0:ℝ)<1 by norm_num) he) (mesh_row P (half_pos (chooseRates a hm).s0) he)
    (mesh_total P) (mark_budget P hm e ha hb hB)
    (fun y => ⟨sized P y ha e hm F hb,sized P y ha e hm G hb,
      sized P y ha e hm H hb,model_anchor P hb ha hm hp hn e y⟩)

end UV.SlabPhoton.Periodic
