import UV.HeatLinkContactKernel
import UV.HeatLinkContactDirections

/-! All mixed derivatives exist in both operator and Hilbert–Schmidt norm. The differentiated kernel keeps every winding and every labelled contact. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {σ : ℝ} (hs : 0<σ) (e : ℝ)
variable (S : List (Connection b)) (F B : Connection b)

def op (S : List (Connection b)) (F : Connection b) :=
  SlabKernel.operator (spinVolume b) (K hs e S F)

theorem op_next :
    diff (op hs e S) B = op hs e (B::S) ∧ Along (op hs e S) B := by
  apply identifies
  intro F t
  exact differentiate (SlabKernel.operator (spinVolume b)) _ (operator_bound (spinVolume b))
    (op_difference (spinVolume b)) (fun q => K hs e S (shift F B q)) (K hs e (B::S) (shift F B t))
    t _ (mul_nonneg (mul_nonneg (by norm_num) (scale_nn _ _)) (cost_nonneg b hs _))
    (error hs e S F B t)

variable {I : Type} [Countable I] (d : HilbertBasis I ℂ (SpinSpace b))

def matrix (S : List (Connection b)) (F : Connection b) :=
  table (spinVolume b) d (K hs e S F)

theorem matrix_next :
    diff (matrix hs e d S) B = matrix hs e d (B::S) ∧ Along (matrix hs e d S) B := by
  apply identifies
  intro F t
  exact differentiate (table (spinVolume b) d) _ (fun J => table_bound (spinVolume b) d J)
    (table_difference (spinVolume b) d) (fun q => K hs e S (shift F B q))
    (K hs e (B::S) (shift F B t)) t _
    (mul_nonneg (mul_nonneg (by norm_num) (scale_nn _ _)) (cost_nonneg b hs _))
    (error hs e S F B t)

theorem actual (F : Connection b) :
    op hs e [] F = fullHop b hs e F.ha := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [SlabKernel.operator_coe (spinVolume b) (K hs e [] F) f,
    SlabKernel.operator_coe (spinVolume b) (fullKernel b hs e F.ha) f] with x hx hy
  rw [op,hx,fullHop,hy]
  apply integral_congr_ae
  filter_upwards with y
  change cell σ e [] F x y * f y = endpointSpin b σ e F.A x.1 y.1 (x.2,y.2) * f y
  simp only [entry_sum b hs,cell,lift,factor,List.map_nil,List.prod_nil,one_mul]

theorem op_mixed (T : List (Connection b)) :
    mixed (op hs e S) T = op hs e (T.reverse ++ S) := by
  induction T generalizing S with
  | nil => rfl
  | cons A T h => rw [mixed_cons,(op_next hs e S A).1,h,List.reverse_cons,
      List.append_assoc,List.singleton_append]

theorem matrix_mixed (T : List (Connection b)) :
    mixed (matrix hs e d S) T = matrix hs e d (T.reverse ++ S) := by
  induction T generalizing S with
  | nil => rfl
  | cons A T h => rw [mixed_cons,(matrix_next hs e S A d).1,h,List.reverse_cons,
      List.append_assoc,List.singleton_append]

omit [Countable I] in
theorem agreement (i j : I) :
    matrixEntry (matrix hs e d S F) i j = inner ℂ (d i) (op hs e S F (d j)) := rfl


end UV.SlabPhoton.Contact
