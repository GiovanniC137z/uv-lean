import UV.ZeroKuboPositions
import UV.ZeroKuboImages
import UV.ZeroKuboBackground

/-! All matrix envelopes and exponents depend on the width and mass alone. The Wilson phase has norm one at every real charge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Cells FiniteHop
open scoped ComplexConjugate
variable {I : Type} {b : Frame} {ε a m : ℝ} (P : Partition b ε I)
    (y : V) (ha : 0<a) (e : ℝ) (hm : 0<m) (F : Connection b)
def chooseRates (a : ℝ) (hm : 0<m) : Rates := by
  let t := pixels a/m
  let K := 4*spreadCost 1
  have ht : 0≤t := div_nonneg (pixels_nonneg _) hm.le
  have hk : 0≤K := mul_nonneg (by norm_num) (spreadCost_nn _)
  have h := exists_rate ht hk
  exact ⟨t,K,scaleRate t K,4*spreadCost (scaleRate t K/2),ht,hk,h.1,h.2.1,h.2.2,
    mul_nonneg (by norm_num) (spreadCost_nn _)⟩

def factor (m : ℝ) (i j : I × Fin 4) := (mesh P).r i*(mesh P).r j/m
include hm in
theorem factor_pos (i j : I × Fin 4) : 0≤factor P m i j :=
  div_nonneg (mul_nonneg ((mesh P).r0 _) ((mesh P).r0 _)) hm.le

theorem model_entry (m : ℝ) (i j : I × Fin 4) :
    model P y e F.A a m i j = (factor P m i j:ℂ)* endpointSpin b a e F.A
      (sample P y i.1) (sample P y j.1) (i.2,j.2) := by
  simp only [model,weightedData,data,Matrix.of_apply,factor,Complex.ofReal_div,
    Complex.ofReal_mul,div_eq_mul_inv]

include ha
theorem weighted_lifts (hb : Spaced b) (i j : I × Fin 4) :
    factor P m i j * (∑' w : Net b,liftSize a (path (P.pt i.1) (P.pt j.1) w)) ≤
      bare (chooseRates a hm) (mesh P) i j := by
  apply (mul_le_mul_of_nonneg_left (folded hb ha _ _) (factor_pos P hm i j)).trans_eq
  change _ = pixels a / m * ((mesh P).r i*(mesh P).r j*Real.exp (-3*sep b (P.pt i.1) (P.pt j.1)))
  unfold factor
  ring

theorem sized (hb : Spaced b) :
    Sized (chooseRates a hm) (mesh P) (model P y e F.A a m) := by
  constructor
  · intro i j
    rw [model_entry P y e F,model_entry P y e F,map_mul,Complex.conj_ofReal,
      endpoint_skew F.periodic ha,factor,factor,mul_comm ((mesh P).r j),mul_neg]
  intro i j
  rw [model_entry P y e F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_pos P hm i j)]
  apply le_trans _ (weighted_lifts P ha hm hb i j)
  apply mul_le_mul_of_nonneg_left _ (factor_pos P hm i j)
  rw [entry_sum b ha,sample,sample,add_sub_add_right_eq_sub]
  have hh := lift_sum b ha (P.pt j.1-P.pt i.1)
  have hs := hh.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun w : Net b => lift_entry_le ha e F.A (P.pt i.1+y) (path (P.pt i.1) (P.pt j.1) w) i.2 j.2)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun _ => lift_entry_le ha ..) hh)

end UV.SlabPhoton.Periodic
