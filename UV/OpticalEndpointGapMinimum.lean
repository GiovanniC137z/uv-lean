import UV.OpticalEndpointGapChaining

/-! The inverse radius is evaluated at the true minimum over the closed slab. If the oscillation constant is small compared to that inverse, one complete cell remains near the tip. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

variable {T:ℝ}

def least (p:RadialHistory T) := sInf (p.val '' Icc (0:ℝ) T)
def peak (p:RadialHistory T) := (least p)⁻¹

theorem least_c : Continuous (least (T:=T)) := by
  apply isCompact_Icc.continuous_sInf (f:=fun p:RadialHistory T=>p.val)
  exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem peak_m : Measurable (peak (T:=T)) := least_c.measurable.inv

theorem least_attained (ht:0<T) (p:RadialHistory T) :
    ∃ t∈Icc (0:ℝ) T,least p=p.val t ∧ ∀ s∈Icc (0:ℝ) T,p.val t≤p.val s :=
  isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr ht.le) p.val.continuous.continuousOn

theorem least_pos (ht:0<T) (p:RadialHistory T) : 0<least p := by
  obtain ⟨t,h,e,_⟩:=least_attained ht p
  exact (p.property _ h).trans_eq e.symm
theorem peak_pos (ht:0<T) (p:RadialHistory T) : 0<peak p := inv_pos.mpr (least_pos ht p)

theorem peak_controls (ht:0<T) (p:RadialHistory T) {t:ℝ} (hs:t∈Icc (0:ℝ) T) :
    (p.val t)⁻¹ ≤ peak p := by
  obtain ⟨_,_,e,u⟩:=least_attained ht p
  exact (inv_le_inv₀ (p.property _ hs) (least_pos ht p)).mpr (e.trans_le (u _ hs))

def widthScale := (1-shrink)/2
theorem widthScale_pos : 0<widthScale := half_pos (sub_pos.mpr shrink_lt)
theorem widthScale_lt : widthScale<1 := by unfold widthScale;linarith [shrink_pos]

theorem choose_scale {x:ℝ} (a:0<x) (b:x≤1) :
    ∃ n:ℕ,shrink*(widthScale*x^2)≤shrink^n ∧ shrink^n≤widthScale*x^2 := by
  have v:=widthScale_pos
  have s:=tendsto_pow_atTop_nhds_zero_of_lt_one shrink_pos.le shrink_lt
  have e:∃ n:ℕ,shrink^n≤widthScale*x^2 :=
    (s.eventually (ge_mem_nhds (show 0<widthScale*x^2 by positivity))).exists
  classical
  refine ⟨Nat.find e,?_,Nat.find_spec e⟩
  cases h:Nat.find e with
  | zero =>
    rw [pow_zero]
    exact mul_le_one₀ shrink_lt.le (by positivity) (mul_le_one₀ widthScale_lt.le
      (sq_nonneg _) (pow_le_one₀ a.le b))
  | succ n =>
    have u:=Nat.find_min e (show n<Nat.find e by omega)
    rw [pow_succ shrink n,mul_comm shrink]
    exact mul_le_mul_of_nonneg_right (not_le.mp u).le shrink_pos.le

theorem tip_cell (ht:0<T) (p:RadialHistory T) (hp:envelope p≠⊤)
    (b:least p≤1) (h:rough p≤peak p) :
    ∃ n k:ℕ,k<2^n ∧ shrink*(widthScale*least p^2)≤shrink^n ∧
      ∀ s∈Icc (grid T n k) (grid T n (k+1)),p.val s≤2*least p := by
  obtain ⟨t,m,e,_⟩:=least_attained ht p
  have a:=least_pos ht p
  obtain ⟨n,l,u⟩:=choose_scale a b
  obtain ⟨k,hk,htk⟩:=grid_cover m n
  refine ⟨n,k,hk,l,fun s hs=>?_⟩
  have f:=le_trans (le_abs_self _) (cell_modulus hp hk hs)
  have g:=(abs_le.mp (cell_modulus hp hk htk)).1
  have w:2*(chain p*shrink^n) ≤ least p := by
    have r:=shrink_pos
    have o:=sub_pos.mpr shrink_lt
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (div_le_div_of_nonneg_right h o.le) u (by positivity)
      (by unfold peak;positivity)) zero_le_two).trans_eq ?_
    unfold widthScale peak
    field_simp
  linarith

end Gap

end UV.OpticalMoment
