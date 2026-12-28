import UV.MagneticRatePhysical
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The preparation is an arbitrary nonzero positive nuclear operator
on the actual normal space. The diagonal is used only after extracting
the operator coefficient. Commutation of the state with the heat or
with the diffusion rate is never assumed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ThermalPair.Duhamel (NuclearCost)
variable {J : Type*} {C : ℝ} {ρ : NOp}

def weight (ρ : NOp) (i : ModeIndex) := (entry ρ i).re

theorem weight_sum (hρ : NuclearCost J ρ C) : Summable (weight ρ) :=
  (Complex.reCLM.hasSum (hρ.diagonal modes).1.of_norm.hasSum).summable

theorem weight_nn (hp : ρ.IsPositive) (i : ModeIndex) : 0≤weight ρ i :=
  hp.re_inner_nonneg_right _

theorem weight_real (hp : ρ.IsPositive) (i : ModeIndex) : (weight ρ i : ℂ)=entry ρ i := by
  unfold weight
  apply Complex.conj_eq_iff_re.mp
  rw [entry,inner_conj_symm,hp.inner_left_eq_inner_right]

theorem null_vector (hp : ρ.IsPositive) (v : ModeSpace) (h : (⟪v,ρ v⟫_ℂ).re=0) :
    ρ v=0 := by
  by_contra hv
  have h0 := norm_pos_iff.mpr hv
  have he : ⟪v,ρ (ρ v)⟫_ℂ=⟪ρ v,ρ v⟫_ℂ :=
    (hp.toLinearMap.isSymmetric v (ρ v)).symm
  let a := (⟪ρ v,ρ (ρ v)⟫_ℂ).re
  let t := -(a+1)/(2*‖ρ v‖^2)
  have ht : a+2*t*‖ρ v‖^2= -1 := by
    unfold t
    field_simp
    ring
  have hx : 0≤(⟪ρ v+t • v,ρ (ρ v+t • v)⟫_ℂ).re :=
    hp.re_inner_nonneg_right _
  rw [map_add,ρ.map_smul_of_tower] at hx
  simp only [inner_add_left,inner_add_right,
    ←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hx
  have hs : (⟪ρ v,ρ v⟫_ℂ).re=‖ρ v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) (ρ v)
  simp only [he,Complex.add_re,Complex.re_ofReal_mul,hs,h] at hx
  dsimp only [a] at ht
  linarith

theorem weight_nonzero (hp : ρ.IsPositive) (hn : ρ≠0) : ∃ i,0<weight ρ i := by
  by_contra! hz
  have h (i : ModeIndex) : ρ (modes i)=0 :=
    null_vector hp _ (le_antisymm (hz i) (weight_nn hp i))
  apply hn
  apply ContinuousLinearMap.ext
  intro x
  have he := ρ.hasSum (modes.hasSum_repr x)
  simp only [map_smul,h,smul_zero] at he
  exact he.unique hasSum_zero

theorem state_cost (hρ : NuclearCost J ρ C) (A : NOp) :
    dominates (ρ*A) (‖(1:NOp)‖*C*‖A‖) := by
  have h := (hρ.sandwich 1 A).diagonal modes
  rwa [one_mul] at h

def pairLinear (hρ : NuclearCost J ρ C) : NOp →ₗ[ℂ] ℂ where
  toFun A := tr (ρ*A)
  map_add' A B := by
    rw [mul_add,tr,tr,tr,←Summable.tsum_add
      (f:=entry (ρ*A)) (g:=entry (ρ*B))
      (state_cost hρ A).1.of_norm (state_cost hρ B).1.of_norm]
    apply tsum_congr
    intro i
    simp only [entry,ContinuousLinearMap.add_apply,inner_add_right]
  map_smul' c A := by
    rw [RingHom.id_apply,tr,tr,smul_eq_mul,←tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
      map_smul,inner_smul_right]

def pairOp (hρ : NuclearCost J ρ C) : NOp →L[ℂ] ℂ :=
  (pairLinear hρ).mkContinuous (‖(1:NOp)‖*C) (fun A => (state_cost hρ A).trace_le)

theorem state_real_heat (hp : ρ.IsPositive) {t : ℝ} (ht : 0<t) :
    tr (ρ*normalModeHeat t)=(prepared (weight ρ) modes (normalModeHeat t):ℂ) := by
  rw [tr,prepared,Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  have h1 : ⟪modes i,modes i⟫_ℂ=1 := by
    rw [inner_self_eq_norm_sq_to_K,modes.orthonormal.norm_eq_one]
    simp
  rw [Complex.ofReal_mul,weight_real hp,entry,entry,ContinuousLinearMap.mul_apply,
    heat_on_mode ht,map_smul,inner_smul_right,inner_smul_right,h1,mul_one,Complex.ofReal_re,
    mul_comm]

theorem state_trace (hp : ρ.IsPositive) :
    tr ρ=((∑' i,weight ρ i : ℝ):ℂ) := by
  rw [tr,Complex.ofReal_tsum]
  exact tsum_congr fun i => (weight_real hp i).symm

end UV.HorizontalField
