import UV.OpticalEndpointFormOccupied

/-! Second quantization of the signed Fourier translation. Only the input occupations restrict the sum. Translated modes have no cutoff. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]

variable (σ:K≃K) (s:K→ℝ)

def jump (i:K) (x:Test K Γ):Fock K Γ:=
  (s i:ℂ) • creator (σ i) (annihilator i (embed _ x))

theorem jump_sum (x:Test K Γ):Summable (fun i=>jump σ s i x):=by
  apply summable_of_ne_finset_zero (s:=active x)
  intro i h
  simp only [jump,idle x h,map_zero,smul_zero]

def density :Test K Γ→ₗ[ℂ] Fock K Γ where
  toFun x:=∑' i,jump σ s i x
  map_add' x y:=by
    rw [←(jump_sum σ s x).tsum_add (jump_sum σ s y)]
    exact tsum_congr fun i=>by simp only [jump,map_add,smul_add]
  map_smul' c x:=by
    rw [RingHom.id_apply,←(jump_sum σ s x).tsum_const_smul]
    exact tsum_congr fun i=>by simp only [jump,map_smul,smul_comm c]

theorem density_sum (x:Test K Γ):density σ s x=∑ i∈active x,jump σ s i x:=by
  apply tsum_eq_sum
  intro i h
  simp only [jump,idle x h,map_zero,smul_zero]

theorem jump_bound (hs:∀ i,|s i|≤1) (i:K) (x:Test K Γ):
    ‖jump σ s i x‖≤‖embed _ x‖:=by
  rw [jump,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hs i)).trans
    ((cre_bound _ _).trans (ann_bound _ _))

theorem density_bound (hs:∀ i,|s i|≤1) (x:Test K Γ):
    ‖density σ s x‖≤(active x).card*‖embed _ x‖:=by
  rw [density_sum]
  apply (norm_sum_le ..).trans
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=active x) (fun i _=>jump_bound σ s hs i x)

theorem outside (y:Test K Γ) {i:K}
    (hi:i∉active y ∪ (active y).image σ.symm):
    annihilator (σ i) (density σ s y)=0:=by
  rw [density_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [jump,map_smul]
  have a:σ i∉active y:=fun b=>hi (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨σ i,b,σ.symm_apply_apply _⟩))
  have n:σ j≠σ i:=fun e=>hi (Finset.mem_union_left _ ((σ.injective e) ▸ hj))
  rw [cre_swap (ann_swap (idle y a)) n,smul_zero]

end Band

end UV.WilsonForm
