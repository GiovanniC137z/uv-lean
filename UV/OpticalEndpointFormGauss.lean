import UV.OpticalEndpointFormChargeColumn
import UV.OpticalEndpointFormSuperpose

/-! Uniform summability on compact radial intervals gives a positive, measurable Gauss form with locally bounded columns. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [LinearOrder K] [DecidableEq Γ]

structure Width (I:Type) where
  weight:ℝ→I→ℝ
  m:∀ i,Measurable (fun r=>weight r i)
  nn:∀ r i,0≤weight r i
  fin:∀ r,Summable (weight r)
  cap:∀ B:Set ℝ,IsCompact B→B⊆interval→∃ D:ℝ,0≤D ∧ ∀ r∈B,(∑' i,weight r i)≤D

namespace Width
variable (w:Width I) (σ:I→K≃K) (s:K→ℝ)
def term (r:ℝ) (x y:Test K Γ) (i:I):ℂ:=(w.weight r i:ℂ)*⟪density (σ i) s x,density (σ i) s y⟫
def square : Form (Test K Γ):=fun r x y=>∑' i,w.term σ s r x y i

variable (hs:∀ k,|s k|≤1)
include hs

theorem term_bound (r:ℝ) (x y:Test K Γ) (i:I):
    ‖w.term σ s r x y i‖≤w.weight r i*(price y*‖embed _ x‖):=by
  rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w.nn r i)]
  exact mul_le_mul_of_nonneg_left (fixed_column _ _ hs _ _) (w.nn r i)
theorem term_sum (r:ℝ) (x y:Test K Γ):Summable (w.term σ s r x y):=
  ((w.fin r).mul_right _).of_norm_bounded (w.term_bound σ s hs r x y)
theorem square_pair (r:ℝ):Pairing (w.square σ s r (Γ:=Γ)):=by
  refine ⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩
  · unfold square
    rw [Complex.conj_tsum]
    exact tsum_congr fun i=>by rw [term,term,map_mul,Complex.conj_ofReal,inner_conj_symm]
  · unfold square
    rw [←(w.term_sum σ s hs r x z).tsum_add (w.term_sum σ s hs r y z)]
    exact tsum_congr fun i=>by simp only [term,map_add,inner_add_left,mul_add]
  unfold square
  rw [←(w.term_sum σ s hs r x y).tsum_mul_left]
  exact tsum_congr fun i=>by simp only [term,map_smul,inner_smul_left,mul_left_comm (conj c)]

theorem regular [Countable I]:Regular (embed _) (w.square σ s (Γ:=Γ)):=by
  refine ⟨w.square_pair σ s hs,fun x y=>?_,?_,?_⟩
  · apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset I))
      (fun F=>Finset.measurable_sum F (fun i _=>(w.m i).complex_ofReal.mul
        (measurable_const (a:=⟪density (σ i) s x,density (σ i) s y⟫))))
    exact tendsto_pi_nhds.mpr fun r=>(w.term_sum σ s hs r x y).hasSum
  · intro y B h k
    obtain ⟨D,u,b⟩:=w.cap B h k
    refine ⟨D*price y,mul_nonneg u (price_nn _),fun x r hr=>?_⟩
    apply (norm_tsum_le_tsum_norm (w.term_sum σ s hs r x y).norm).trans
    apply ((w.term_sum σ s hs r x y).norm.tsum_le_tsum (w.term_bound σ s hs r x y)
      ((w.fin r).mul_right _)).trans
    rw [(w.fin r).tsum_mul_right,mul_assoc D]
    exact mul_le_mul_of_nonneg_right (b r hr) (mul_nonneg (price_nn _) (norm_nonneg _))
  intro r _ x
  rw [square,Complex.re_tsum (w.term_sum σ s hs r x x)]
  exact tsum_nonneg fun i=>by
    rw [term,Complex.re_ofReal_mul]
    exact mul_nonneg (w.nn _ _) (inner_self_nonneg (𝕜:=ℂ))
end Width

end Band

end UV.WilsonForm
