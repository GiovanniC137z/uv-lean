import UV.RelativisticFlightEven

/-! Recombination of a complex Fourier mark without averaging its phase away. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {A:Type} [MeasurableSpace A] [Zero A]
variable (ρ:ℕ→Measure A) [∀ s,IsFiniteMeasure (ρ s)]
variable {f:A→A} {g:A→ℝ}
open Finset
variable {C d:ℝ}

def pairPrice (n:ℕ) (d C:ℝ):=(2:ℝ)^(2*n)*(price n d C+price n d C)
theorem pair_cost (n:ℕ) (d C:ℝ) (cp:0≤C):
    pairPrice n d C=(2*d)^(2*n)*((2*n).factorial:ℝ)*(4*C) ∧ 0≤price n d C:=by
  unfold pairPrice price
  constructor
  · rw [mul_pow];ring
  rw [pow_mul]
  positivity

theorem combine {W:Type} [MeasurableSpace W] {P:Measure W} {u:W→ℂ}
    (m:Measurable u) (l:ℕ) {B:ℝ} (p:0≤B)
    (r:(∫⁻ w,ENNReal.ofReal (|(u w).re|^l) ∂P)≤ENNReal.ofReal B)
    (i:(∫⁻ w,ENNReal.ofReal (|(u w).im|^l) ∂P)≤ENNReal.ofReal B):
    (∫⁻ w,ENNReal.ofReal (‖u w‖^l) ∂P)≤ENNReal.ofReal (2^l*(B+B)):=by
  have rm:Measurable (fun w=>ENNReal.ofReal (|(u w).re|^l)):=by fun_prop
  have im:Measurable (fun w=>ENNReal.ofReal (|(u w).im|^l)):=by fun_prop
  refine le_trans (lintegral_mono fun w=>ENNReal.ofReal_le_ofReal (split_power (u w) l)) ?_
  simp_rw [ENNReal.ofReal_mul (pow_nonneg (show (0:ℝ)≤2 from by norm_num) _),
    ENNReal.ofReal_add (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _)]
  rw [lintegral_const_mul _ (rm.add im),lintegral_add_left rm,ENNReal.ofReal_add p p]
  exact mul_le_mul_of_nonneg_left (add_le_add r i) bot_le

theorem batch_complex {v:Slot→Stream A→ℂ}
    (mp:∀ s,MeasurePreserving f (ρ s) (ρ s)) (z:f 0=0)
    (m:∀ i,Measurable (v i)) (h:OddAt (swapAt f) v) (d1:1≤d)
    (a:∀ j w,‖v j w‖≤d) (b:∀ j w,‖v j w‖^2≤g (mark j w))
    (gm:Measurable g) (gp:∀ x,0≤g x) (gi:∀ s,Integrable g (ρ s))
    (cp:0≤C) (cd:C≤d^2) (D:Finset ℕ) (B:(∑ s∈D,∫ x,g x ∂ρ s)≤C)
    {n:ℕ} (hn:0<n):
    (∫⁻ w,ENNReal.ofReal (‖batch v D w‖^(2*n)) ∂process ρ)≤ENNReal.ofReal (pairPrice n d C):=by
  have bound (L:ℂ→L[ℝ] ℝ) (l:∀ u:ℂ,|L u|≤‖u‖):
      (∫⁻ w,ENNReal.ofReal (|L (batch v D w)|^(2*n)) ∂process ρ)≤ENNReal.ofReal (price n d C):=by
    let u:=fun j w=>L (v j w)
    have om:OddAt (swapAt f) u:=by
      intro i j w
      unfold u
      rw [h i j w];split
      · exact map_neg _ _
      rfl
    have e (w):L (batch v D w)=batch u D w:=by simp only [batch,segment,u,map_sum]
    simp_rw [e]
    refine batch_even ρ mp z (fun i=>L.continuous.measurable.comp (m i)) om d1
      (fun i w=>(l _).trans (a i w)) ?_ gm gp gi cp cd D B hn
    intro i w
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (l _) 2).trans (b i w)
  exact combine (u:=batch v D) (Finset.measurable_sum _ fun s _=>segment_m m s) _
    (pair_cost n d C cp).2 (bound Complex.reCLM Complex.abs_re_le_norm)
    (bound Complex.imCLM Complex.abs_im_le_norm)


end UV.Flight
