import UV.RelativisticFlightScaled

/-! Uniform even moments in any finite set of bins. Each estimate retains the smallness of the integrated squared majorant. -/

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

def price (n:ℕ) (d C:ℝ):=d^(2*n)*(((2*n).factorial:ℝ)*(2*C))

theorem batch_even {v:Slot→Stream A→ℝ}
    (mp:∀ s,MeasurePreserving f (ρ s) (ρ s)) (z:f 0=0)
    (m:∀ i,Measurable (v i)) (h:OddAt (swapAt f) v) (d1:1≤d)
    (a:∀ j w,|v j w|≤d) (b:∀ j w,(v j w)^2≤g (mark j w))
    (gm:Measurable g) (gp:∀ x,0≤g x) (gi:∀ s,Integrable g (ρ s))
    (cp:0≤C) (cd:C≤d^2) (D:Finset ℕ) (B:(∑ s∈D,∫ x,g x ∂ρ s)≤C)
    {n:ℕ} (hn:0<n):
    (∫⁻ w,ENNReal.ofReal (|batch v D w|^(2*n)) ∂process ρ)≤ENNReal.ofReal (price n d C):=by
  have dp:0<d:=by linarith
  have t:=batch_scaled ρ mp z m h d1 a b gm gp gi cp cd D B
  have sm:Measurable (fun w=>batch v D w/d):=
    (Finset.measurable_sum D fun s _=>segment_m m s).div_const _
  have a1:=moment_from_cosh sm (by positivity) t hn
  have e (w:Stream A):ENNReal.ofReal (|batch v D w|^(2*n))=
      ENNReal.ofReal (d^(2*n))*ENNReal.ofReal (|batch v D w/d|^(2*n)):=by
    rw [←ENNReal.ofReal_mul (by positivity),abs_div,abs_of_pos dp,←mul_pow,
      mul_div_cancel₀ _ dp.ne']
  simp_rw [e]
  rw [lintegral_const_mul _ (show Measurable (fun w=>ENNReal.ofReal (|batch v D w/d|^(2*n))) from by
    simpa only [Real.norm_eq_abs] using (sm.norm.pow_const (2*n)).ennreal_ofReal),price,
    ENNReal.ofReal_mul (pow_nonneg dp.le _)]
  exact mul_le_mul_of_nonneg_left a1 bot_le

theorem split_power (x:ℂ) (m:ℕ):‖x‖^m≤(2:ℝ)^m*(|x.re|^m+|x.im|^m):=by
  have a:‖x‖≤2*max |x.re| |x.im|:=(Complex.norm_le_abs_re_add_abs_im _).trans
    (by rw [two_mul];exact add_le_add (le_max_left ..) (le_max_right ..))
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) a _)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |x.re| |x.im| with b|b
  · rw [max_eq_right b]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left b]
  exact le_add_of_nonneg_right (by positivity)


end UV.Flight
