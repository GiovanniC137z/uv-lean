import UV.HeatBulkConeLimit
import UV.HeatBulkWireBound

/-! Selection of a charge interval depending only on the positive mass and heat depth. A single interval controls every volume and all transverse directions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
open Soft
open scoped Classical
variable (k:MeanZeroMode) (u:ConeUnitDirection)

structure Regime (a:ℝ) (hm:0<m) (e r c:ℝ):Prop where
  radius:0<r
  margin:0<c
  soft:descent m a r c
  weak_charge:weak a hm e≤1/8
  fourth:constant a hm*e^2≤c
  scale:c*e^2<1

include hm ha in
theorem window :
    ∃ r c ε:ℝ,0<r ∧ 0<c ∧ 0<ε ∧ ∀ e:ℝ,|e|<ε → Regime a hm e r c:=by
  obtain ⟨r,c,d,l,f⟩:=negative hm ha
  have g:Continuous (weak a hm):=by unfold weak;fun_prop
  have v:Continuous (fun e:ℝ=>constant a hm*e^2):=by fun_prop
  have s:Continuous (fun e:ℝ=>c*e^2):=by fun_prop
  have j:∀ᶠ e in 𝓝 (0:ℝ), Regime a hm e r c:=by
    filter_upwards [(g.tendsto 0).eventually (gt_mem_nhds (show weak a hm 0<1/8 by norm_num [weak])),
      (v.tendsto 0).eventually (gt_mem_nhds (show constant a hm*0^2<c by simpa using l)),
      (s.tendsto 0).eventually (gt_mem_nhds (show c*0^2<1 by simp))] with e h k w
    exact ⟨d,l,f,h.le,k.le,w⟩
  obtain ⟨ε,b,j⟩:=Metric.eventually_nhds_iff.mp j
  exact ⟨r,c,ε,d,l,b,fun e h=>j (by simpa [Real.norm_eq_abs] using h)⟩

include hm in
theorem strict_unit {r c:ℝ} (reg:Regime a hm e r c) (t:⟪momentum R k,(lockedUnit u).val⟫=0)
    (b:gain m a R u (momentum R k)< -2*c):
    ‖readingMode hr hR ha m e k (lockedUnit u).val‖^2≤1-c*e^2:=by
  have q:=wire_four hr hR ha hm e k (lockedUnit u).val reg.weak_charge
  rw [exact_gain hr hR ha hm k u t,(lockedUnit u).property,one_pow,mul_one] at q
  linarith only [(abs_le.mp q).2,mul_le_mul_of_nonneg_right reg.fourth (sq_nonneg e),
    mul_le_mul_of_nonneg_left b.le (sq_nonneg e)]

end Volume
end UV.HeatBulk
