import UV.PairPlaneMixedLabels

/-! One fundamental theorem of calculus step for any order of mixed marks. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

def affine (x : E) (w : Fin d → E) (θ : Times d) := x + ∑ i, θ i • w i

def corner (x : E) (w : Fin d → E) (y : Split d) :=
  x + ∑ i, if y i then w i else 0

def sign (b : Bool) : ℝ := if b then 1 else -1

def parity (y : Split d) := ∏ i, sign (y i)

def mixed (f : E → ℝ) (x : E) (w : Fin d → E) (θ : Times d) :=
  iteratedFDeriv ℝ d f (affine x w θ) w

theorem jet_continuous (hf : ContDiff ℝ ∞ f) (w : Fin d → E) :
    Continuous (fun x => iteratedFDeriv ℝ d f x w) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => E) ℝ w).continuous.comp
    (hf.continuous_iteratedFDeriv (m := d) (by exact_mod_cast le_top))

theorem mixed_continuous (hf : ContDiff ℝ ∞ f) (x : E) (w : Fin d → E) :
    Continuous (mixed f x w) := by
  have ha : Continuous (affine x w) := by unfold affine; fun_prop
  exact (jet_continuous hf w).comp ha

theorem segment_step (hf : ContDiff ℝ ∞ f) (x : E) (w : Fin (d+1) → E) :
    (∫ r : ℝ, iteratedFDeriv ℝ (d+1) f (x + r • w 0) w ∂segment) =
      iteratedFDeriv ℝ d f (x + w 0) (Fin.tail w) -
      iteratedFDeriv ℝ d f x (Fin.tail w) := by
  let g := fun r : ℝ => x + r • w 0
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => E) ℝ (Fin.tail w)
  have he (r : ℝ) : HasDerivAt (fun t => ev (iteratedFDeriv ℝ d f (g t)))
      (iteratedFDeriv ℝ (d+1) f (g r) w) r := by
    have hg : HasDerivAt g (w 0) r := by
      simpa [g] using (((hasDerivAt_id' r).smul_const (w 0)).const_add x)
    have hd := hf.differentiable_iteratedFDeriv (m:=d)
      (by exact_mod_cast ENat.coe_lt_top d)
    exact ev.hasFDerivAt.comp_hasDerivAt r
      ((hd (g r)).hasFDerivAt.comp_hasDerivAt r hg)
  have hc := (jet_continuous hf w).comp (show Continuous g by unfold g; fun_prop)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun r _ => he r) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at hint
  unfold UV.BoxLimit.Source.segment
  rw [integral_Icc_eq_integral_Ioc]
  simpa only [g,one_smul,zero_smul,add_zero] using hint

end UV.PairPlane.Rooted
