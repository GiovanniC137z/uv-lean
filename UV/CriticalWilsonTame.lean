import UV.CriticalWilsonMoment
import UV.ZeroShiftScore

/-! A common summability class for pre-readout translations and undamped probes on real Gaussian coordinates. Limits are controlled on one full-measure regular set. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical
open UV.HeatLinkProbe
local notation "μ" => commonGaussian 4
local notation "Slot" => ModeSlot 4

def Tame (H:Sample):Prop:=∃ C:ℝ,0≤C ∧ ∀ i,|H i|≤C*rawRegularization i.1
def linear (H X:Sample):=∑' i,H i*sample X i
def pairing (H K:Sample):=∑' i,H i*K i

namespace Tame
variable {H K:Sample}

theorem zero:Tame 0:=⟨0,le_rfl,by simp⟩

theorem add (h:Tame H) (k:Tame K):Tame (H+K):=by
  obtain ⟨C,c,b⟩:=h
  obtain ⟨D,d,f⟩:=k
  exact ⟨C+D,add_nonneg c d,fun i=>by
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (b i) (f i))⟩

theorem scale (h:Tame H) (r:ℝ):Tame (r • H):=by
  obtain ⟨C,c,b⟩:=h
  exact ⟨|r| * C,by positivity,fun i=>by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b i) (abs_nonneg _)⟩

theorem sum {I:Type} {f:I→Sample} (s:Finset I) (g:∀ i,Tame (f i)):Tame (∑ i∈s,f i):=by
  induction s using Finset.induction_on with
  | empty=>rw [Finset.sum_empty];exact zero
  | insert i s hi ih=>rw [Finset.sum_insert hi];exact (g i).add ih

theorem abs_sum (h:Tame H):Summable (fun i=>|H i|):=by
  obtain ⟨C,_,b⟩:=h
  have hr:Summable (fun i:Slot=>rawRegularization i.1):=by
    apply (summable_prod_of_nonneg (fun i:Slot=>rawRegularization_nonneg i.1)).2
    refine ⟨fun _=>summable_of_finite_support (Set.toFinite _),?_⟩
    simp only [tsum_fintype,Finset.sum_const,nsmul_eq_mul]
    exact rawRegularization_summable.mul_left _
  exact (hr.mul_left C).of_nonneg_of_le (fun i=>abs_nonneg _) b

theorem pairs (h:Tame H) (k:Tame K):Summable (fun i=>H i*K i):=by
  apply Summable.of_norm
  apply (k.abs_sum.mul_left (∑' i,|H i|)).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro i
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (h.abs_sum.le_tsum i (fun _ _=>abs_nonneg _)) (abs_nonneg _)

theorem square (h:Tame H):Summable (fun i=>H i^2):=by simpa only [sq] using h.pairs h

theorem samples (h:Tame H) (X:Sample):Summable (fun i=>H i*sample X i):=by
  obtain ⟨C,_,b⟩:=h
  apply Summable.of_norm
  apply ((sample_summable X).mul_left C).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro i
  rw [Real.norm_eq_abs,abs_mul]
  change _≤C*(rawRegularization i.1*|sample X i|)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (b i) (abs_nonneg _)

theorem meas (h:Tame H):Measurable (linear H):=by
  apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset Slot))
    (fun s=>Finset.measurable_sum s fun i _=>(sample_meas i).const_mul (H i))
  exact tendsto_pi_nhds.mpr (fun X=>(h.samples X).hasSum)

theorem cutoff (h:Tame H):∀ᵐ X ∂μ,
    Tendsto (fun r:ℝ=>finiteLinear (readoutSlots r) H X) atTop (𝓝 (linear H X)):=by
  filter_upwards [regular_ae] with X hx
  simpa only [finiteLinear,linear,sample,if_pos hx] using
    (h.samples X).hasSum.comp readoutSlots_cofinal

theorem signal (h:Tame H):Signal (linear H):=
  ⟨h.meas,gaussian_exp_abs h.meas (gaussian_of_aemeasurable_cutoff_limit readoutSlots
    readoutSlots_cofinal _ _ h.meas h.square h.cutoff)⟩
end Tame


end UV.CriticalWilson
