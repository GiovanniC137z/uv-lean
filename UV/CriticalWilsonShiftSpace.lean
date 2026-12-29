import UV.CriticalWilsonTame

/-! Translations preserve the same regular set. The undamped probe acquires its deterministic scalar pairing, including the sign required by the change of variables. -/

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

namespace Tame
variable {H K:Sample}

theorem regular (h:Tame H) {X:Sample} (x:X∈regularSet):X+H∈regularSet:=by
  have a:Summable (rawWeight X):=by simpa only [sample,if_pos x] using sample_summable X
  have m:Summable (rawWeight (X+H)):=by
    refine (a.add h.abs_sum).of_nonneg_of_le ?_ ?_
    · intro i
      unfold rawWeight
      exact mul_nonneg (rawRegularization_nonneg i.1) (abs_nonneg _)
    intro i
    have p:rawRegularization i.1≤1:=by
      unfold rawRegularization
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
    change rawRegularization i.1*|X i+H i| ≤ rawRegularization i.1*|X i| + |H i|
    apply (mul_le_mul_of_nonneg_left (abs_add_le (X i) (H i)) (rawRegularization_nonneg i.1)).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) p)
  exact m.tsum_ofReal_ne_top.lt_top

theorem sub_regular (h:Tame H) {X:Sample} (x:X∈regularSet):X-H∈regularSet:=by
  simpa only [neg_one_smul,sub_eq_add_neg] using (h.scale (-1)).regular x

theorem subtract (h:Tame H) (k:Tame K) {X:Sample} (x:X∈regularSet):
    linear K (X-H)=linear K X-pairing K H:=by
  have u:=k.samples X
  simp only [sample,if_pos x] at u
  simp only [linear,pairing,sample,if_pos x,if_pos (h.sub_regular x),Pi.sub_apply,mul_sub,
    u.tsum_sub (k.pairs h)]

theorem translate (h:Tame H):
    (μ).map (fun X=>X+H)=(μ).withDensity (fun X=>ENNReal.ofReal (shiftDensity H (linear H) X)):=
  gaussian_translation H h.square _ h.meas h.cutoff

variable {I:Type} [Fintype I]
def mix (Y:I→Sample) (x:I→ℝ):Sample:=∑ i,x i • Y i

theorem mix_ok {Y:I→Sample} (g:∀ i,Tame (Y i)) (x:I→ℝ):Tame (mix Y x):=
  sum Finset.univ (fun i=>(g i).scale (x i))

theorem mix_read {Y:I→Sample} (g:∀ i,Tame (Y i)) (x:I→ℝ) (X:Sample):
    linear (mix Y x) X=∑ i,x i*linear (Y i) X:=by
  simp only [mix,linear,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [Summable.tsum_finsetSum (fun i _=>((g i).samples X).mul_left (x i))]
  simp only [tsum_mul_left]

theorem mix_pair {Y:I→Sample} (g:∀ i,Tame (Y i)) (x:I→ℝ) (h:Tame H):
    pairing (mix Y x) H=∑ i,x i*pairing (Y i) H:=by
  simp only [mix,pairing,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [Summable.tsum_finsetSum (fun i _=>((g i).pairs h).mul_left (x i))]
  simp only [tsum_mul_left]

theorem pair_comm (H K:Sample):pairing H K=pairing K H:=by
  simp only [pairing,mul_comm]

theorem mix_norm {Y:I→Sample} (g:∀ i,Tame (Y i)) (x:I→ℝ):
    shiftNorm (mix Y x)=∑ i,x i*∑ j,x j*pairing (Y j) (Y i):=by
  have e:shiftNorm (mix Y x)=pairing (mix Y x) (mix Y x):=by simp only [shiftNorm,pairing,sq]
  rw [e,mix_pair g x (mix_ok g x)]
  exact Finset.sum_congr rfl fun i _=>by rw [pair_comm,mix_pair g x (g i)]
end Tame


end UV.CriticalWilson
