import UV.CriticalWilsonPhysicalProbe

/-! Continuous test and transverse projection in physical coordinates. The standing-wave expansion sums unconditionally on the regular set. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.HeatLinkMaxwell UV.ContinueCurvatureModes UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace Classical
local notation "V" => OSFourSpace
variable (D:ChordFrame)
namespace Modes
open UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawIdentity
local notation "Slot" => ModeSlot 4
local notation "μ" => commonGaussian 4
variable {Y:Data} {k:MeanZeroMode}

variable {D}

theorem Rapid.current_ok (h:Rapid D Y):Tame (current D Y):=by
  obtain ⟨C,c,u⟩:=h 0
  have d:=D.gap_pos
  refine ⟨√2/D.gap*(2*C),by positivity,fun i=>?_⟩
  have p:=rawRegularization_nonneg i.1
  rw [current]
  split
  · rw [abs_mul,abs_of_nonneg (show 0≤√2/‖D.mom i.1‖ by positivity),mul_assoc,mul_assoc]
    apply mul_le_mul (div_le_div_of_nonneg_left (sqrt_nonneg _) d (gap_mode D _)) _
      (abs_nonneg _) (by positivity)
    rw [←Real.norm_eq_abs]
    obtain ⟨j,b⟩:=active (Y i.1)
    exact (PiLp.norm_apply_le _ i.2.2).trans (((ℝ ∙ D.mom i.1)ᗮ.norm_starProjection_apply_le _).trans
      (b.trans (mul_le_mul_of_nonneg_left (by simpa using u i.1 j) zero_le_two)))
  rw [abs_zero];positivity

theorem Rapid.read_current (h:Rapid D Y) (X:Sample):
    HasSum (fun k=>⟪Y k,boundary D k (sample X)⟫) (linear (current D Y) X):=by
  have u:=h.current_ok.samples X
  simpa only [linear,u.tsum_prod,tsum_fintype,current_pair] using u.prod.hasSum

def partialCurrent (D:ChordFrame) (Y:Data) (s:Finset MeanZeroMode) (X:Sample):ℂ:=
  ↑(∑ k∈s,⟪Y k,boundary D k (sample X)⟫)

theorem partial_fixed (s:Finset MeanZeroMode): Fourier D (partialCurrent D Y s):=by
  have a (k:MeanZeroMode) (i:Fin 4):
      Fourier D (fun X=>(FlatPhoton.raw D k (osAxis i) (sample X):ℂ)):=
    ⟨(fixed_real D k (osAxis i)).meas.comp (measurable_pi_lambda _ sample_meas),
     expansion_eq (fixed_real D k (osAxis i)).words fun X hx=>by rw [sample,if_pos hx]⟩
  unfold partialCurrent
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Complex.ofReal_sum,Complex.ofReal_mul,
    ←boundary_axis]
  exact Fourier.sum s (f:=fun k X=>∑ i,(FlatPhoton.raw D k (osAxis i) (sample X):ℂ)*(Y k i:ℂ))
    (fun k _=>Fourier.sum Finset.univ
      (f:=fun i X=>(FlatPhoton.raw D k (osAxis i) (sample X):ℂ)*(Y k i:ℂ))
      (fun i _=>(a k i).mul (fixed_one D _)))

theorem finite_current {s:Finset MeanZeroMode} (a:∀ k,k∉s→Y k=0):
    Fourier D (fun X=>(linear (current D Y) X:ℂ)):=by
  have e:(fun X=>(linear (current D Y) X:ℂ))=partialCurrent D Y s:=by
    funext X
    rw [←((finite_rapid D Y a).read_current X).tsum_eq,tsum_eq_sum
      (s:=s) (fun k hk=>by rw [a k hk,inner_zero_left])]
    rfl
  rw [e];exact partial_fixed _

end Modes
end UV.CriticalWilson
