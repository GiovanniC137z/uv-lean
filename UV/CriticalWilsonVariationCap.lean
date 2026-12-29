import UV.CriticalWilsonVariation
import UV.CriticalWilsonWickProbes

/-! Uniform integrable envelopes on real source balls. Finite Fourier insertions remain finite Wick polynomials after any source derivative at the origin. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
local notation "μ" => commonGaussian 4
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
variable {A:(Sample→ℝ)→Prop} {J K:(I→ℝ)→Sample→ℂ}

namespace Variation

theorem cap (h:Variation A J) (a:E):
    ∃ U:Sample→ℝ,Moment U ∧ ∀ x∈Metric.ball a 1,∀ X,‖J x X‖≤U X:=by
  induction h with
  | scalar p s=>
    obtain ⟨M,d⟩:=(isCompact_closedBall a 1).exists_bound_of_continuousOn s.continuous.continuousOn
    exact ⟨_,Moment.const (abs_nonneg M),fun x hx _=>(d _ (Metric.ball_subset_closedBall hx)).trans
      (le_abs_self _)⟩
  | read Z s _=>exact ⟨_,s.abs,fun _ _ X=>by rw [Complex.norm_real,Real.norm_eq_abs]⟩
  | tilt p s _ Z z _=>
    obtain ⟨M,d⟩:=(isCompact_closedBall a 1).exists_bound_of_continuousOn s.continuous.continuousOn
    refine ⟨_,z.cap M,fun x hx X=>?_⟩
    apply (Complex.norm_exp_le_exp_norm _).trans
    rw [Real.exp_le_exp,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (d _ (Metric.ball_subset_closedBall hx)) (abs_nonneg _)
  | add _ _ l r=>
    obtain ⟨U,u,p⟩:=l
    obtain ⟨W,w,q⟩:=r
    exact ⟨_,u.add w,fun x hx X=>(norm_add_le _ _).trans (add_le_add (p x hx X) (q x hx X))⟩
  | mul _ _ l r=>
    obtain ⟨U,u,p⟩:=l
    obtain ⟨W,w,q⟩:=r
    refine ⟨_,u.mul w,fun x hx X=>?_⟩
    rw [norm_mul]
    exact mul_le_mul (p x hx X) (q x hx X) (norm_nonneg _) (u.nn X)

theorem insert (h:Variation A J) (x:E):Insert (J x):=by
  obtain ⟨_,m,d⟩:=h.cap x
  exact ⟨h.meas x,(m.mono (fun X=>norm_nonneg (J x X)) (h.meas x).norm
    (d x (Metric.mem_ball_self zero_lt_one))).all 2⟩

theorem fixed (h:Variation A J) {D:ChordFrame}
    (g:∀ Z,A Z→Fourier D (fun X=>(Z X:ℂ))):Fourier D (J 0):=by
  induction h with
  | scalar p _=>exact fixed_one D _
  | read Z _ z=>exact g Z z
  | tilt p _ z _ _ _=>simp only [z,zero_mul,Complex.exp_zero];exact fixed_one D 1
  | add _ _ l r=>exact l.add r
  | mul _ _ l r=>exact l.mul r
end Variation


end UV.CriticalWilson
