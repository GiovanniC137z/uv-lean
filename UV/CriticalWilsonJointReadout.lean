import UV.CriticalWilsonJointPolynomial
import UV.CriticalWilsonJointSignal

/-! The same absolute Gaussian control applies to every finite projection of each smooth transverse shift and linear probe, before summing its external powers. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.JointSource

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders UV.ResumeCurvatureRawIdentity
open UV.ResumeCurvatureRawBounds UV.ContinueCurvatureGaussian UV.HeatLinkProbe
local notation "Slot" => ModeSlot 4

open Modes
variable {D : ChordFrame} {Z : Sample → ℝ}

def Readout (D : ChordFrame) (Z : Sample → ℝ) : Prop :=
  ∃ Y : Modes.Data, Rapid D Y ∧ Z = linear (current D Y)

theorem approximation (h : Readout D Z) :
    ∃ (P : Finset MeanZeroMode → Sample → ℂ) (C : ℝ), 0 ≤ C ∧
      (∀ S, Fourier D (P S)) ∧ (∀ S X, ‖P S X‖ ≤ C * chordSize X) ∧
      (∀ X, Tendsto (fun S => P S X) atTop (𝓝 (Z X:ℂ))) := by
  obtain ⟨Y,g,rfl⟩ := h
  obtain ⟨C,c,b⟩ := g.current_ok
  refine ⟨partialCurrent D Y,C,c,fun S => partial_fixed S,fun S X => ?_,fun X =>
    Complex.continuous_ofReal.continuousAt.tendsto.comp (g.read_current X)⟩
  simp only [partialCurrent,Complex.norm_real,←current_pair,←Finset.sum_product']
  let s := S ×ˢ (Finset.univ:Finset (Fin 2 × Fin 4))
  have a (i : Slot) : 0 ≤ rawWeight (HeatLinkMaxwell.sample X) i :=
    mul_nonneg (rawRegularization_nonneg _) (abs_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ s, C * rawWeight (HeatLinkMaxwell.sample X) i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs,abs_mul,rawWeight,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (b i) (abs_nonneg _)
    _ = C * ∑ i ∈ s, rawWeight (HeatLinkMaxwell.sample X) i := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (((sample_summable X).sum_le_tsum s (fun i _ => a i)).trans
      (le_add_of_nonneg_left zero_le_one)) c

def Approx (D : ChordFrame) (J : Sample → ℂ) : Prop :=
  ∃ (P : Parts → Sample → ℂ) (U : Sample → ℝ), (∀ i, Fourier D (P i)) ∧
    Moment U ∧ (∀ i X, ‖P i X‖ ≤ U X) ∧
    (∀ X, Tendsto (fun i => P i X) atTop (𝓝 (J X)))

theorem approximate_read (h : Readout D Z) : Approx D (fun X => (Z X:ℂ)) := by
  obtain ⟨P,C,c,f,b,k⟩ := approximation h
  have v : Moment chordSize := ⟨initial_budget.nn,initial_budget.meas,initial_budget.integ⟩
  refine ⟨fun i => P i.1,_,fun i => f i.1,(Moment.const c).mul v,fun i => b i.1,fun X => ?_⟩
  rw [←prod_atTop_atTop_eq]
  exact (k X).comp tendsto_fst

theorem approximate_tilt (h : Readout D Z) (p : ℂ) :
    Approx D (fun X => Complex.exp (p*Z X)) := by
  obtain ⟨P,C,_,f,b,k⟩ := approximation h
  have he (X) (S) : ‖p*P S X‖ ≤ ‖p‖*C*|chordSize X| := by
    rw [norm_mul,mul_assoc,abs_of_nonneg (zero_le_one.trans (chordSize_one X))]
    exact mul_le_mul_of_nonneg_left (b S X) (norm_nonneg _)
  let Q := fun (i : Parts) (X : Sample) => pol (p * P i.1 X) i.2
  let U := fun X => exp (‖p‖ * C * |chordSize X|)
  have m : Moment U := weighted_signal.cap (‖p‖*C)
  have hu (i : Parts) (X : Sample) : ‖Q i X‖ ≤ U X :=
    (pol_cap (p * P i.1 X) i.2).trans (Real.exp_le_exp.mpr (he X i.1))
  have hk (X : Sample) :
      Tendsto (fun i => Q i X) atTop (𝓝 (Complex.exp (p*Z X))) :=
    poly_joint (z:=fun S => p * P S X) (a:=p*Z X) (C:=‖p‖ * C * |chordSize X|)
      ((k X).const_mul p) (he X)
  exact ⟨Q,U,fun i => poly_fourier (f i.1) p i.2,m,hu,hk⟩

end UV.CriticalWilson.JointSource
