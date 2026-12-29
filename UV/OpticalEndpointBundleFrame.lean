import UV.OpticalEndpointBundleAnalysis

/-! The continuous time-frequency representation with counting measure on any spatial orthonormal basis is a Parseval frame on the full space-time Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary



open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
variable {I:Type} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
   (d:HilbertBasis I ℂ (Lp ℂ 2 μ))

variable {J:Type} [Countable J] (b:HilbertBasis J ℂ (Lp ℂ 2 (M.spaceTime μ)))

abbrev freqLaw := ENNReal.ofReal ((2*π)⁻¹) • (volume:Measure ℝ)
abbrev portLaw (I:Type) [MeasurableSpace I] := (Measure.count (α:=I)).prod freqLaw

variable (f:AllStrength.Sample (ℝ × X))

theorem one_parseval (v:Lp ℂ 2 μ) :
    (∫⁻ ξ,ENNReal.ofReal (‖⟪M.probe μ v ξ,f.vec (M.spaceTime μ)⟫‖^2) ∂freqLaw)=
    ∫⁻ t,ENNReal.ofReal (‖spatialCoeff μ f v t‖^2) ∂M.slab := by
  obtain ⟨j,k⟩:=interval_parseval M.ht _ (spatialCoeff_m μ f v) _ (spatial_cap μ f v)
  have u:=proper_sq (f:=spatialCoeff μ f v) ⟨spatialCoeff_m μ f v,_,spatial_cap μ f v⟩ M.T
  simp_rw [M.wave_apply]
  rw [freqLaw,lintegral_smul_measure,←ofReal_integral_eq_lintegral_ofReal j
    (ae_of_all _ fun _=>sq_nonneg _),k,←ofReal_integral_eq_lintegral_ofReal u
      (ae_of_all _ fun _=>sq_nonneg _),smul_eq_mul,
    ←ENNReal.ofReal_mul (by positivity),inv_mul_cancel_left₀ (by positivity)]

theorem sample_parseval :
    (M.ports μ d b).power (portLaw I) (f.vec (M.spaceTime μ))=
      ENNReal.ofReal (‖f.vec (M.spaceTime μ)‖^2) := by
  rw [Waves.power,portLaw,lintegral_prod _ (((Waves.coeff_m _ _).norm.pow_const 2).ennreal_ofReal.aemeasurable),
    lintegral_count]
  simp only [ports,Waves.coeff,M.one_parseval]
  rw [←lintegral_tsum (fun i=>((spatialCoeff_m μ f (d i)).norm.pow_const 2).ennreal_ofReal.aemeasurable),
    M.space_mass]
  have j : Integrable (fun s=>‖(f.atX s).vec μ‖^2) M.slab:=by
    have w:Integrable (fun s=>⟪(f.atX s).vec μ,(f.atX s).vec μ⟫) M.slab := by
      simp_rw [AllStrength.Sample.pair]
      exact (f.pair_int (M.spaceTime μ) f).integral_prod_left
    simpa only [←norm_sq_eq_re_inner] using w.re
  rw [ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ fun _=>sq_nonneg _)]
  exact lintegral_congr fun t=>column_energy d _

theorem spacetime_frame : (M.ports μ d b).tight (portLaw I) := by
  apply Waves.complete _ _ (Lp.simpleFunc.denseRange (E:=ℂ) (μ:=M.spaceTime μ)
    (by norm_num : (2:ℝ≥0∞)≠⊤))
  intro x
  let g:=Lp.simpleFunc.toSimpleFunc x
  obtain ⟨C,h⟩:=g.exists_forall_norm_le
  let a:AllStrength.Sample (ℝ × X):=⟨g,g.measurable,|C|,abs_nonneg _,fun z=>(h z).trans
    (le_abs_self _)⟩
  have e:(x:Lp ℂ 2 (M.spaceTime μ))=a.vec (M.spaceTime μ) :=
    a.uniq _ _ (Lp.simpleFunc.toSimpleFunc_eq_toFun x).symm
  rw [e]
  exact M.sample_parseval μ d b a

end Model

end UV.OpticalMoment
