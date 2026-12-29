import UV.OpticalEndpointOrderedParseval

/-! Read the Hilbert norm in the physical momentum variables. Both real quadratures are needed for each of the four channels. -/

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


variable {ι:Type} (s:Finset ι) (p:M.Path) (a:ι→Address) (n:ι→LiftIndex) (c:ι→ℝ)

def collectedMode (z:Photon) (d:Fin 4) :=
  ∑ i∈s,(c i:ℂ)*M.sourceWave p (a i) (n i) z (channel d)

theorem collectedMode_zero (k:Site) (ν:ℝ) :
    M.collectedMode s p a n c (k,ν) 0=M.chargeMode s p k a n c ν := rfl

def quadrature (q:Signal) := M.waveUnit*splitReal q.1.1 (M.collectedMode s p a n c q.2 q.1.2)
theorem quadrature_ae (h:M.inside p) :
    (M.superpose s p a n c:Signal→ℝ)=ᵐ[spectrumLaw] M.quadrature s p a n c := by
  classical
  unfold superpose quadrature collectedMode
  induction s using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty,splitReal,Complex.zero_re,Complex.zero_im,ite_self,mul_zero]
    exact Lp.coeFn_zero ..
  | @insert i s hi ih=>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih,M.current_ae p (a i) (n i),Lp.coeFn_smul (c i) (M.current p (a i) (n i)),
      Lp.coeFn_add (c i • M.current p (a i) (n i)) (M.superpose s p a n c)] with q w t r d
    unfold superpose at d
    rw [d,Pi.add_apply,r,Pi.smul_apply,smul_eq_mul,t,w,sampleMode,if_pos h]
    cases b:q.1.1 <;> simp only [splitReal,if_true,Bool.false_eq_true,if_false,Complex.add_re,
      Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul] <;> ring

theorem quadrature_cost (h:M.inside p) :
    Integrable (fun q=>M.quadrature s p a n c q^2) spectrumLaw ∧
    (∫ q,M.quadrature s p a n c q^2 ∂spectrumLaw)=‖M.superpose s p a n c‖^2 := by
  have e:(fun q=>M.superpose s p a n c q^2)=ᵐ[spectrumLaw]
      (fun q=>M.quadrature s p a n c q^2):=(M.quadrature_ae s p a n c h).pow_const 2
  refine ⟨(Lp.memLp _).integrable_sq.congr e,?_⟩
  rw [←integral_congr_ae e,←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun q=>by
    dsimp only
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs])

end Model

end UV.OpticalMoment
