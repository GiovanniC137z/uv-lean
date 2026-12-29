import UV.PauliFierzWeak
import UV.PauliFierzInverse
import UV.NeutralPairResolution

/-! The continuous functional calculus is strongly measurable in a field of bounded self-adjoint inverses. No norm measurability of the operator field is required. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
open TopologicalSpace
variable {Ω:Type} [MeasurableSpace Ω]

open private UV.OpticalPairVolume.approx UV.OpticalPairVolume.poly from UV.NeutralPairResolution

variable [SecondCountableTopology X] {R:Ω→X →L[ℂ] X} (sa:∀ i,IsSelfAdjoint (R i))
  (m:∀ z:X,Measurable (fun i=>⟪z,R i z⟫.re))

include sa m

theorem R_sm (u:X):StronglyMeasurable (fun i=>R i u):=by
  apply weak_strong
  intro y
  have he i:⟪R i u,y⟫.re=(⟪u+y,R i (u+y)⟫.re-⟪u,R i u⟫.re-⟪y,R i y⟫.re)/2:=by
    have q:⟪y,R i u⟫.re=⟪R i u,y⟫.re:=by
      rw [←inner_conj_symm,Complex.conj_re]
    simp only [map_add,inner_add_left,inner_add_right,Complex.add_re,q,←swap (sa i) u y]
    ring
  simp_rw [he]
  exact (((m _).sub (m _)).sub (m _)).div_const 2

theorem R_on {f:Ω→X} (h:StronglyMeasurable f):StronglyMeasurable (fun i=>R i (f i)):=by
  apply weak_strong
  intro y
  simp_rw [swap (sa _) _ y]
  exact Complex.continuous_re.measurable.comp (h.inner (𝕜:=ℂ) (R_sm sa m y)).measurable

theorem poly_on (P:Polynomial ℝ) {f:Ω→X} (h:StronglyMeasurable f):
    StronglyMeasurable (fun i=>Polynomial.aeval (R i) P (f i)):=by
  induction P using Polynomial.induction_on generalizing f with
  | C a=>
    simp only [Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,smul_apply,one_apply]
    exact h.const_smul a
  | add p q ih iq=>
    simp only [map_add,add_apply]
    exact (ih h).add (iq h)
  | monomial n a ih=>
    rw [pow_succ,←mul_assoc]
    simp only [map_mul,Polynomial.aeval_X,mul_apply]
    have b:=ih (R_on sa m h)
    simp only [map_mul,mul_apply] at b
    exact b

theorem cfc_sm {g:ℝ→ℝ} (c:Continuous g) (z:X):
    StronglyMeasurable (fun i=>cfc g (R i) z):=by
  refine stronglyMeasurable_of_tendsto atTop
    (fun n=>poly_on sa m (UV.OpticalPairVolume.poly g c n)
      (stronglyMeasurable_const (b:=z))) (tendsto_pi_nhds.mpr fun i=>?_)
  exact ((ContinuousLinearMap.apply ℂ X z).continuous.continuousAt.tendsto.comp
    (UV.OpticalPairVolume.approx g c (R i) (sa i)))

end UV.PauliFierz.Spectral
