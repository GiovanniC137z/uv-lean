import UV.OpticalAngularCurrentGround
import UV.PairCurvatureVacuum
import Mathlib.RingTheory.MvPowerSeries.Basic

/-! Selection of the two first spatial-current insertions at bidegree (2,2).
The electric readout in a Wilson link is linear in each source; at disjoint
time supports one instantaneous link cannot see both directions. -/

noncomputable section
open Filter Set MeasureTheory Matrix Real
open scoped Topology InnerProductSpace ComplexConjugate
namespace UV.OpticalCurrentCone

/-- Differentiating the local Wilson exponential gives one g and one e.
All background-field dependence stays in the remaining exponential. -/
theorem current_link_derivative (g e : ℝ) (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (g:ℂ) * Complex.exp (Complex.I * (e:ℂ) * (a+(t:ℂ)*b)))
      (((g*e:ℝ):ℂ)*(Complex.I*b*Complex.exp (Complex.I*(e:ℂ)*(a+(x:ℂ)*b)))) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).mul_const b).const_add a
  convert (((h.const_mul (Complex.I*(e:ℂ))).cexp).const_mul (g:ℂ)) using 1
  simp only [id_eq,Complex.ofReal_mul,Complex.ofReal_one,one_mul]
  ring

/-- An instantaneous second mark contributes no off-diagonal current at
separated temporal supports, including in a background field. -/
theorem separated_link_no_contact (g e : ℝ) (a : ℂ) {b c : ℂ} (hs : b*c=0) :
    HasDerivAt (fun y : ℝ => ((g*e:ℝ):ℂ) * (Complex.I*b*Complex.exp (Complex.I*(e:ℂ)*(a+(y:ℂ)*c)))) 0 0 := by
  have h := (((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const c).const_add a
  convert ((((h.const_mul (Complex.I*(e:ℂ))).cexp).const_mul (Complex.I*b)).const_mul ((g*e:ℝ):ℂ)) using 1
  rcases mul_eq_zero.mp hs with h | h <;> simp [h]

/-- The two real formal variables are the hopping multiplier and electric
charge. This grading is purely coefficientwise. -/
def currentPortDegree : Bool →₀ ℕ := Finsupp.single false 1 + Finsupp.single true 1

theorem separated_two_port_order {R : Type*} [Ring R]
    (T₀ J₁ T₁ J₂ T₂ : MvPowerSeries Bool R) :
    let d := currentPortDegree
    let p := MvPowerSeries.monomial d (1:R)
    let c := MvPowerSeries.constantCoeff (σ := Bool) (R := R)
    MvPowerSeries.coeff (d+d) (T₀ * (p * (J₁ * (T₁ * (p * (J₂*T₂)))))) =
      c T₀ * (c J₁ * (c T₁ * (c J₂ * c T₂))) := by
  intro d p c
  have central (f : MvPowerSeries Bool R) : f*p=p*f := by
    ext n
    simp only [p,MvPowerSeries.coeff_monomial_mul,MvPowerSeries.coeff_mul_monomial,one_mul,mul_one]
  have pull (f h : MvPowerSeries Bool R) : f * (p*h) = p*(f*h) := by rw [←mul_assoc,central,mul_assoc]
  rw [pull T₁ (J₂*T₂),pull J₁ (T₁*(J₂*T₂)),pull T₀ (p * (J₁ * (T₁ * (J₂*T₂)))),pull T₀ (J₁*(T₁*(J₂*T₂)))]
  rw [show MvPowerSeries.coeff (d+d) (p*(p*(T₀*(J₁*(T₁*(J₂*T₂)))))) = _ from
    MvPowerSeries.coeff_add_monomial_mul d d _ 1]
  simp only [p,MvPowerSeries.coeff_monomial_mul,le_refl,if_true,tsub_self,one_mul,
    MvPowerSeries.coeff_zero_eq_constantCoeff,map_mul,c]

/-- The opposite onsite-band pair creation amplitude, in the full Dirac
coordinates. Components in the complementary subspaces are killed by the
projectors before either creation operator acts on the vacuum. -/
def opticalPair (z : Three) : DiracMatrix :=
  let B := UV.FurtherOptical.projector UV.FurtherOptical.massAxis
  (1-B)*spatialAlpha z*B

private theorem pair_HS_square (z : Three) :
    (((opticalPair z)ᴴ * opticalPair z).trace).re = transitionSquare z := by
  let B := UV.FurtherOptical.projector UV.FurtherOptical.massAxis
  let J := spatialAlpha z
  have hB : B*B=B := UV.FurtherOptical.projector_idempotent _ (by simp [UV.FurtherOptical.massAxis])
  have hB' : Bᴴ = B := UV.FurtherOptical.projector_adjoint _
  have hJ : Jᴴ = J := UV.FurtherOptical.slash_adjoint _
  have hC : (1-B)*(1-B) = 1-B := by rw [sub_mul,one_mul,mul_sub,mul_one,hB,sub_self,sub_zero]
  have he : (opticalPair z)ᴴ * opticalPair z = (B*J*(1-B)*J)*B := by
    change (((1-B)*J*B)ᴴ)*((1-B)*J*B) = _
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hB',hJ]
    calc
      _ = B*J*((1-B)*(1-B))*J*B := by noncomm_ring
      _ = _ := by rw [hC]
  change _ = (B*J*(1-B)*J).trace.re
  rw [he,Matrix.trace_mul_comm]
  congr 2
  calc
    _ = (B*B)*J*(1-B)*J := by noncomm_ring
    _ = _ := by rw [hB]

/-- For this optical spin kernel the actual CAR particle and hole transfer
has energy 2m, its reflected weight is the opposite-band trace, and every
number-preserving or coincident current has vanishing vacuum contribution. -/
theorem optical_pair_Fock_response (m t : ℝ) (z : Three)
    (H J C : Matrix UV.PairCurvature.Vacuum.Slot UV.PairCurvature.Vacuum.Slot ℂ)
    (D : DiracMatrix) :
    (UV.PairCurvature.Vacuum.timeResponse m m t H J C (opticalPair z) (opticalPair z) D).re =
      exp (-(2*m)*t) * transitionSquare z := by
  rw [UV.PairCurvature.Vacuum.ordered_vacuum_response,Complex.re_ofReal_mul,pair_HS_square,two_mul]

end UV.OpticalCurrentCone
