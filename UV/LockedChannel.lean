import UV.LockedCarrierLines
import UV.NormalizedDirectedBubble
import UV.RegulatedDiracIdentity
import UV.DirectedHeatGrowth

/-! The two continuations at positive vectorial pole height, on a
single fixed sector plane. Linewise regulator and channel displacement
are kept separate even at the Feynman endpoints. -/
noncomputable section
open UV.Carrier MeasureTheory
open scoped ComplexConjugate
namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E]
variable (diamond : Plane E) (ε : Evolution) (h : Height)

/-- Coefficient and reflected character travel together. -/
theorem directed_characters (z : ℂ) : quotientCharacterEquiv (directed z) = directedEmbedding z :=
  quotientCharacterEquiv.apply_symm_apply _

theorem Plane.displacement_ne : diamond.eta ε * (h : ℝ) ≠ 0 := by
  refine mul_ne_zero (fun he => ?_) h.property.ne'
  have hh := diamond.eta_sq ε
  simp [he] at hh

def Plane.channel (m s x : ℝ) : QuotientCarrier :=
  directed ((m:ℂ)^2) - directed ((x:ℂ)*(1-x)) * diamond.poleDenominator ε h s

theorem Plane.channel_exact (m s x : ℝ) :
    diamond.channel ε h m s x =
      directed (((m^2-x*(1-x)*s : ℝ):ℂ) -
        Complex.I * ((diamond.eta ε * x*(1-x)*(h:ℝ):ℝ):ℂ)) := by
  rw [Plane.channel,Plane.poleDenominator,← directed_mul]
  apply quotientCharacterEquiv.injective
  rw [map_sub,directed_characters,directed_characters,directed_characters,←map_sub]
  congr 1
  push_cast
  ring

theorem Plane.channel_distinct (m s x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    diamond.channel ε h m s x ≠ diamond.poleDenominator ε h (m^2-x*(1-x)*s) := by
  rw [diamond.channel_exact,Plane.poleDenominator]
  intro he
  have hi := congrArg (fun A => (quotientCharacterEquiv A).1.im) he
  simp [directed] at hi
  apply diamond.displacement_ne ε h
  apply mul_right_cancel₀ (show x*(1-x)+1 ≠ 0 from
    (add_pos_of_nonneg_of_pos (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) zero_lt_one).ne')
  linarith

def liftFunction (F : ℂ → ℂ) (z : QuotientCarrier) :=
  directed (F (quotientCharacterEquiv z).1)

theorem Plane.gaussian_channel (m s x w : ℝ) :
    liftFunction complexExponentialIntegral (directed w * diamond.channel ε h m s x) =
      directed (complexExponentialIntegral ((w:ℂ)*((m:ℂ)^2-(x:ℂ)*(1-x)*
        ((s:ℂ)+Complex.I*((diamond.eta ε*(h:ℝ):ℝ):ℂ))))) := by
  simp [liftFunction,Plane.channel,Plane.poleDenominator,directed]

theorem Plane.heat_channel (t s : ℝ) :
    let F := fun z => Complex.exp ((t:ℂ)*z)
    let A := quotientCharacterEquiv.symm (carrierFunction F
      (quotientCharacterEquiv (diamond.poleDenominator ε h s)))
    A = directed (F ((s:ℂ)+Complex.I*((diamond.eta ε*(h:ℝ):ℝ):ℂ))) ∧
      ‖A‖ = Real.exp (t*s) := by
  intro F A
  have he : A = directed (F ((s:ℂ)+Complex.I*((diamond.eta ε*(h:ℝ):ℝ):ℂ))) := by
    apply quotientCharacterEquiv.injective
    rw [show A = _ from rfl,AlgEquiv.apply_symm_apply,Plane.poleDenominator,
      directed_characters,directed_characters]
    exact heat_exponential_directed_transport _ _
  refine ⟨he,?_⟩
  rw [he,quotient_character_norm,directed_characters]
  unfold F
  rw [mul_comm Complex.I]
  exact directed_heat_timelike_norm _ _ _ _

end UV.SectorPlane
