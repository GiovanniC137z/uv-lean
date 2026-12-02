import UV.AdditionalCarrierCalculus
import UV.FeynmanParameterIdentity
import Mathlib.Data.Real.Sign

/-! Complete regulated line factors, including the running sign, the
numerator branch, and both carrier characters. No distribution product or
exchange of a boundary limit with an integral is used. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate

namespace UV

open Carrier

def completeDirectedLine (η r : ℝ) (R : ℂ) : Carrier.Algebra :=
  carrierScalar (Complex.I * (η * r : ℝ)) * generator * directedEmbedding R

def regulatedLineCoefficient (F : ℂ → ℂ) (a m s η ε : ℝ) : ℂ :=
  F (-(a ^ 2 : ℂ) * ((s : ℂ) + Complex.I * (η * ε : ℝ))) /
    ((s : ℂ) - (m ^ 2 : ℂ) + Complex.I * (η * ε : ℝ))

def fullRegulatedCarrierLine (F : ℂ → ℂ) (a m s η ε r : ℝ) : Carrier.Algebra :=
  carrierScalar (Complex.I * (η * r : ℝ)) * generator *
    (carrierFunction F (directedEmbedding
      (-(a ^ 2 : ℂ) * ((s : ℂ) + Complex.I * (η * ε : ℝ)))) *
      carrierInverse (directedEmbedding
        ((s : ℂ) - (m ^ 2 : ℂ) + Complex.I * (η * ε : ℝ))))

theorem completeDirectedLine_as_embedding (η r : ℝ) (R : ℂ) :
    completeDirectedLine η r R = directedEmbedding (Complex.I * (η * r : ℝ) * R) := by
  apply Prod.ext <;> simp [completeDirectedLine, carrierScalar, generator, directedEmbedding]

theorem fullRegulatedCarrierLine_coefficient (F : ℂ → ℂ)
    (hreflect : ∀ z : ℂ, F (conj z) = conj (F z)) (a m s η ε r : ℝ) :
    fullRegulatedCarrierLine F a m s η ε r =
      completeDirectedLine η r (regulatedLineCoefficient F a m s η ε) := by
  unfold fullRegulatedCarrierLine regulatedLineCoefficient completeDirectedLine
  rw [carrierFunction_directed F _ (hreflect _), carrierInverse_directed,
    div_eq_mul_inv, map_mul]

/-- The fixed virtual-carrier formula retains the complete complex
resolvent, including its numerator and prescription. -/
theorem fixed_carrier_complete_line (F : ℂ → ℂ)
    (hreflect : ∀ z : ℂ, F (conj z) = conj (F z)) (a m s η ε σ : ℝ) :
    fullRegulatedCarrierLine F a m s η ε σ =
      directedEmbedding (Complex.I * (η * σ : ℝ) *
        regulatedLineCoefficient F a m s η ε) := by
  rw [fullRegulatedCarrierLine_coefficient F hreflect, completeDirectedLine_as_embedding]

/-- For any admitted scalar boundary limit, the fixed-line prefactor and
directed embedding commute with that limit by continuity. -/
theorem fixed_carrier_boundary_transport {ι : Type*} {l : Filter ι}
    {f : ι → ℂ} {R : ℂ} (hf : Tendsto f l (𝓝 R)) (η σ : ℝ) :
    Tendsto (fun i => completeDirectedLine η σ (f i)) l
      (𝓝 (directedEmbedding (Complex.I * (η * σ : ℝ) * R))) := by
  simp_rw [completeDirectedLine_as_embedding]
  have hc : Continuous (fun z : ℂ => directedEmbedding (Complex.I * (η * σ : ℝ) * z)) := by
    change Continuous (fun z : ℂ =>
      (Complex.I * (η * σ : ℝ) * z, conj (Complex.I * (η * σ : ℝ) * z)))
    fun_prop
  exact (hc.tendsto R).comp hf

theorem fullRegulatedCarrierLine_character_plus (F : ℂ → ℂ)
    (a m s η ε r : ℝ) :
    (fullRegulatedCarrierLine F a m s η ε r).1 =
      Complex.I * (η * r : ℝ) *
        (F (-(a ^ 2 : ℂ) * ((s : ℂ) + Complex.I * (η * ε : ℝ))) /
          ((s : ℂ) - (m ^ 2 : ℂ) + Complex.I * (η * ε : ℝ))) := by
  simp [fullRegulatedCarrierLine, carrierScalar, generator, directedEmbedding,
    carrierFunction, carrierInverse, div_eq_mul_inv, mul_assoc]

theorem fullRegulatedCarrierLine_character_minus (F : ℂ → ℂ)
    (a m s η ε r : ℝ) :
    (fullRegulatedCarrierLine F a m s η ε r).2 =
      -Complex.I * (η * r : ℝ) *
        (F (-(a ^ 2 : ℂ) * ((s : ℂ) - Complex.I * (η * ε : ℝ))) /
          ((s : ℂ) - (m ^ 2 : ℂ) - Complex.I * (η * ε : ℝ))) := by
  simp [fullRegulatedCarrierLine, carrierScalar, generator, directedEmbedding,
    carrierFunction, carrierInverse, div_eq_mul_inv, mul_assoc, sub_eq_add_neg]

theorem fullRegulatedCarrierLine_neg_running_sign (F : ℂ → ℂ)
    (a m s η ε r : ℝ) :
    fullRegulatedCarrierLine F a m s η ε (-r) =
      -fullRegulatedCarrierLine F a m s η ε r := by
  apply Prod.ext <;> simp [fullRegulatedCarrierLine, carrierScalar, mul_assoc]

def runningRegulatedLine (F : ℂ → ℂ) (a m η ε : ℝ) (k : Fin 4 → ℝ) : Carrier.Algebra :=
  fullRegulatedCarrierLine F a m (feynmanLorentzSquare k) η ε (Real.sign (k 0))

/-- Reversal changes the actual running numerator and preserves the full
quadratic numerator argument and denominator, at every finite regulator. -/
theorem runningRegulatedLine_reversal (F : ℂ → ℂ) (a m η ε : ℝ) (k : Fin 4 → ℝ) :
    runningRegulatedLine F a m η ε (-k) = -runningRegulatedLine F a m η ε k := by
  have hq : feynmanLorentzSquare (-k) = feynmanLorentzSquare k := by
    simp [feynmanLorentzSquare]
  simp only [runningRegulatedLine, hq, Pi.neg_apply, Real.sign_neg]
  exact fullRegulatedCarrierLine_neg_running_sign F a m _ η ε _

/-- The literal signs after the real Feynman shift. They do not become a
constant sign or a radial profile under this identity. -/
theorem running_signs_after_parameter_shift (k P x : ℝ) :
    Real.sign k * Real.sign (P - k) =
      Real.sign ((k - x * P) + x * P) *
        Real.sign ((1 - x) * P - (k - x * P)) := by
  congr 1 <;> congr 1 <;> ring

end UV
