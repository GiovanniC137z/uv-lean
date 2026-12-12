import UV.SourceOperators
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Lie.OfAssociative

/-! Photon conditioning and the weak filter identity on one fixed sector plane. -/
noncomputable section
namespace UV.PhotonRecord
open scoped ComplexInnerProductSpace

section Conditioning
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B]

def positive (ω : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ x, 0 ≤ (ω (star x * x)).re ∧ (ω (star x * x)).im = 0

/-- Order characterization of a pure state. Each positive functional dominated
by it on the entire algebra belongs to the same ray. -/
def pureMarginal (ω : A →ₗ[ℂ] ℂ) : Prop :=
  ω 1 = 1 ∧ positive ω ∧ ∀ φ : A →ₗ[ℂ] ℂ, positive φ → positive (ω-φ) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ x, φ x = t * ω x

/-- The commuting square roots of the effect and its complement are R and S. -/
theorem condition_record (ι : A →⋆ₐ[ℂ] B) (ω : B →ₗ[ℂ] ℂ) (hω : positive ω)
    (hp : pureMarginal (ω.comp ι.toAlgHom.toLinearMap))
    (E R S : B) (hr : star R * R = E) (hs : star S * S = 1-E)
    (cr : ∀ x, Commute R (ι x)) (cs : ∀ x, Commute S (ι x)) (a : A) :
    ω (ι a * E) = ω (ι a) * ω E := by
  let φ : A →ₗ[ℂ] ℂ := (ω.comp (LinearMap.mulRight ℂ E)).comp ι.toAlgHom.toLinearMap
  have square (T : B) (c : ∀ x, Commute T (ι x)) (x : A) :
      ι (star x * x) * (star T * T) = star (T * ι x) * (T * ι x) := by
    have d := congrArg star (c (star x)).eq
    simp only [star_mul,map_star,star_star] at d
    rw [map_mul,map_star,star_mul,(c x).eq]
    simp only [mul_assoc]
    rw [←mul_assoc (star T),←d,mul_assoc]
  have hφ : positive φ := by
    intro x
    change 0 ≤ (ω (ι (star x*x)*E)).re ∧ (ω (ι (star x*x)*E)).im = 0
    rw [←hr,square R cr]
    exact hω _
  have hψ : positive (ω.comp ι.toAlgHom.toLinearMap - φ) := by
    intro x
    let z := ι (star x*x)
    change 0 ≤ (ω z - ω (z*E)).re ∧ (ω z - ω (z*E)).im = 0
    rw [←map_sub]
    rw [show z-z*E = z*(1-E) by rw [mul_sub,mul_one],←hs,square S cs]
    exact hω _
  obtain ⟨t,_,ht⟩ := hp.2.2 φ hφ hψ
  have e := ht 1
  rw [hp.1,mul_one] at e
  change ω (ι 1 * E) = (t:ℂ) at e
  rw [map_one,one_mul] at e
  rw [e,mul_comm]
  exact ht a
end Conditioning

/-- Weak vacuum matrix element. Only the vacuum CCR and the left and right
vacuum annihilations are needed on the common finite packet domain. -/
theorem two_port {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (Ω : D) (_hΩ : ‖Ω‖ = 1) (A B E : Module.End ℂ D) (c : ℂ)
    (ha : A Ω = 0) (hb : ∀ v, ⟪Ω,B v⟫ = 0) (h : A (B Ω) = c • Ω)
    (f : D) (hadj : ∀ v, ⟪f,v⟫ = ⟪Ω,A v⟫) :
    ⟪f,E (B Ω)⟫ = c * ⟪Ω,E Ω⟫ + ⟪Ω,⁅⁅A,E⁆,B⁆ Ω⟫ := by
  rw [hadj]
  simp only [Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,ha,h,map_zero,map_smul,
    inner_sub_right,hb,inner_smul_right]
  ring

theorem commuting_effect {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ι : A →⋆ₐ[ℂ] B) (ω : B →ₗ[ℂ] ℂ) (hω : positive ω)
    (hp : pureMarginal (ω.comp ι.toAlgHom.toLinearMap))
    (E : B) (hE : 0 ≤ E) (hI : E ≤ 1) (hc : ∀ x, Commute E (ι x)) (a : A) :
    ω (ι a * E) = ω (ι a) * ω E := by
  have hs := sub_nonneg.mpr hI
  refine condition_record ι ω hω hp E (CFC.sqrt E) (CFC.sqrt (1-E)) ?_ ?_ ?_ ?_ a
  · rw [(CFC.sqrt_nonneg E).isSelfAdjoint,CFC.sqrt_mul_sqrt_self E hE]
  · rw [(CFC.sqrt_nonneg (1-E)).isSelfAdjoint,CFC.sqrt_mul_sqrt_self _ hs]
  · intro x
    rw [CFC.sqrt_eq_real_sqrt E hE]
    exact (hc x).cfcₙ_real _
  · intro x
    rw [CFC.sqrt_eq_real_sqrt (1-E) hs]
    exact ((Commute.one_left _).sub_left (hc x)).cfcₙ_real _
end UV.PhotonRecord
