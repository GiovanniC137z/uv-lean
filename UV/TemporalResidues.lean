import UV.ContinuationChargeResidue

/-! Exact simple-pole test for the complete limiting coefficient.
The sum runs over distinct energies, keeping every multiplicity inside its projection. -/
noncomputable section
open Complex Filter Matrix Set
open scoped Topology Matrix
namespace UV.TemporalResidues
open private temporalScaledInv temporalScaledInv_continuousAt temporalScaledInv_eq
  temporalScaledInv_zero from UV.ContinuationChargeResidue
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
abbrev levels (e : Fin d → ℝ) := Finset.univ.image e

def weight (e : Fin d → ℝ) (Q : Mat) (a b : ℝ) : ℂ :=
  (chargeInclusiveSquare (temporalEnergyProjection e a * Q * temporalEnergyProjection e b) : ℂ)

theorem block (e : Fin d → ℝ) (Q : Mat) (a b : ℝ) :
    (temporalEnergyProjection e a * Qᴴ * temporalEnergyProjection e b * Q).trace = weight e Q b a := by
  let P := temporalEnergyProjection e
  have idp (x : ℝ) : P x * P x = P x := by
    unfold P temporalEnergyProjection
    rw [Matrix.diagonal_mul_diagonal']
    congr 1; funext i; split <;> simp
  have self (x : ℝ) : (P x)ᴴ = P x := by
    unfold P temporalEnergyProjection
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext i; by_cases he : e i = x <;> simp [he]
  let U := P b * Q * P a
  have eq : (P a * Qᴴ * P b * Q).trace = (Uᴴ * U).trace := by
    calc
      _ = (P a * (Qᴴ * P b * Q)).trace := by simp only [mul_assoc]
      _ = ((P a * (Qᴴ * P b * Q)) * P a).trace := by
        rw [Matrix.trace_mul_comm _ (P a),←mul_assoc (P a) (P a),idp]
      _ = _ := by
        simp only [U,conjTranspose_mul,self,mul_assoc]
        rw [←mul_assoc (P b) (P b),idp]
  change (P a * Qᴴ * P b * Q).trace = (chargeInclusiveSquare U : ℂ)
  rw [eq,chargeInclusiveSquare_eq_trace]
  have h : star (Uᴴ * U).trace = (Uᴴ * U).trace := by
    rw [←trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  exact Complex.ext rfl (by have hi := congrArg Complex.im h; simp at hi; simp only [ofReal_im]; linarith)

theorem resolution (e : Fin d → ℝ) (z : ℂ) :
    temporalDiagonalResolvent e z =
    ∑ a ∈ levels e, (z+(a:ℂ))⁻¹ • temporalEnergyProjection e a := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [temporalDiagonalResolvent,temporalEnergyProjection,Matrix.sum_apply,levels]
  · simp [temporalDiagonalResolvent,temporalEnergyProjection,Matrix.sum_apply,diagonal_apply_ne _ h]

def residual (S : Finset ℝ) (c : ℝ → ℂ) (w : ℝ → ℝ → ℂ) (a : ℝ) :=
  c a - ∑ b ∈ S.erase a, (w a b+w b a)/((b:ℂ)-a)

theorem fractions (S : Finset ℝ) (w : ℝ → ℝ → ℂ) (diag : ∀ a ∈ S,w a a=0)
    (z : ℂ) (hz : ∀ a ∈ S,z+(a:ℂ) ≠ 0) :
    let r := fun a : ℝ => (z+(a:ℂ))⁻¹
    (∑ a ∈ S, ∑ b ∈ S, r a * r b * w b a) =
      ∑ a ∈ S,r a * ∑ b ∈ S.erase a, (w a b+w b a)/((b:ℂ)-a) := by
  intro r
  let f := fun a b => r a * (w b a/((b:ℂ)-a))
  have split (a : ℝ) (ha : a∈S) (b : ℝ) (hb : b∈S) :
      r a*r b*w b a = f a b + r b * (w b a/((a:ℂ)-b)) := by
    by_cases eq : a=b
    · subst b; simp [diag _ ha,f]
    have p := hz _ ha
    have q := hz _ hb
    have t : (b:ℂ)-a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm eq)
    unfold f r
    rw [←neg_sub (b:ℂ),div_neg]
    field_simp
    ring
  calc
    _ = ∑ a ∈ S,∑ b ∈ S, (f a b + r b * (w b a/((a:ℂ)-b))) :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => split _ ha _ hb
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f:=fun a b => r b * (w b a/((a:ℂ)-b))),←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      conv_lhs => rw [←Finset.sum_erase_add _ _ ha]
      simp only [f,diag _ ha,zero_div,mul_zero,add_zero]
      exact Finset.sum_congr rfl fun b _ => by ring

end UV.TemporalResidues
