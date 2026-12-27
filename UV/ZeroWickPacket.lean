import UV.ZeroWickPolynomial
import UV.ZeroMassBorder

/-! Expand every visit of an allowed closed permutation or open
chain into contact slots. The expansion uses the entire ordered
assignment set, including coincident photon momenta and self-pairs. -/

noncomputable section
open Polynomial Matrix UV.CellSpectrum UV.SectorPlane UV.HeatLinkMarks
open UV.HeatLinkMarks.ElectricOrders
namespace UV.HeatLinkMaxwell

variable {H I : Type} [Fintype I] {F : H → Sample → ℂ}
    {a : Sample → I → ℂ} (h : ∀ i, Expansion F (fun ω => a ω i))
    {b : NormalReciprocalBasis} (σ : ℝ) (u : I → UnitVector OSFourSpace)
    (p : I → NormalReciprocalLattice b)

include h

theorem expand_hop (n : ℕ) (l k : NormalReciprocalLattice b) (i j : Fin 4) :
    Expansion F (fun ω => hop σ u p (a ω) n l k i j) := by
  classical
  simp only [hop,Matrix.sum_apply]
  apply expansion_sum
  intro f _
  by_cases he : frequency p k f = l
  · simp only [if_pos he,Matrix.smul_apply,smul_eq_mul]
    exact expansion_mul (expansion_prod _ fun x _ => h (f x)) (expansion_constant _ _)
  · simp only [if_neg he,Matrix.zero_apply]
    exact expansion_constant _ _

variable {L : Type} (mode : L → NormalReciprocalLattice b)

theorem expand_interaction (n : ℕ) (i j : Carrier L) :
    JetExpansion F (fun ω => interaction mode σ u p (a ω) n i j) := by
  unfold interaction
  apply jet_sum
  intro q _
  exact jet_monomial (expansion_mul (expansion_constant _ _)
    (expand_hop h σ u p _ _ _ _ _)) _

variable [Fintype L] [DecidableEq L] {E : Type} [Fintype E] [DecidableEq E]

theorem expand_packet (m : ℝ) (U : Matrix E (Carrier L) ℂ) (V : Matrix (Carrier L) E ℂ)
    (n : ℕ) : Expansion F (fun ω => packet m σ mode u p (a ω) U V n) := by
  let B := (C:ℂ→+*ℂ[X]).mapMatrix (inverseBlock m σ mode)
  let A := fun ω => interaction mode σ u p (a ω) n
  have hA (i j) : JetExpansion F (fun ω => (B * A ω) i j) :=
    jet_matrix B (A:=A) (expand_interaction h σ u p mode n) i j
  exact expansion_sum (Finset.range (n+1)) fun k _ =>
    jet_words (A:=fun ω => B*A ω) hA (U.map C) (B*V.map C) k (n-k)

end UV.HeatLinkMaxwell