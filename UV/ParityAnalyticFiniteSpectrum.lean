import UV.ParityAnalyticFlatten
import UV.ParityAnalyticWeight

/-! At every finite Hermitian section, spectral pairing of nonzero
Dirac modes gives the heat representation of the actual flavor
trace logarithm, relative to any positive reference eigenvalue.
No equality of eigenbases at different backgrounds is required. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator
variable {J : Type} [Fintype J] [DecidableEq J]

theorem spectrum_sum {B : Matrix J J ℂ} (h : IsHermitian B) (t : ℝ) :
    (evolve ((-t) • (B*B))).trace.re=∑ i,Real.exp (-t*(h.eigenvalues i)^2) := by
  let C := diagonal (fun i => ((h.eigenvalues i):ℂ))
  let U : (Matrix J J ℂ)ˣ :=
    ⟨h.eigenvectorUnitary,star (h.eigenvectorUnitary:Matrix J J ℂ),
      h.eigenvectorUnitary.property.2,h.eigenvectorUnitary.property.1⟩
  have he : B=U.val*C*(U⁻¹).val := h.spectral_theorem
  have hs : (-t) • (B*B)=U.val*((-t) • (C*C))*(U⁻¹).val := by
    rw [he,mul_smul_comm,smul_mul_assoc]
    simp only [←Matrix.mul_assoc,Units.inv_mul_cancel_right]
  rw [hs,evolve,NormedSpace.exp_units_conj,Matrix.trace_mul_cycle,Units.inv_mul,one_mul]
  exact diagonal_sum h.eigenvalues t

variable {K : Type} [Fintype K] [DecidableEq K] {n : ℕ} (G : Covariance n)
  (hg : Holomorphic G) {a : ℝ} (ha : 0<a) {D : Modes K}

include hg ha

theorem log_trace (h : IsHermitian (flatten D)) (hn : ∀ i,h.eigenvalues i≠0) :
    let L := fun t => (spinTrace (evolve ((-t) • (D*D)))-
      ∑ _i : K×Fin 4,Real.exp (-t*a))*parityHeatPhase G.phase t
    IntegrableOn L (Ioi 0) ∧
    (∑ i,(paritySymbol G ((h.eigenvalues i)^2:ℝ)-paritySymbol G a))=
      ((∫ t in Ioi 0,L t : ℝ):ℂ)/2 := by
  intro L
  let f := fun i => heatPair G.phase ((h.eigenvalues i)^2) a
  have he : L=fun t => ∑ i,f i t := by
    funext t
    simp only [L,flat_evolve,spectrum_sum h,f,heatPair,←Finset.sum_sub_distrib,
      Finset.sum_mul]
  have hi (i : K×Fin 4) : IntegrableOn (f i) (Ioi 0) :=
    (heat_pair G.measurable G.bound (sq_pos_of_ne_zero (hn i)) ha).1
  rw [he]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i),Complex.ofReal_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ =>
    heat_symbol (sq_pos_of_ne_zero (hn i)) ha G hg

end UV.ParityFinish
