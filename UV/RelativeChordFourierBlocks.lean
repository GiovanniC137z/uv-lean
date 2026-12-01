import UV.RelativeChordFourierOperator

/-! Fourier columns and the massive Hilbert–Schmidt bound for the same
relative Wilson spin kernel that occurs in the position-space trace. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical
open UV.SectorPlane.WilsonKernel
open scoped ComplexInnerProductSpace ComplexConjugate

def relativeFourierBlock {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (l k : TorusMode) : DiracMatrix :=
  fun i j => inner ℂ (cellMode (boxBasis hd) (boxMomentum d l))
    (operator (cellVolume (boxBasis hd)) (relativeSquareKernel (boxBasis hd) hs e hA i j)
      (cellMode (boxBasis hd) (boxMomentum d k)))

/-- The coefficients are double cell integrals of the original
endpoint against the outgoing conjugate and incoming normalized wave. -/
theorem relative_chord_fourier_entry {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (l k : TorusMode) (i j : Fin 4) :
    let b := boxBasis hd
    let μ := cellVolume b
    relativeFourierBlock hd hs e hA l k i j = ∫ x, conj (normalizedWave b (boxMomentum d l) x)*
      (∫ y,relativeChordEndpoint b σ e A x y (i,j)*normalizedWave b (boxMomentum d k) y ∂μ) ∂μ := by
  intro b μ
  rw [relativeFourierBlock,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cellMode_coe b (boxMomentum d l),operator_coe μ (relativeSquareKernel b hs e hA i j)
    (cellMode b (boxMomentum d k))] with x hl ho using
    (by rw [hl,ho,RCLike.inner_apply,mul_comm]; congr 1
        apply integral_congr_ae
        filter_upwards [cellMode_coe b (boxMomentum d k)] with y hy
        simp only [hy,relativeSquareKernel])

private def spinBudget (f : Fin 4 → Fin 4 → ℝ) := ∑ i,∑ j,f i j

private theorem spin_budget_diag {I : Type*} (f : Fin 4 → Fin 4 → I → ℝ) (hs : ∀ i j,Summable (f i j)) :
    Summable (fun k => spinBudget (fun i j => f i j k)) ∧
      (∑' k,spinBudget (fun i j => f i j k)) = spinBudget (fun i j => ∑' k,f i j k) := by
  have row i : Summable (fun k => ∑ j,f i j k) := summable_sum (fun j _ => hs i j)
  refine ⟨summable_sum (fun i _ => row i),?_⟩
  unfold spinBudget
  rw [Summable.tsum_finsetSum (fun i _ => row i)]
  exact Finset.sum_congr rfl fun i _ => Summable.tsum_finsetSum (fun j _ => hs i j)

private theorem spin_budget_le (f g : Fin 4 → Fin 4 → ℝ) (h : ∀ i j,f i j≤g i j) :
    spinBudget f ≤ spinBudget g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

private theorem spin_budget_const (c : ℝ) : spinBudget (fun _ _ => c)=16*c := by
  simp [spinBudget]; ring

/-- Uniform per-column and total square estimates on the actual Wilson
Fourier matrix in the entire cubic lattice. All four incoming and
outgoing spin indices participate in their respective sums. -/
theorem relative_chord_fourier_columns {d : ℝ} (hd : 0<d) :
    ∃ B : ℝ, 0<B ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : OSFourSpace → OSFourSpace} (hA : Continuous A),
      let Y := relativeFourierBlock hd hs e hA
      let M := fun k => ∑' l, chargeInclusiveSquare (Y l k)
      (∀ k, Summable fun l => chargeInclusiveSquare (Y l k)) ∧
        (∀ k,M k≤16*(4*Gamma (5/2))^2/σ^2) ∧ Summable M ∧ (∑' k,M k) ≤ B/σ^6 := by
  let b := boxBasis hd
  obtain ⟨B,hB,H⟩ := relative_chord_kernel_mass b
  refine ⟨16*B,by positivity,?_⟩
  intro σ hs e A hA Y M
  let u := fun k => cellMode b (boxMomentum d k)
  have hu : Orthonormal ℂ u := relative_chord_box_orthonormal hd
  let K := relativeSquareKernel b hs e hA
  let f := fun i j k => operator (cellVolume b) (K i j) (u k)
  let F := fun i j k => ‖f i j k‖^2
  let E := fun k => spinBudget (fun i j => F i j k)
  let h := fun i j k l => ‖inner ℂ (u l) (f i j k)‖^2
  have cols (k l) : chargeInclusiveSquare (Y l k)=spinBudget (fun i j => h i j k l) := by
    simp only [Y,relativeFourierBlock,chargeInclusiveSquare,Complex.sq_norm,spinBudget,h,f,u,K,b]
  have parts (k) := spin_budget_diag (fun i j => h i j k) (fun i j => hu.inner_products_summable (f i j k))
  have col (k) : M k ≤ E k := by
    simp only [M,cols,(parts k).2,E]
    exact spin_budget_le _ _ fun i j => hu.tsum_inner_products_le (f i j k)
  have op i j := square_kernel_family (cellVolume b) (K i j) u hu
  have full := spin_budget_diag F (fun i j => (op i j).1)
  have sm : Summable M := full.1.of_nonneg_of_le (fun k => tsum_nonneg fun l =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) col
  refine ⟨fun k => by simp only [cols]; exact (parts k).1,fun k => (col k).trans ?_,sm,(sm.tsum_le_tsum col full.1).trans ?_⟩
  · apply (spin_budget_le _ _ (fun i j => relative_chord_kernel_column b hs e hA i j (boxMomentum d k))).trans_eq
    rw [spin_budget_const]; ring
  · rw [show (∑' k,E k)=_ from full.2]
    apply (spin_budget_le _ _ (fun i j => (op i j).2.trans (H σ hs e hA i j))).trans_eq
    rw [spin_budget_const]; ring

/-- Multiplying each incoming spin block by the actual massive free
Dirac propagator gives squared Hilbert–Schmidt cost O(σ⁻⁴), uniformly
in the continuous Wilson field and real charge on this fixed box. -/
theorem relative_chord_fourier_hilbert_schmidt {d m : ℝ} (hd : 0<d) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : OSFourSpace → OSFourSpace} (hA : Continuous A),
      let H := fun j k => chargeInclusiveSquare (relativeFourierBlock hd hs e hA j k*freeDiracPropagator m (boxMomentum d k))
      (∀ k,Summable fun j => H j k) ∧ Summable (fun k => ∑' j,H j k) ∧
        (∑' k,∑' j,H j k) ≤ C/σ^4 := by
  obtain ⟨B,hB,cols⟩ := relative_chord_fourier_columns hd
  let D := 16*(4*Gamma (5/2))^2
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨D/m^2+80*D/d^4+B,by positivity,?_⟩
  intro σ hs e A hA
  obtain ⟨sc,hc,st,ht⟩ := cols σ hs e hA
  exact relative_chord_spin_sum hm hd hs hD _ sc hc st ht

end UV.RelativeSoft
