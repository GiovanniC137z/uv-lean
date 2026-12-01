import UV.WilsonChargeWickProjectionMarginal
import UV.WilsonWienerChargedLines

/-! Products of charged lines with a uniform Wiener budget in their
independent circulations. A single length integral is used for all lines. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset Set UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
open scoped ENNReal Matrix.Norms.L2Operator

/-- Uniform absolute Fourier budgets of a family of charged spin words on
the physical box. The index `P` allows every external photon routing.
The summed index `K` is the charged circulation or open packet index. -/
def LengthSpinFamilyBound {P K : Type} (F : P→K→Chart→DiracMatrix) : Prop :=
  ∃ D : ℝ≥0∞, D<⊤ ∧ ∀ p,∃ (G : K→Symbol) (B : K→ℝ),
    (∀ k,Represents (B k) (G k)) ∧ (∑' k,ENNReal.ofReal (B k))≤D ∧
    ∀ k h,(∀ j,h j∈Icc (1:ℝ) 2)→G k (lengthPoint h)=F p k h

theorem LengthSpinFamilyBound.mul {P K T : Type} {F : P→K→Chart→DiracMatrix} {G : P→T→Chart→DiracMatrix}
    (hf : LengthSpinFamilyBound F) (hg : LengthSpinFamilyBound G) :
    LengthSpinFamilyBound (fun p (k : K×T) h => F p k.1 h*G p k.2 h) := by
  obtain ⟨A,hA,f⟩ := hf
  obtain ⟨C,hC,g⟩ := hg
  refine ⟨A*C,ENNReal.mul_lt_top hA hC,fun p => ?_⟩
  obtain ⟨U,B,repr,total,read⟩ := f p
  obtain ⟨V,D,repr',total',read'⟩ := g p
  refine ⟨fun k x => U k.1 x*V k.2 x,fun k => B k.1*D k.2,fun k => (repr k.1).product (repr' k.2),?_,
    fun k h box => congrArg₂ (·*·) (read _ _ box) (read' _ _ box)⟩
  have nonneg (k) := (norm_nonneg _).trans ((repr k).bound 0)
  simp_rw [ENNReal.ofReal_mul (nonneg _)]
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul' total total'

/-- Independent charged momenta for a finite ordered set of spin words,
with shared photon labels and physical lengths. -/
theorem LengthSpinFamilyBound.ordered {P : Type} {n : ℕ} {K : Fin n→Type}
    (F : (a : Fin n)→P→K a→Chart→DiracMatrix) (hf : ∀ a,LengthSpinFamilyBound (F a)) :
    LengthSpinFamilyBound (fun p (k : (a : Fin n)→K a) h => (List.ofFn (fun a => F a p (k a) h)).prod) := by
  classical
  choose D fin families using hf
  refine ⟨∏ a,D a,ENNReal.prod_lt_top (fun a _ => fin a),fun p => ?_⟩
  choose G B rep total read using fun a => families a p
  refine ⟨fun k x => (List.ofFn (fun a => G a (k a) x)).prod,fun k => ∏ a,B a (k a),
    fun k => ordered_word _ _ (fun a => rep a (k a)),?_,?_⟩
  · have nb a k := (norm_nonneg _).trans ((rep a k).bound 0)
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun a _ => nb a _)]
    rw [wilson_independent_sums (fun a k => ENNReal.ofReal (B a k))]
    exact prod_le_prod' (fun a _ => total a)
  · intro k h box
    dsimp only
    simp_rw [fun a => read a (k a) h box]

/-- All pair coefficients, all principal one-visit loops, and the full
charged spin family are combined before taking the common length Fourier
coefficient and its norm. -/
theorem physical_family_wick_absolute {K : Type} {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (ρ : Fin 4→ℝ→ℝ) (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (hs : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (r : Fin 4→ℕ) {b : ℕ} (i j : Fin b→Fin 4) (s t ε : Fin b→Bool)
    (F : (Fin b→Frequency)→K→Chart→DiracMatrix) (bound : LengthSpinFamilyBound F)
    (σ : (v : Fin 4)→Fin (r v)→Bool) (q : (Fin b→Frequency)→K→Frequency)
    (keep : (Fin b→Frequency)→K→((v : Fin 4)→Fin (r v)→Frequency)→Bool) :
    let cell := fun H (p : Fin b→Frequency) k x => realSpin (preparedVacuum m w ρ x)*
      (F p k (cellLength x)*((∏ a,cellWickAmplitude H (cellLength x) (i a) (j a) (s a) (t a) (ε a) (p a)) • (1:DiracMatrix)))
    (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k,∑' l : (v : Fin 4)→Fin (r v)→Frequency,
      if keep p k l then ENNReal.ofReal ‖mFourierCoeff (cell H p k) (fun v => signedFrequency v (σ v) (l v) (q p k v))‖*
        ∏ v,∏ a,ENNReal.ofReal ((wilsonPrincipal m w (l v a))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ := by
  classical
  intro cell
  obtain ⟨D,fin,f⟩ := bound
  choose G B rep total read using f
  have eq H p k x : realSpin (preparedVacuum m w ρ x)*
      (G p k x*((∏ a,cellWickAmplitude H (cellLength x) (i a) (j a) (s a) (t a) (ε a) (p a)) • (1:DiracMatrix)))=cell H p k x := by
    by_cases box : ∀ v,cellLength x v∈Icc (1:ℝ) 2
    · have atCell := read p k (cellLength x) box
      rw [(cell_read x).2] at atCell
      rw [atCell]
    · push_neg at box
      obtain ⟨v,hv⟩ := box
      have z : ρ v (cellLength x v)=0 := Function.notMem_support.mp (fun hh => hv (hs v hh))
      have zero : preparedVacuum m w ρ x=0 := by unfold preparedVacuum; rw [prod_eq_zero (mem_univ v) z,zero_mul]
      simp [cell,zero,realSpin]
  have full := mixed_wick_length_budget hm hw hd ρ sm hs r i j s t ε G B rep fin total σ q keep
  simpa only [eq] using full

end UV.WilsonCharge
