import UV.HeatLinkSourceMatrix
import UV.ContinueRoughCurvatureCycles

/-! The Taylor coefficient in a specific charged row and column and the
finite spin contractions in its closed and open matrix products. -/
noncomputable section
open Classical Finset Polynomial Matrix UV.SectorPlane
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.ElectricOrders

theorem source_matrix_entry {b : NormalReciprocalBasis} {I L : Type} [Fintype I] [Fintype L] [DecidableEq L]
    (mode : L→NormalReciprocalLattice b) (m σ : ℝ) (u : I→UnitVector OSFourSpace)
    (p : I→NormalReciprocalLattice b) (a : I→ℂ) {n q : ℕ} (hq : q<n) (l k : Carrier L) :
    (((C.mapMatrix (inverseBlock m σ mode)*interaction mode σ u p a n) l k).coeff q) =
      ((q+1).factorial:ℂ)⁻¹ * ∑ s : Fin (q+1)→I, if frequency p (mode k.2) s=mode l.2 then
        (∏ j,a (s j)) * ((propagator m σ (mode l.2))*chord σ u p (mode k.2) s) l.1 k.1 else 0 := by
  rw [left_free,Polynomial.finset_sum_coeff]
  simp only [coeff_C_mul,interaction_coeff _ _ _ _ _ _ _ hq]
  let H := hop σ u p a (q+1) (mode l.2) (mode k.2)
  let B := propagator m σ (mode l.2)
  have linear :
      (∑ j,B l.1 j*(((q+1).factorial:ℂ)⁻¹*H j k.1))=((q+1).factorial:ℂ)⁻¹*(B*H) l.1 k.1 := by
    rw [Matrix.mul_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro _ _
    ring
  rw [linear]
  congr 1
  simp only [H,hop,Finset.mul_sum,Matrix.sum_apply]
  apply sum_congr rfl
  intro s _
  split_ifs <;> simp [B]

theorem closed_spin {n : ℕ} (H : Fin (n+1)→DiracMatrix) :
    (normalOrderedWord H).trace=∑ spins : Fin (n+1)→Fin 4,∏ i,H i (spins i) (spins (i+1)) :=
  UV.RoughCurvature.cycle_trace_formula H

theorem open_spin {n : ℕ} (H : Fin n→DiracMatrix) (S : DiracMatrix) (i j : Fin 4) :
    (normalOrderedWord H*S) i j = ∑ q : Fin n→Fin 4,∏ a : Fin (n+1),
      Fin.snoc (α:=fun _ => DiracMatrix) H S a (UV.RoughCurvature.edgePath i q j a.castSucc) (UV.RoughCurvature.edgePath i q j a.succ) := by
  have eq : (List.ofFn (Fin.snoc (α:=fun _ => DiracMatrix) H S)).prod=normalOrderedWord H*S := by
    rw [List.ofFn_succ' (Fin.snoc (α:=fun _ => DiracMatrix) H S)]
    simp [normalOrderedWord,List.concat_eq_append]
  rw [←eq]
  exact UV.RoughCurvature.matrix_path_formula _ _ _

private theorem one_free_det {m : ℝ} (hm : 0<m) (σ : ℝ) (v : OSFourSpace) :
    ((m:ℂ)⁻¹ • freeSymbol m σ v).det=(((1+‖v‖^2/m^2*Real.exp (-2*σ^2*‖v‖^2))^2:ℝ):ℂ) := by
  let w := Real.exp (-(σ^2*‖v‖^2)) • v
  have eq : freeSymbol m σ v=freeDiracSymbol m w := by
    change _ = compressedCliffordVertex w+(m:ℂ) • (1:DiracMatrix)
    rw [freeSymbol,add_comm]
    exact congrArg (· + (m:ℂ) • (1:DiracMatrix)) (map_smul compressedCliffordVertex _ _).symm
  rw [eq,Matrix.det_smul,Fintype.card_fin,freeDiracSymbol_det]
  dsimp only [w]
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,←Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  push_cast
  rw [show (2:ℂ)* -((σ:ℂ)^2*(‖v‖:ℂ)^2)= -2*(σ:ℂ)^2*(‖v‖:ℂ)^2 by ring]
  field_simp [Complex.ofReal_ne_zero.mpr hm.ne']
  ring

/-- The same mass-normalized zero-field matrix gives each finite product
in the common free determinant. -/
theorem finite_free_det {b : NormalReciprocalBasis} {L : Type} [Fintype L] [DecidableEq L]
    (mode : L→NormalReciprocalLattice b) {m : ℝ} (hm : 0<m) (σ : ℝ) :
    ((m:ℂ)⁻¹ • freeBlock m σ mode).det = ∏ l,(((1+‖(mode l:OSFourSpace)‖^2/m^2*
      Real.exp (-2*σ^2*‖(mode l:OSFourSpace)‖^2))^2:ℝ):ℂ) := by
  let f := fun l => freeSymbol m σ (mode l)
  calc
    _ = (Matrix.blockDiagonal ((m:ℂ)⁻¹ • f)).det :=
      congrArg Matrix.det (Matrix.blockDiagonal_smul (m:ℂ)⁻¹ f).symm
    _ = ∏ l,((m:ℂ)⁻¹ • f l).det := Matrix.det_blockDiagonal ((m:ℂ)⁻¹ • f)
    _ = _ := prod_congr rfl (fun l _ => one_free_det hm σ (mode l))

end UV.HeatLinkMarks.ElectricOrders
