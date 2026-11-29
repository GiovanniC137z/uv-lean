import UV.ContinueOrderedTorusSlab
import UV.ContinueCompressedModesFockWick

/-! The open two-slot inverse and its endpoint contractions. The zero-hop
term is the actual signed diagonal onsite propagation; every further term
adds one instance of the instantaneous spatial Wilson operator. -/

noncomputable section
open MeasureTheory Matrix
open scoped ComplexInnerProductSpace
namespace UV.SectorPlane.OrderedOpenSlab
variable (G : OrderedOpenSlab)
abbrev twoSlots := G.space × G.space

def diagonalOnsite : G.twoSlots →L[ℂ] G.twoSlots := (G.onsite true).prodMap (G.onsite false)

def offDiagonalHop : G.twoSlots →L[ℂ] G.twoSlots :=
  ((G.hop.comp (ContinuousLinearMap.snd ℂ G.space G.space)).prod
    (G.hop.adjoint.comp (ContinuousLinearMap.fst ℂ G.space G.space)))

theorem diagonal_bound : ‖G.diagonalOnsite‖ ≤ 1/G.m := by
  apply G.diagonalOnsite.opNorm_le_bound (one_div_nonneg.mpr G.mass.le)
  intro f
  change max ‖G.onsite true f.1‖ ‖G.onsite false f.2‖ ≤ _
  apply max_le
  · exact ((G.onsite true).le_opNorm _).trans (mul_le_mul (G.onsite_bound _) (le_max_left _ _) (norm_nonneg _) (one_div_nonneg.mpr G.mass.le))
  · exact ((G.onsite false).le_opNorm _).trans (mul_le_mul (G.onsite_bound _) (le_max_right _ _) (norm_nonneg _) (one_div_nonneg.mpr G.mass.le))

theorem off_diagonal_bound : ‖G.offDiagonalHop‖ ≤ |G.g| := by
  apply G.offDiagonalHop.opNorm_le_bound (abs_nonneg _)
  intro f
  change max ‖G.hop f.2‖ ‖G.hop.adjoint f.1‖ ≤ _
  apply max_le
  · exact (G.hop.le_opNorm _).trans (mul_le_mul G.hop_bound (le_max_right _ _) (norm_nonneg _) (abs_nonneg _))
  · exact (G.hop.adjoint.le_opNorm _).trans (mul_le_mul
      ((ContinuousLinearMap.adjoint.norm_map G.hop).le.trans G.hop_bound) (le_max_left _ _) (norm_nonneg _) (abs_nonneg _))

/-- The full open Green operator on both slots, with the onsite interval
on the right exactly as in the endpoint-source bilinear. -/
def green : G.twoSlots →L[ℂ] G.twoSlots :=
  Ring.inverse (1+G.diagonalOnsite*G.offDiagonalHop) * G.diagonalOnsite

def openWord (n : ℕ) : G.twoSlots →L[ℂ] G.twoSlots :=
  (-(G.diagonalOnsite*G.offDiagonalHop))^n * G.diagonalOnsite

theorem open_word_zero : G.openWord 0 = G.diagonalOnsite := by simp [openWord]

theorem open_word_bound (n : ℕ) : ‖G.openWord n‖ ≤ (|G.g| /G.m)^n/G.m := by
  let V := -(G.diagonalOnsite*G.offDiagonalHop)
  have hv : ‖V‖ ≤ |G.g| /G.m := by
    rw [show ‖V‖ = ‖G.diagonalOnsite*G.offDiagonalHop‖ from norm_neg _]
    exact (norm_mul_le _ _).trans ((mul_le_mul G.diagonal_bound G.off_diagonal_bound
      (norm_nonneg _) (one_div_nonneg.mpr G.mass.le)).trans_eq (by ring))
  have hn : ‖V^n‖ ≤ (|G.g| /G.m)^n := by
    cases n with
    | zero => simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := G.twoSlots))
    | succ k => exact (norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) hv _)
  exact (norm_mul_le (V^n) G.diagonalOnsite).trans ((mul_le_mul hn G.diagonal_bound
    (norm_nonneg _) (pow_nonneg (div_nonneg (abs_nonneg _) G.mass.le) _)).trans_eq (by ring))

theorem open_inverse_series (hg : 2*|G.g| < G.m) :
    IsUnit (1+G.diagonalOnsite*G.offDiagonalHop) ∧
    (1+G.diagonalOnsite*G.offDiagonalHop)*G.green = G.diagonalOnsite ∧
    HasSum G.openWord G.green ∧ Summable (fun n => ‖G.openWord n‖) := by
  let V := -(G.diagonalOnsite*G.offDiagonalHop)
  have hq : |G.g| /G.m < 1 := (div_lt_one G.mass).mpr (by linarith [abs_nonneg G.g])
  have hv : ‖V‖ < 1 := by
    change ‖- _‖ < 1
    rw [norm_neg]
    exact (norm_mul_le _ _).trans_lt ((mul_le_mul G.diagonal_bound G.off_diagonal_bound (norm_nonneg _)
      (one_div_nonneg.mpr G.mass.le)).trans_lt (by simpa [div_eq_mul_inv,mul_comm] using hq))
  have hu : IsUnit (1+G.diagonalOnsite*G.offDiagonalHop) := by simpa [V] using isUnit_one_sub_of_norm_lt_one hv
  refine ⟨hu,?_,?_,?_⟩
  · rw [green,←mul_assoc,Ring.mul_inverse_cancel _ hu,one_mul]
  · have h := (hasSum_geom_series_inverse V hv).mul_right G.diagonalOnsite
    simpa [V,green,openWord] using h
  · exact ((summable_geometric_of_lt_one (div_nonneg (abs_nonneg _) G.mass.le) hq).div_const G.m).of_nonneg_of_le
      (fun _ => norm_nonneg _) (G.open_word_bound)

/-- The normalized alternating endpoint correlations are genuine Fock
vacuum contractions on the exterior algebra of the two-slot Hilbert
space. Their signed Wick pair weights are the same full open inverse.
Rows and columns may have arbitrary fixed endpoint labels. -/
theorem endpoint_wick {J : Type*} (r : J → Module.Dual ℂ G.twoSlots) (s : J → G.twoSlots)
    (w : List (UV.FermionWick.Block J)) :
    UV.FermionWick.vacuum (UV.FermionWick.state (fun j => G.green (s j)) r w) =
      ((UV.FermionWick.matchings (UV.FermionWick.slots w).length w).map
        (UV.FermionWick.amplitude (fun i j => r i (G.green (s j))))).sum :=
  UV.FermionWick.vacuum_wick _ _ _ _ le_rfl

end UV.SectorPlane.OrderedOpenSlab
