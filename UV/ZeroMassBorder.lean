import UV.ZeroBorderTaylor
import UV.HeatLinkSourceMatrix

/-! Undo the mass normalization on exactly the spinor rows of
the polynomial border. This leaves the physical massive propagators
in every open and closed word. -/

noncomputable section
open Matrix Polynomial UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders UV.SectorPlane
namespace UV.CellSpectrum

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

theorem border_row_factor (c : ℂ[X]) (A : Matrix J J ℂ[X])
    (U : Matrix E J ℂ[X]) (V : Matrix J E ℂ[X]) :
    (fromBlocks (c • A) (c • V) (-U) 0).det =
      c ^ Fintype.card J * (fromBlocks A V (-U) 0).det := by
  let w := Sum.elim (fun _ : J => c) (fun _ : E => (1:ℂ[X]))
  have he : fromBlocks (c • A) (c • V) (-U) 0 =
      Matrix.of (fun i j => w i * (fromBlocks A V (-U) 0) i j) := by
    ext i j : 1
    rcases i with i|i <;> rcases j with j|j <;> simp [w]
  rw [he,det_mul_column]
  simp [w,Fintype.prod_sum_type]

theorem scaled_border_response (A : ℝ → Matrix J J ℂ) (P : Matrix J J ℂ[X])
    (U : Matrix E J ℂ) (V : Matrix J E ℂ) (c : ℂ) (n : ℕ)
    (h : ∀ i j, Matches n (fun t => A t i j) (C c * P i j)) :
    response (fun t => (fromBlocks (A t) (c • V) (-U) 0).det) n =
      c ^ Fintype.card J * (fromBlocks P (V.map C) (-(U.map C)) 0).det.coeff n := by
  rw [← coeff_C_mul, map_pow,← border_row_factor]
  apply determinant_response
  rintro (i|i) (j|j)
  · exact h i j
  · change Matches n (fun _ => c * V i j) (C c * C (V i j))
    rw [← map_mul]
    exact matches_const _ _
  · change Matches n (fun _ => -U i j) (-C (U i j))
    rw [← map_neg]
    exact matches_const _ _
  · change Matches n (fun _ => 0) 0
    simpa only [map_zero] using matches_const 0 n

variable {b : NormalReciprocalBasis} {L I : Type} [Fintype L] [DecidableEq L] [Fintype I]

def packet (m σ : ℝ) (mode : L → NormalReciprocalLattice b) (u : I → UnitVector OSFourSpace)
    (p : I → NormalReciprocalLattice b) (a : I → ℂ)
    (U : Matrix E (Carrier L) ℂ) (V : Matrix (Carrier L) E ℂ) (n : ℕ) :=
  let B := (C:ℂ→+*ℂ[X]).mapMatrix (inverseBlock m σ mode)
  let K := interaction mode σ u p a n
  ∑ k ∈ Finset.range (n+1), (words (B*K) (U.map C) (B*V.map C) k).coeff (n-k)

theorem packet_response {m : ℝ} (hm : 0 < m) (σ : ℝ) (mode : L → NormalReciprocalLattice b)
    (u : I → UnitVector OSFourSpace) (p : I → NormalReciprocalLattice b) (a : I → ℂ)
    (U : Matrix E (Carrier L) ℂ) (V : Matrix (Carrier L) E ℂ) (n : ℕ)
    (A : ℝ → Matrix (Carrier L) (Carrier L) ℂ)
    (h : ∀ i j, Matches n (fun t => A t i j) (C (m:ℂ)⁻¹ *
      (C (freeBlock m σ mode i j) + X * interaction mode σ u p a n i j))) :
    response (fun t => (fromBlocks (A t) ((m:ℂ)⁻¹ • V) (-U) 0).det) n =
      ((m:ℂ)⁻¹ • freeBlock m σ mode).det * packet m σ mode u p a U V n := by
  let P := (C:ℂ→+*ℂ[X]).mapMatrix (freeBlock m σ mode) +
    (X:ℂ[X]) • interaction mode σ u p a n
  have hh := source_order hm σ mode u p a n (U.map C) (V.map C)
  rw [scaled_border_response A P U V _ n h,Matrix.det_smul,mul_assoc]
  exact congrArg ((m:ℂ)⁻¹ ^ Fintype.card (Carrier L) * ·) hh

end UV.CellSpectrum