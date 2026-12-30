import UV.TemporalShift

/-! Every nonzero charge has a surviving shifted pole, even if all equal-level blocks vanish. -/

noncomputable section
open Complex Filter Matrix Set
open scoped Topology Matrix
namespace UV.TemporalResidues
variable {d : ℕ} {S : Type*} {ν : ℝ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ


theorem imaginary_sum (e : Fin d → ℝ) (Q : Mat) (ν E : ℝ) :
    ν*(shiftedResidue e Q ν E).im =
    ∑ b∈levels e,chargeInclusiveSquare (temporalEnergyProjection e E*Q*temporalEnergyProjection e b)*
      ν^2/normSq ((b:ℂ)-E-I*ν) := by
  rw [shiftedResidue,Complex.im_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [weight,Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,
    Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem survives (e : Fin d → ℝ) {Q : Mat} (hQ : Q ≠ 0) (hn : ν ≠ 0) :
    ∃ E∈levels e,0<ν*(shiftedResidue e Q ν E).im := by
  obtain ⟨i,j,he⟩ : ∃ i j,Q i j≠0 := by
    by_contra! h
    apply hQ
    ext i j
    exact h i j
  have mem (k : Fin d) : e k ∈ levels e := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨e i,mem i,?_⟩
  rw [imaginary_sum]
  have hp (A : Mat) : 0≤chargeInclusiveSquare A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  apply Finset.sum_pos' (fun _ _ => div_nonneg (mul_nonneg (hp _) (sq_nonneg _)) (normSq_nonneg _))
  refine ⟨e j,mem j,div_pos (mul_pos ?_ (sq_pos_of_ne_zero hn))
    (normSq_pos.mpr (shifted_ne hn _ _))⟩
  let A := temporalEnergyProjection e (e i)*Q*temporalEnergyProjection e (e j)
  have ha : A i j = Q i j := by simp [A,temporalEnergyProjection,Matrix.mul_diagonal,Matrix.diagonal_mul]
  apply Finset.sum_pos' (fun i' _ => Finset.sum_nonneg fun j' _ => normSq_nonneg (A i' j'))
  refine ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun j' _ => normSq_nonneg (A i j'))
    ⟨j,Finset.mem_univ _,normSq_pos.mpr (ha.trans_ne he)⟩

theorem locked_residue (ε : ChargePlane S → Fin d → ℝ)
    (C Q : ChargePlane S → Mat) (plane : ChargePlane S) (hQ : Q plane≠0) (hn : ν≠0) :
    let e := ε plane
    ∃ E∈levels e,0<ν*(shiftedResidue e (Q plane) ν E).im ∧
      Tendsto (fun t : ℂ => t*shifted e (C plane) (Q plane) ν (t-E-(temporalCarrierFrequency ν).1))
        (𝓝[≠] 0) (𝓝 (-shiftedResidue e (Q plane) ν E)) ∧
      ¬∀ᶠ t : ℂ in 𝓝[≠] 0, shifted e (C plane) (Q plane) ν (t-E-(temporalCarrierFrequency ν).1) = 0 := by
  intro e
  obtain ⟨E,hE,h⟩ := survives e hQ hn
  have H := residue e (C plane) (Q plane) hn E
  refine ⟨E,hE,h,H,?_⟩
  intro hz
  have he : (fun t : ℂ => t*shifted e (C plane) (Q plane) ν (t-E-I*ν)) =ᶠ[𝓝[≠] 0]
      (fun _ => (0:ℂ)) := by
    filter_upwards [hz] with t ht
    exact (congrArg (t*·) ht).trans (mul_zero _)
  have hi := neg_eq_zero.mp (tendsto_nhds_unique (H.congr' he) tendsto_const_nhds)
  simp [hi] at h

end UV.TemporalResidues
