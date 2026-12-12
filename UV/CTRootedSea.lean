import UV.CTRootedPreparation

/-! Simultaneous preparation of the entire filled subspace. The
energy-shifted pulses have exactly the identity mixed Gram matrix
against the occupied basis for every time, including time zero. -/

noncomputable section
open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace

namespace UV.SectorPlane.GradedHopping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "slotOp" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
local notation "Slot" => EuclideanSpace ℂ ι

abbrev Filled (A : GradedHopping ι) (m : ℝ) :=
  {j : ι // (A.hamiltonian_hermitian m).eigenvalues j < 0}

def filledSlot (A : GradedHopping ι) (m : ℝ) (j : A.Filled m) : Slot :=
  (A.hamiltonian_hermitian m).eigenvectorBasis j.val

theorem filled_orthogonal (A : GradedHopping ι) {m : ℝ} (i : A.Filled m)
    {d : ℝ} (hd : 0 < d) (w : Slot) (hw : slotOp (A.hamiltonian m) w = d • w) :
    ⟪A.filledSlot m i,w⟫_ℂ = 0 := by
  let h := A.hamiltonian_hermitian m
  let v := A.filledSlot m i
  let e := h.eigenvalues i
  have hv : slotOp (A.hamiltonian m) v = (e:ℂ) • v := by
    rw [Complex.coe_smul]
    apply WithLp.ofLp_injective
    exact h.mulVec_eigenvectorBasis i
  have hs := (isHermitian_iff_isSymmetric.mp h) v w
  change ⟪slotOp (A.hamiltonian m) v,w⟫_ℂ = ⟪v,slotOp (A.hamiltonian m) w⟫_ℂ at hs
  rw [hv,hw,←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hs
  have hne : (e:ℂ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show e ≠ d from (lt_trans i.property hd).ne))
  exact (mul_eq_zero.mp (show ((e:ℂ)-d)*⟪v,w⟫_ℂ = 0 by rw [sub_mul,hs,sub_self])).resolve_left hne

/-- Onsite negative-slot data, exact Euclidean time evolution, long
preparation limit, and nonvanishing occupied wedge in a single theorem. -/
theorem filled_preparation (A : GradedHopping ι) {m : ℝ} (hm : 0 < m) :
    ∃ p : A.Filled m → ℝ → Slot,
      (∀ j, slotOp A.beta (p j 0) = -p j 0) ∧
      (∀ j t, HasDerivAt (p j)
        (-slotOp (A.hamiltonian m) (p j t) - |(A.hamiltonian_hermitian m).eigenvalues j| • p j t) t) ∧
      (∀ j, Tendsto (p j) atTop (𝓝 (A.filledSlot m j))) ∧
      ∀ t, (Matrix.of (fun i j : A.Filled m => ⟪A.filledSlot m i,p j t⟫_ℂ)).det = 1 := by
  choose p hb _ hp hh ht using fun j : A.Filled m => A.prepared_direction hm j
  have hs (j : A.Filled m) : energySign ((A.hamiltonian_hermitian m).eigenvalues j) = -1 :=
    if_neg (not_lt.mpr j.property.le)
  refine ⟨p,fun j => ?_,fun j t => ?_,ht,fun t => ?_⟩
  · simpa only [hs j,neg_one_smul] using hb j
  · simpa only [hs j,neg_one_smul] using hp j t
  have ho (i j : A.Filled m) : ⟪A.filledSlot m i,p j t - A.filledSlot m j⟫_ℂ = 0 := by
    apply A.filled_orthogonal i (abs_pos.mpr j.property.ne)
    have h := hh j t
    simp only [hs j,one_smul,neg_smul,neg_inj] at h
    exact h
  have he : (Matrix.of (fun i j : A.Filled m => ⟪A.filledSlot m i,p j t⟫_ℂ)) = 1 := by
    ext i j
    have h := ho i j
    rw [inner_sub_right,sub_eq_zero] at h
    rw [Matrix.of_apply,h,Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp [filledSlot,inner_self_eq_norm_sq_to_K]
    · rw [if_neg hij]
      exact (A.hamiltonian_hermitian m).eigenvectorBasis.orthonormal.2 (fun h => hij (Subtype.ext h))
  rw [he,Matrix.det_one]

end UV.SectorPlane.GradedHopping
