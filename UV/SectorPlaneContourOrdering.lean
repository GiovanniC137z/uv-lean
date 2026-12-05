import UV.ContinuationSectorPlane
import UV.RevisionSourceOrdering
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Prod

/-! Signed carrier order and physical contour order on a common locked copy. -/
noncomputable section

open MeasureTheory
namespace UV.SectorPlane

/-- Symmetric equal-coordinate convention on regular products. -/
def contourStep (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then 0 else 1 / 2

theorem contourStep_opposite (t : ℝ) : contourStep (-t) = 1 - contourStep t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [contourStep, h, h.not_gt]
  · norm_num [contourStep]
  · simp [contourStep, h, h.not_gt]

/-- The carrier evolution implementing the indicated physical contour order. -/
def Sector.contourBranch : Sector → Evolution → Evolution
  | .N, α => α
  | .A, .ascending => .descending
  | .A, .descending => .ascending

variable {E : Type*} [NormedAddCommGroup E]

theorem Plane.contour_branch_side (d : Plane E) (α : Evolution) :
    d.eta (d.s.contourBranch α) = evolutionSign α := by
  unfold Plane.eta
  cases d.s <;> cases α <;> norm_num [Sector.contourBranch, sectorSign, evolutionSign]

section Products
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- An actual ordered operator product. The exchange factor is one for
bosons and minus one for two odd fields. -/
def carrierOrderedProduct (t κ : ℝ) (u v : A) : A :=
  if 0 < t then u * v else if t < 0 then κ • (v * u)
  else (1 / 2 : ℝ) • (u * v + κ • (v * u))

theorem carrier_ordered_step (t κ : ℝ) (u v : A) :
    carrierOrderedProduct t κ u v =
      contourStep t • (u * v) + contourStep (-t) • (κ • (v * u)) := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [carrierOrderedProduct, contourStep, h, h.not_gt]
  · simp [carrierOrderedProduct, contourStep, smul_add]
  · simp [carrierOrderedProduct, contourStep, h, h.not_gt]

/-- Both signed-carrier formulas after pulling the endpoints back through
the affine embedding with its fixed unit vector. -/
theorem Plane.signed_carrier_orderers [InnerProductSpace ℝ E] (d : Plane E)
    (ε : Evolution) (X Y κ : ℝ) (x y : Spatial) (u v : A) :
    carrierOrderedProduct (evolutionSign ε *
      (d.centeredGT (d.embedGTL X x).1 - d.centeredGT (d.embedGTL Y y).1)) κ u v =
    contourStep (evolutionSign ε * (X - Y)) • (u * v) +
      contourStep (evolutionSign ε * (Y - X)) • (κ • (v * u)) := by
  rw [d.centered_embed, d.centered_embed, carrier_ordered_step]
  rw [show -(evolutionSign ε * (X - Y)) = evolutionSign ε * (Y - X) by ring]

/-- An ordered product in the physical GT coordinate uses the carrier
branch determined jointly by the contour orientation and the sector. -/
theorem Plane.contour_order_eq_carrier (d : Plane E) (α : Evolution)
    (X Y κ : ℝ) (u v : A) :
    carrierOrderedProduct (evolutionSign α * (d.orientedGT X - d.orientedGT Y)) κ u v =
    carrierOrderedProduct (evolutionSign (d.s.contourBranch α) * (X - Y)) κ u v := by
  unfold Plane.orientedGT
  cases d.s <;> cases α <;> simp [sectorSign, evolutionSign, Sector.contourBranch] <;> congr 1 <;> ring

/-- Evaluation in one state yields all four bosonic components and their
sum, including equal GT. A state only enters through its real linearity. -/
theorem Plane.bosonic_contour_components (d : Plane E) (X Y : ℝ) (u v : A)
    (state : A →ₗ[ℝ] ℂ) :
    let t := d.orientedGT X - d.orientedGT Y
    let Wgt := state (u * v)
    let Wlt := state (v * u)
    let Gpp := state (carrierOrderedProduct t 1 u v)
    let Gmm := state (carrierOrderedProduct (-t) 1 u v)
    Gpp = contourStep t • Wgt + contourStep (-t) • Wlt ∧
    Gmm = contourStep (-t) • Wgt + contourStep t • Wlt ∧
    Gpp + Gmm = Wgt + Wlt := by
  dsimp only
  simp only [carrier_ordered_step, one_smul, map_add, map_smul, neg_neg]
  refine ⟨trivial, trivial, ?_⟩
  rw [contourStep_opposite]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- A common linear smearing or distributional extension preserves the
contour sum whenever the two orderings have complementary step actions. -/
theorem paired_contour_components {V B : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup B] [Module ℝ B] (pair : V →ₗ[ℝ] B) (θ : V →ₗ[ℝ] V) (gt lt : V) :
    pair (θ gt + (lt - θ lt)) + pair ((gt - θ gt) + θ lt) = pair gt + pair lt := by
  simp only [map_add, map_sub]
  abel

/-- GT ordering after the two Wightman functions have been separately
smeared, minus smearing the already ordered function. The source bracket
is the state applied to the operator commutator. -/
theorem Plane.contour_transfer_commutator {S : Type*} [MeasurableSpace S]
    (d : Plane E) (μ : Measure S) (time : S → ℝ) (X Y : ℝ)
    (Kx Ky : S → ℝ) (χ : S → A) (state : A →ₗ[ℝ] ℂ)
    (hgt : Integrable (fun z : S × S =>
      ((Kx z.1 * Ky z.2 : ℝ) : ℂ) * state (χ z.1 * χ z.2)) (μ.prod μ))
    (hlt : Integrable (fun z : S × S =>
      ((Kx z.1 * Ky z.2 : ℝ) : ℂ) * state (χ z.2 * χ z.1)) (μ.prod μ))
    (hin : Integrable (fun z : S × S =>
      ((Kx z.1 * Ky z.2 : ℝ) : ℂ) * state (carrierOrderedProduct
        (d.orientedGT (time z.1) - d.orientedGT (time z.2)) 1 (χ z.1) (χ z.2))) (μ.prod μ)) :
    let t := d.orientedGT X - d.orientedGT Y
    let s := fun z : S × S => d.orientedGT (time z.1) - d.orientedGT (time z.2)
    let k := fun z : S × S => ((Kx z.1 * Ky z.2 : ℝ) : ℂ)
    (contourStep t : ℂ) * (∫ z, k z * state (χ z.1 * χ z.2) ∂(μ.prod μ)) +
      (contourStep (-t) : ℂ) * (∫ z, k z * state (χ z.2 * χ z.1) ∂(μ.prod μ)) -
      (∫ z, k z * state (carrierOrderedProduct (s z) 1 (χ z.1) (χ z.2)) ∂(μ.prod μ)) =
    ∫ z, k z * ((contourStep t - contourStep (s z) : ℝ) : ℂ) *
      state (χ z.1 * χ z.2 - χ z.2 * χ z.1) ∂(μ.prod μ) := by
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hgt.const_mul _) (hlt.const_mul _),
    ← integral_sub (f := fun z : S × S => (contourStep (d.orientedGT X - d.orientedGT Y) : ℂ) *
      (((Kx z.1 * Ky z.2 : ℝ) : ℂ) * state (χ z.1 * χ z.2)) +
      (contourStep (-(d.orientedGT X - d.orientedGT Y)) : ℂ) *
      (((Kx z.1 * Ky z.2 : ℝ) : ℂ) * state (χ z.2 * χ z.1))) ((hgt.const_mul (contourStep (d.orientedGT X - d.orientedGT Y) : ℂ)).add
      (hlt.const_mul (contourStep (-(d.orientedGT X - d.orientedGT Y)) : ℂ))) hin]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [carrier_ordered_step, one_smul, map_add, map_smul, map_sub, contourStep_opposite,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

end Products

/-- For genuinely Bochner-smeared operators in a complete normed algebra,
Fubini gives the Wightman pairing used in the commutator identity. -/
theorem smeared_wightman_product {S A : Type*} [MeasurableSpace S] [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (μ : Measure S) [SFinite μ]
    (Kx Ky : S → ℝ) (χ : S → A) (state : A →L[ℝ] ℂ)
    (hx : Integrable (fun u => Kx u • χ u) μ) (hy : Integrable (fun v => Ky v • χ v) μ) :
    state ((∫ u, Kx u • χ u ∂μ) * (∫ v, Ky v • χ v ∂μ)) =
      ∫ z : S × S, ((Kx z.1 * Ky z.2 : ℝ) : ℂ) * state (χ z.1 * χ z.2) ∂(μ.prod μ) := by
  have he : (∫ z : S × S, (Kx z.1 • χ z.1) * (Ky z.2 • χ z.2) ∂(μ.prod μ)) =
      (∫ u, Kx u • χ u ∂μ) * (∫ v, Ky v • χ v ∂μ) := by
    rw [integral_prod _ (hx.mul_prod hy)]
    simp_rw [integral_const_mul_of_integrable hy]
    exact integral_mul_const_of_integrable hx
  rw [← he, ← state.integral_comp_comm (hx.mul_prod hy)]
  simp only [smul_mul_smul_comm, map_smul, Complex.real_smul]

/-- A deterministic transfer reversing two GT slices. In the vector state
at the first basis vector, two Hermitian Pauli operators give a nonzero
discrepancy between ordering after transfer and transferring the order. -/
theorem reversed_slice_pauli_discrepancy :
    let u : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let v : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    (carrierOrderedProduct 1 1 u v) 0 0 - (carrierOrderedProduct (-1) 1 u v) 0 0 =
      2 * Complex.I ∧ (2 * Complex.I ≠ 0) := by
  norm_num [carrierOrderedProduct, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The same discrepancy for a single real transfer kernel on two slices.
Its rows exchange the two endpoints before the fields are ordered. -/
theorem two_slice_transfer_witness :
    let χ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0]]
    let K := fun i j : Fin 2 => if i = j then (0 : ℝ) else 1
    let ψ := fun i => ∑ j, K i j • χ j
    (carrierOrderedProduct 1 1 (ψ 1) (ψ 0)) 0 0 -
      ∑ u, ∑ v, ((K 1 u * K 0 v : ℝ) : ℂ) *
        (carrierOrderedProduct ((u.val : ℝ) - (v.val : ℝ)) 1 (χ u) (χ v)) 0 0 =
      2 * Complex.I := by
  norm_num [Fin.sum_univ_two, carrierOrderedProduct, Matrix.mul_apply]
  ring

/-- Equal unitary sources normalize the finite-dimensional state trace.
Only the left-unitarity identity and trace normalization are needed. -/
theorem contour_equal_source_trace {n : Type*} [Fintype n] [DecidableEq n]
    (U ρ : Matrix n n ℂ) (hU : U.conjTranspose * U = 1) (hρ : ρ.trace = 1) :
    (U * ρ * U.conjTranspose).trace = 1 := by
  rw [Matrix.trace_mul_cycle, hU, one_mul, hρ]

end UV.SectorPlane
