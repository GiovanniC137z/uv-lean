import UV.CTRootedVaryJet

/-! Multilinearity of the actual stabilized determinant coefficient.
The same finite restriction can be used for each of the three
directions involved in the identity. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

open Filter
open scoped Topology

theorem CTAction.local_position_smooth {H : RootedHopping ι} (A : CTAction H Q P K)
    {m : ℝ} (hm : 0<m) (S : Finset K) (k : ↥S) (X : ThinCurrentPlane) (s : Q)
    (x : RootMomentum) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ V : Set P, IsOpen V ∧ (0:P) ∈ V ∧ ContDiffOn ℝ ∞ (A.positionSlice m S k X s x t) V := by
  let D := A.base m S s x
  let T := A.spatialPart S s x
  let B := ctPencil D T t
  let V := {y : P | IsUnit (D y)} ∩ {y : P | IsUnit (B y)}
  have hD : ContDiff ℝ ∞ D := A.base_smooth _ _ _ _
  have hT : ContDiff ℝ ∞ T := A.spatial_smooth _ _ _
  have hB : ContDiff ℝ ∞ B := ct_pencil_smooth hD hT _
  have hv : IsOpen V := (Units.isOpen.preimage hD.continuous).inter (Units.isOpen.preimage hB.continuous)
  have h0 : IsUnit (D 0) := by simpa [ctPencil,D] using A.pencil_unit hm S s x 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨V,hv,⟨h0,A.pencil_unit hm S s x t ht⟩,?_⟩
  let L := ctRootFunctional (ι := ι) k (fun j => A.pointWeight X k j s)
  have hi : ContDiffOn ℝ ∞ (fun y => (B y)⁻¹) V := by
    intro y hy
    have hu : IsUnit (B y) := hy.2
    have h : ContDiffAt ℝ ∞ Ring.inverse (B y) := contDiffAt_ringInverse ℝ hu.unit
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (h.comp y hB.contDiffAt).contDiffWithinAt
  apply (L.contDiff.comp_contDiffOn (hi.mul hT.contDiffOn)).congr
  intro y hy
  exact ct_root_logarithmic_derivative D T k _ t y
    ((Matrix.isUnit_iff_isUnit_det _).mp hy.1).ne_zero

theorem CTRootedSource.bare_linear (U : CTRootedSource Q P K) (H : RootedHopping ι)
    {m : ℝ} (hm : 0<m) (k : K) (X : ThinCurrentPlane) (s : Q) (x : RootMomentum)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (l h : List P) (u v : P) (a b : ℝ) :
    U.bareCoefficient H m (l ++ (a • u + b • v)::h) k X s x t =
      a • U.bareCoefficient H m (l ++ u::h) k X s x t +
      b • U.bareCoefficient H m (l ++ v::h) k X s x t := by
  obtain ⟨S,hS,hT,hR⟩ := ((U.prepared_coefficient H hm (l ++ (a • u + b • v)::h) k).and
    ((U.prepared_coefficient H hm (l ++ u::h) k).and
      (U.prepared_coefficient H hm (l ++ v::h) k))).exists
  rw [← (hS.2 hS.1 X s x).1 t ht,← (hT.2 hS.1 X s x).1 t ht,← (hR.2 hS.1 X s x).1 t ht]
  simp only [finiteCoefficient,dif_pos hS.1]
  obtain ⟨V,hv,h0,hf⟩ := (U.action H).local_position_smooth hm S ⟨k,hS.1⟩ X s x ht
  exact ctJet_slot_linear _ _ hv hf _ h0 l h u v a b

end UV.SectorPlane
