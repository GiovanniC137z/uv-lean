import UV.RestShellFiveCoordinates

/-! Concrete orthonormal axes for the rest and five-coordinate shell maps. -/
noncomputable section
namespace UV.RestShell
open UV.SectorPlane UV.HeatMaxwell
open scoped RealInnerProductSpace

private def coordinateFrame {d k : ℕ} (i : Fin d ↪ Fin k) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] WilsonBallSpace (Fin k) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let a := EuclideanSpace.basisFun (Fin k) ℝ
  let f := b.toBasis.constr ℝ (fun j => a (i j))
  apply f.isometryOfOrthonormal (v:=b.toBasis) b.orthonormal
  have cols : f ∘ b.toBasis=a ∘ i := funext (b.toBasis.constr_basis ℝ _)
  rw [cols]
  exact a.orthonormal.comp i i.injective

private theorem coordinateFrame_basis {d k : ℕ} (i : Fin d ↪ Fin k) (j : Fin d) :
    coordinateFrame i (EuclideanSpace.basisFun (Fin d) ℝ j)=
      EuclideanSpace.basisFun (Fin k) ℝ (i j) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr_basis ℝ _ j

def spatialTriad : Spatial →ₗᵢ[ℝ] BallSpace :=
  coordinateFrame (Fin.castLEEmb (by decide : 3≤248))

/-- An actual four-frame on the sector plane and a unit fifth axis in the
same A4 ball used by the characteristic law. -/
theorem five_axes_exist (k : ℕ) (hk : 5≤k) :
    ∃ (T : Euclidean →ₗᵢ[ℝ] WilsonBallSpace (Fin k)) (n : UnitVector (WilsonBallSpace (Fin k))),
    ∀ q, ⟪T q,n.val⟫=0 := by
  let i := Fin.castLEEmb (by omega : 4≤k)
  let fifth : Fin k := ⟨4,by omega⟩
  let a := EuclideanSpace.basisFun (Fin k) ℝ
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let n : UnitVector (WilsonBallSpace (Fin k)) := ⟨a fifth,a.orthonormal.norm_eq_one fifth⟩
  refine ⟨(coordinateFrame i).comp heatSectorCoordinates.toLinearIsometry,n,?_⟩
  intro q
  change ⟪coordinateFrame i (heatSectorCoordinates q),a fifth⟫=0
  rw [← b.toBasis.sum_repr (heatSectorCoordinates q),map_sum, sum_inner]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,real_inner_smul_left]
  change _ * ⟪coordinateFrame i (b j),a fifth⟫=0
  rw [coordinateFrame_basis]
  have h : i j ≠ fifth := by
    intro he
    have := congrArg Fin.val he
    change j.val=4 at this
    omega
  rw [a.orthonormal.inner_eq_zero h,mul_zero]

end UV.RestShell
