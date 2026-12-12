import UV.NeutralTipLatticeSlab

/-! Match the full-rank cell construction to the cubic Fourier convention.
Both the reciprocal modes and the spatial normalization come from one
basis with period 2π/d. The zero mode and transverse projection are retained
as in the two definitions of the path cost. -/

noncomputable section
namespace UV.SeamResummed
open UV.SectorPlane UV.NeutralTipMaxwell UV.NeutralTipCharge UV.NeutralTipPair
open MeasureTheory Real Set
open scoped RealInnerProductSpace

/-- The physical cubic periods determine the full momentum vector,
including its orientation, and the volume of the fundamental domain. -/
theorem cubic_cell_reciprocal {d : ℝ} (hd : 0<d) :
    ∃ b : CellBasis, boxVolume b=(2*π/d)^3 ∧
      ∀ k,latticeMomentum (reciprocalCell b) k=orderedTorusMomentum (fun _ => d) k := by
  let L := 2*π/d
  have hL : 0<L := by unfold L; positivity
  let B := (Pi.basisFun ℝ (Fin 3)).isUnitSMul (w:=fun _ => L) (fun _ => isUnit_iff_ne_zero.mpr hL.ne')
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  let b : CellBasis := B.map e
  have Bij (i j : Fin 3) : B i j=if i=j then L else 0 := by
    by_cases hij : i=j
    · subst j
      simp [B,Module.Basis.isUnitSMul_apply,Pi.basisFun_apply]
    · simp [B,Module.Basis.isUnitSMul_apply,Pi.basisFun_apply,hij,Ne.symm hij]
  refine ⟨b,?_,?_⟩
  · have eq : cell b=WithLp.ofLp ⁻¹' ZSpan.fundamentalDomain B := by
      rw [cell,show b=B.map e from rfl,←ZSpan.map_fundamentalDomain]
      exact congrFun (Set.image_eq_preimage_of_inverse e.left_inv e.right_inv) _
    have mat : Matrix.of B=L • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Bij,Matrix.one_apply,mul_ite]
    rw [boxVolume,eq,(PiLp.volume_preserving_ofLp (Fin 3)).measureReal_preimage
      (ZSpan.fundamentalDomain_measurableSet B).nullMeasurableSet,
      ZSpan.volume_real_fundamentalDomain,mat,Matrix.det_smul,Matrix.det_one,
      mul_one,Fintype.card_fin,abs_of_pos (pow_pos hL _)]
  · have row (i : Fin 3) : b i=EuclideanSpace.single i L := by
      ext j
      change B i j=_
      simp only [Bij,EuclideanSpace.single_apply,eq_comm (a:=i) (b:=j)]
    intro k
    ext i
    have eq := reciprocal_pairing b k i
    rw [row,EuclideanSpace.inner_single_left] at eq
    simp only [starRingEnd_apply,star_trivial] at eq
    change _=d*(k i:ℝ)
    apply mul_left_cancel₀ hL.ne'
    rw [eq]
    unfold L
    field_simp

/-- The same marked hop and the complete post-hop Coulomb history have
equal costs on this cell. No replacement by a scalar Fourier envelope
or by an initial-radius approximation is made. -/
theorem cubic_cell_cost {b : CellBasis} {d : ℝ} (vol : boxVolume b=(2*π/d)^3)
    (modes : ∀ k,latticeMomentum (reciprocalCell b) k=orderedTorusMomentum (fun _ => d) k)
    {T : ℝ} (p : ℝ × NeutralHopSample T) :
    cellTimedCost b p=timedPhysicalCost d p := by
  have transverse_eq (r : ℝ) (z : Spatial) :
      latticeTransverseMode (reciprocalCell b) r z=transverseTerm (fun _ => d) r z := by
    funext k
    simp only [latticeTransverseMode,transverseTerm,latticeWeight,weight,modes,pow_one]
  have coulomb_eq (r : ℝ) (z : Spatial) :
      latticeCoulombMode (reciprocalCell b) r z=coulombMode (fun _ => d) r z := by
    funext k
    simp only [latticeCoulombMode,coulombMode,latticeWeight,modes]
    split_ifs <;> ring
  simp only [cellTimedCost,timedPhysicalCost,latticeHeatChord,cubicChord,Function.uncurry,
    heatChord,latticeVariance,variance,transverse_eq,vol,latticeCostAfter,coulombAfter,
    latticeCoulomb,coulombEnergy,coulomb_eq]

theorem cubic_cell_exists {d : ℝ} (hd : 0<d) :
    ∃ b : CellBasis, ∀ {T s : ℝ}, s ∈ Icc 0 T → ∀ p : NeutralHopSample T,
      cellTimedCost b (s,p)=timedPhysicalCost d (s,p) := by
  obtain ⟨b,vol,modes⟩ := cubic_cell_reciprocal hd
  exact ⟨b,fun {T s} _ p => cubic_cell_cost vol modes (s,p)⟩

end UV.SeamResummed
