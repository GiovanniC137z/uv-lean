import UV.NeutralTipLattice
import UV.NeutralTipPairEndpoint

/-! A single spatial torus fixes both the periodized hopping cell and
the reciprocal momenta of its Wilson and Coulomb terms. -/
noncomputable section
namespace UV.NeutralTipPair
open UV.SectorPlane UV.NeutralTipMaxwell Real Set
open scoped RealInnerProductSpace

private def orthonormalCoordinates := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private def cellCoordinateMap (b : CellBasis) : ReciprocalCoordinates :=
  (b.equiv orthonormalCoordinates (Equiv.refl _)).toContinuousLinearEquiv

private theorem cell_coordinate_basis (b : CellBasis) (i : Fin 3) :
    cellCoordinateMap b (b i)=orthonormalCoordinates i :=
  Module.Basis.equiv_apply _ _ _ _

/-- Physical reciprocal momenta are 2π times the adjoint of the position
coordinate map on the integer lattice. This applies to oblique cells. -/
def reciprocalCell (b : CellBasis) : ReciprocalCoordinates :=
  let C := cellCoordinateMap b
  let M : Spatial →L[ℝ] Spatial := (2*π) • C.toContinuousLinearMap.adjoint
  let N : Spatial →L[ℝ] Spatial := (2*π)⁻¹ • C.symm.toContinuousLinearMap.adjoint
  let p : C.symm.toContinuousLinearMap.comp C.toContinuousLinearMap = (1:Spatial→L[ℝ]Spatial) := by ext x; simp
  let q : C.toContinuousLinearMap.comp C.symm.toContinuousLinearMap = (1:Spatial→L[ℝ]Spatial) := by ext x; simp
  let left : N.comp M = (1:Spatial→L[ℝ]Spatial) := by
    simp only [N,M,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,smul_smul,
      ←ContinuousLinearMap.adjoint_comp,q]
    rw [←ContinuousLinearMap.star_eq_adjoint,star_one,show ((2*π)*(2*π)⁻¹:ℝ)=1 from mul_inv_cancel₀ (by positivity),one_smul]
  let right : M.comp N = (1:Spatial→L[ℝ]Spatial) := by
    simp only [N,M,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,smul_smul,
      ←ContinuousLinearMap.adjoint_comp,p]
    rw [←ContinuousLinearMap.star_eq_adjoint,star_one,show ((2*π)⁻¹*(2*π):ℝ)=1 from inv_mul_cancel₀ (by positivity),one_smul]
  ContinuousLinearEquiv.equivOfInverse M N
    (fun x => congrArg (fun L : Spatial→L[ℝ]Spatial => L x) left)
    (fun x => congrArg (fun L : Spatial→L[ℝ]Spatial => L x) right)

theorem reciprocal_pairing (b : CellBasis) (k : OrderedHopWinding) (i : Fin 3) :
    ⟪b i,latticeMomentum (reciprocalCell b) k⟫=(k i:ℝ)*(2*π) := by
  change ⟪b i,(2*π) • (cellCoordinateMap b).toContinuousLinearMap.adjoint
    (orderedTorusMomentum (fun _ => 1) k)⟫=_
  rw [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  change (2*π)*⟪cellCoordinateMap b (b i),orderedTorusMomentum (fun _ => 1) k⟫=_
  rw [cell_coordinate_basis]
  simp only [orthonormalCoordinates,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rw [EuclideanSpace.inner_single_left]
  simp [orderedTorusMomentum,mul_comm]

/-- The reciprocal coordinates enumerate exactly the vectors whose
pairings with the periods lie in 2πℤ. -/
theorem reciprocal_cell_complete (b : CellBasis) (p : Spatial) :
    (∀ i,∃ k : ℤ,⟪b i,p⟫=(k:ℝ)*(2*π)) ↔ ∃ k,p=latticeMomentum (reciprocalCell b) k := by
  classical
  constructor
  · intro h
    choose k hk using h
    refine ⟨k,ext_inner_left ℝ fun x => ?_⟩
    conv_lhs => rw [←b.sum_repr x, sum_inner]
    conv_rhs => rw [←b.sum_repr x, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left,real_inner_smul_left,reciprocal_pairing,hk]
  · rintro ⟨k,rfl⟩ i
    exact ⟨k i,reciprocal_pairing b k i⟩

theorem reciprocal_period_phase (b : CellBasis) (k : OrderedHopWinding) (w : Periods b) :
    Complex.exp ((⟪(w:Spatial),latticeMomentum (reciprocalCell b) k⟫:ℂ)*Complex.I)=1 := by
  let p := latticeMomentum (reciprocalCell b) k
  have pair (x : Spatial) (hx : x∈Periods b) : ∃ n : ℤ,⟪x,p⟫=(n:ℝ)*(2*π) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨k i,reciprocal_pairing b k i⟩
    | zero => exact ⟨0,by simp⟩
    | add a u _ _ ha hb =>
      obtain ⟨n,hn⟩ := ha
      obtain ⟨j,hj⟩ := hb
      exact ⟨n+j,by rw [inner_add_left,hn,hj,Int.cast_add,add_mul]⟩
    | smul a x _ h =>
      obtain ⟨n,hn⟩ := h
      refine ⟨a*n,?_⟩
      rw [←Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,hn,Int.cast_mul,mul_assoc]
  obtain ⟨n,e⟩ := pair w w.property
  rw [show ⟪(w:Spatial),p⟫=(n:ℝ)*(2*π) from e]
  push_cast
  simpa only [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n



private def chargeWave (p x : Spatial) := Complex.exp (((-⟪p,x⟫:ℝ):ℂ)*Complex.I)

private theorem charge_wave_diff (p x y : Spatial) :
    ‖chargeWave p x-chargeWave p y‖^2=2*(1-cos ⟪p,y-x⟫) := by
  have phase : chargeWave p y=chargeWave p x*chargeWave p (y-x) := by
    rw [chargeWave,chargeWave,chargeWave,←Complex.exp_add,inner_sub_right]
    congr 1
    push_cast
    ring
  have norm1 (u : Spatial) : ‖chargeWave p u‖=1 := Complex.norm_exp_ofReal_mul_I _
  rw [phase,show chargeWave p x-chargeWave p x*chargeWave p (y-x) =
    chargeWave p x*(1-chargeWave p (y-x)) by ring,norm_mul,norm1,one_mul,norm_sub_rev,
      ←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,norm1]
  simp only [chargeWave,map_one,mul_one,Complex.exp_ofReal_mul_I_re,cos_neg]
  ring

/-- The post-hop Coulomb potential is the full neutral Gauss square in
the same reciprocal chart. Both self-energies are included. -/
theorem reciprocal_cell_neutral_gauss (b : CellBasis) (r : ℝ) (x y : Spatial) :
    let A := reciprocalCell b
    let V := boxVolume b
    latticeCoulomb A V r (y-x) =
      (∑' k,latticeWeight A 2 r k*
        ‖chargeWave (latticeMomentum A k) x-chargeWave (latticeMomentum A k) y‖^2)/(2*V) := by
  intro A V
  simp_rw [charge_wave_diff,latticeCoulomb,latticeCoulombMode,
    show ∀ a b : ℝ,a*(2*b)=2*(a*b) from fun a b => by ring]
  rw [tsum_mul_left]
  ring



/-- Once the pair is created, its Coulomb energy depends only on the
torus separation. The Wilson factor still uses the entire lifted chord. -/
theorem reciprocal_cell_gauss_periodic (b : CellBasis) (r : ℝ) (w : Periods b) (z : Spatial) :
    latticeCoulomb (reciprocalCell b) (boxVolume b) r ((w:Spatial)+z) =
      latticeCoulomb (reciprocalCell b) (boxVolume b) r z := by
  apply congrArg (fun a : ℝ => a/boxVolume b)
  apply tsum_congr
  intro k
  let p := latticeMomentum (reciprocalCell b) k
  have e : Complex.exp ((⟪p,(w:Spatial)⟫:ℂ)*Complex.I)=1 := by
    rw [real_inner_comm]
    exact reciprocal_period_phase b k w
  have c : cos ⟪p,(w:Spatial)+z⟫=cos ⟪p,z⟫ := by
    have eqn : Complex.exp ((⟪p,(w:Spatial)+z⟫:ℂ)*Complex.I)
        = Complex.exp ((⟪p,z⟫:ℂ)*Complex.I) := by
      rw [inner_add_right,Complex.ofReal_add,add_mul,Complex.exp_add,e,one_mul]
    simpa only [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re eqn
  simp only [latticeCoulombMode]
  rw [show cos ⟪latticeMomentum (reciprocalCell b) k,(w:Spatial)+z⟫ = cos ⟪p,z⟫ from c]

end UV.NeutralTipPair
