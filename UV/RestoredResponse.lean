import UV.ContinueRelativeCharge
import UV.RevisionSourcePole
import UV.MatrixJacobi
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Distinct probes of a restored inverse and of the two outer determinants.
The complex variable t is the local analytic coordinate before taking
the sector-plane vectorial boundary value. -/
noncomputable section
namespace UV
open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

/-- Work with the bounded inverse on the free Dirac domain. The outer
free inverse occurs only at the outgoing end after differentiation. -/
theorem restored_inverse_first {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (RD : A) {K : ℝ → A} {V : A} (h : IsUnit (K 0)) (diff : HasDerivAt K V 0) :
    HasDerivAt (fun z => RD * K 0 * Ring.inverse (K z))
      (-(RD * V * Ring.inverse (K 0))) 0 := by
  have inv := hasFDerivAt_ringInverse (𝕜:=ℝ) h.unit
  have d : HasDerivAt (fun z => Ring.inverse (K z))
      (-(Ring.inverse (K 0)*V*Ring.inverse (K 0))) 0 := by
    have hd := (show HasFDerivAt Ring.inverse _ (K 0) by simpa only [h.unit_spec] using inv
      ).comp_hasDerivAt (f:=K) 0 diff
    simpa [←Ring.inverse_unit h.unit,h.unit_spec,mul_assoc] using hd
  have g := d.const_mul (RD * K 0)
  rw [mul_neg,←mul_assoc,←mul_assoc,Ring.mul_inverse_cancel_right _ _ h] at g
  exact g

/-- Compression between any two momentum slots. No truncation of the
intermediate states is required. -/
theorem restored_inverse_block {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (RD : E →L[ℝ] E) {K : ℝ → E →L[ℝ] E} {V : E →L[ℝ] E}
    (h : IsUnit (K 0)) (diff : HasDerivAt K V 0)
    (out : E →L[ℝ] S) (inc : S →L[ℝ] E) (D' K' : S →L[ℝ] S)
    (left : out.comp RD = D'.comp out) (right : (Ring.inverse (K 0)).comp inc = inc.comp K') :
    HasDerivAt (fun z => out.comp ((RD * K 0 * Ring.inverse (K z)).comp inc))
      (-(D' * (out.comp (V.comp inc)) * K')) 0 := by
  let L : (E →L[ℝ] E) →L[ℝ] (S →L[ℝ] S) := (ContinuousLinearMap.compL ℝ S E S out).comp
    ((ContinuousLinearMap.compL ℝ S E E).flip inc)
  have b := L.hasFDerivAt.comp_hasDerivAt 0 (restored_inverse_first RD h diff)
  rw [map_neg] at b
  have eq : L (RD * V * Ring.inverse (K 0)) = D' * (out.comp (V.comp inc)) * K' := by
    ext x
    change out (RD (V (Ring.inverse (K 0) (inc x)))) = D' (out (V (inc (K' x))))
    rw [show Ring.inverse (K 0) (inc x)=inc (K' x) from DFunLike.congr_fun right x]
    exact DFunLike.congr_fun left _
  rw [eq] at b
  exact b

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem factor_probe_identity (L K R D : ℂ → Matrix n n ℂ)
    (V W : Matrix n n ℂ) (dD : HasDerivAt D V 0) (dK : HasDerivAt K W 0)
    (hD : (D 0).det ≠ 0) (hK : (K 0).det ≠ 0)
    (factor : ∀ᶠ z in 𝓝 (0:ℂ), D z = L z * K z * R z) :
    logDeriv (fun z => (L z).det * (R z).det) 0 =
      ((D 0)⁻¹*V).trace - ((K 0)⁻¹*W).trace := by
  have nz : ∀ᶠ z in 𝓝 (0:ℂ), (K z).det≠0 :=
    (determinant_hasDerivAt dK).continuousAt.eventually_ne hK
  have eq : (fun z => (L z).det * (R z).det) =ᶠ[𝓝 (0:ℂ)] (fun z => (D z).det/(K z).det) := by
    filter_upwards [factor,nz] with z hz hn
    rw [hz,det_mul,det_mul]
    field_simp
  rw [logDeriv_apply,eq.deriv_eq,eq.eq_of_nhds]
  change logDeriv (fun z => (D z).det/(K z).det) 0 = _
  rw [logDeriv_div (f:=fun z => (D z).det) (g:=fun z => (K z).det) _ hD hK
    (determinant_hasDerivAt dD).differentiableAt (determinant_hasDerivAt dK).differentiableAt,
    logDeriv_apply,logDeriv_apply,matrix_jacobi_logDeriv dD.differentiableAt,
    matrix_jacobi_logDeriv dK.differentiableAt,dD.deriv,dK.deriv]

/-- The residue is the punctured limit of t times the logarithmic probe
derivative. Regularity of the two outer factors in the probe is not
needed separately once their determinant product is specified. -/
theorem outer_charge_residue (m q : ℂ) (hm : m≠0) (P : Matrix n n ℂ)
    (idemp : P*P=P) (rank : P.trace=2)
    (L K R D : ℂ → ℂ → Matrix n n ℂ) (V W : ℂ → Matrix n n ℂ)
    (cV : ContinuousAt V 0) (cW : ContinuousAt W 0)
    (cK : ContinuousAt (fun t => K t 0) 0) (hK : (K 0 0).det≠0)
    (factor : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ᶠ z in 𝓝 (0:ℂ), D t z = L t z * K t z * R t z)
    (slice : ∀ᶠ t in 𝓝[≠] (0:ℂ), D t 0 = diracRestPencil m t P)
    (dD : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt (D t) (V t) 0)
    (dK : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt (K t) (W t) 0)
    (charge : P*V 0*P=q • P) :
    Tendsto (fun t => t * logDeriv (fun z => (L t z).det * (R t z).det) 0)
      (𝓝[≠] 0) (𝓝 (2*q)) := by
  let B := fun t => diracRestRegularizer m t P
  have hd : 2 * m - 0 ≠ 0 := by simp [hm]
  have hden : ContinuousAt (fun t : ℂ => 2 * m - t) 0 := continuousAt_const.sub continuousAt_id
  have hB : ContinuousAt B 0 := continuousAt_const.add
    ((continuousAt_id.div hden hd).smul continuousAt_const)
  have hi : ContinuousAt (fun t => (K t 0)⁻¹) 0 := by
    apply ContinuousAt.comp (g:=Inv.inv) _ cK
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hK
  let G := fun t => (B t * V t).trace - t*((K t 0)⁻¹ * W t).trace
  have cg : ContinuousAt G 0 :=
    (continuous_id.matrix_trace.continuousAt.comp (hB.mul cV)).sub
      (continuousAt_id.mul (continuous_id.matrix_trace.continuousAt.comp (hi.mul cW)))
  have g0 : G 0=2*q := by
    have hh := congrArg Matrix.trace charge
    rw [trace_mul_comm,←mul_assoc,idemp,trace_smul,rank,smul_eq_mul] at hh
    simpa [G,B,diracRestRegularizer,mul_comm q] using hh
  rw [←g0]
  apply cg.continuousWithinAt.congr'
  have hn := (continuous_id.matrix_det.continuousAt.comp cK).eventually_ne hK
  filter_upwards [factor,slice,dD,dK,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds hn,mem_nhdsWithin_of_mem_nhds (hden.eventually_ne hd)]
    with t ht hs hv hw h0 hk h2
  have ht0 : t≠0 := h0
  have e : B t * D t 0 = t • 1 := by rw [hs]; exact dirac_rest_regularizer_mul m t P idemp h2
  have nz : (D t 0).det ≠ 0 := by
    have h := congrArg Matrix.det e
    rw [det_mul,det_smul,det_one,mul_one] at h
    exact right_ne_zero_of_mul (h.symm ▸ pow_ne_zero _ ht0)
  have back : B t = t • (D t 0)⁻¹ := by
    have g := congrArg (fun x => x * (D t 0)⁻¹) e
    simpa only [mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr nz),
      smul_mul_assoc,one_mul] using g
  rw [factor_probe_identity _ _ _ _ _ _ hv hw nz hk ht]
  unfold G
  rw [back,smul_mul_assoc,trace_smul,smul_eq_mul,mul_sub]


open SectorPlane

theorem rest_projection_two : chordRestProjector.trace = 2 := by
  have ht : (euclideanGamma 0).trace=0 := by
    simp [euclideanGamma,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  rw [chordRestProjector,trace_smul,trace_add,chordGammaParallel,ht,trace_one,smul_eq_mul]
  norm_num

/-- The heat-link core is invertible at the rest pole for positive
width and mass. The scalar in the closed-form inverse is nonzero. -/
theorem heat_core_rest_unit {a m : ℝ} (ha : 0<a) (hm : 0<m) :
    IsUnit ((m:ℂ) • ((1:DiracMatrix) - (Real.exp (a^2*m^2):ℂ) • chordGammaParallel)) := by
  let u : ℂ := Real.exp (a^2*m^2)
  have hu : 1 < Real.exp (a^2*m^2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hn : 1-u*u ≠ 0 := by
    apply sub_ne_zero.mpr
    change (1:ℂ)≠(Real.exp (a^2*m^2):ℂ)*↑(Real.exp (a^2*m^2))
    exact_mod_cast (show (1:ℝ) ≠ Real.exp (a^2*m^2)*Real.exp (a^2*m^2) by nlinarith)
  have hp : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  let G := chordGammaParallel
  let M : DiracMatrix := 1-u • G
  let N : DiracMatrix := 1+u • G
  have hh : (u • G)*(u • G)=(u*u) • (1:DiracMatrix) := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,chord_gamma_parallel_sq]
  have E : M*N=(1-u*u) • (1:DiracMatrix) := by
    rw [sub_smul,one_smul]; unfold M N; rw [sub_mul,one_mul,mul_add,mul_one,hh]; abel
  have F : N*M=(1-u*u) • (1:DiracMatrix) := by
    rw [sub_smul,one_smul]; unfold M N; rw [add_mul,one_mul,mul_sub,mul_one,hh]; abel
  let X := ((m:ℂ)*(1-u*u))⁻¹ • N
  change IsUnit ((m:ℂ) • M)
  refine ⟨⟨_,X,?_,?_⟩,rfl⟩
  · unfold X
    rw [smul_mul_assoc,mul_smul_comm,E,smul_smul,smul_smul]
    convert one_smul ℂ (1:DiracMatrix) using 2
    field_simp
    simpa only [pow_two] using div_self hn
  · unfold X
    rw [smul_mul_assoc,mul_smul_comm,F,smul_smul,smul_smul]
    convert one_smul ℂ (1:DiracMatrix) using 2
    field_simp
    simpa only [pow_two] using div_self hn

end UV
