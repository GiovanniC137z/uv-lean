import UV.ContinueCompressedModesPairWard
import UV.ContinueWilsonSpinRotation
import UV.ContinueThinCurrentSmearing
import UV.ContinueNormalFrequency
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Spin lift of moving-frame currents on a fixed sector-plane. The
coordinate at slot zero is the intrinsic time coordinate of the chosen
plane. Boosts act on the charged momenta and spinors within that frame. -/

noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace UV.PairCurvature

private def alpha (k : ChargeSpatialMomentum) : DiracMatrix :=
  diracSlash (massiveCarrier 0 k)

private theorem alpha_add (x y : ChargeSpatialMomentum) : alpha (x+y)=alpha x+alpha y :=
  (congrArg diracSlash (show massiveCarrier 0 (x+y)=massiveCarrier 0 x+massiveCarrier 0 y by
    ext i; exact Fin.cases (by simp [massiveCarrier]) (fun _ => rfl) i)).trans (diracSlash_add ..)

private theorem alpha_smul (b : ℝ) (x : ChargeSpatialMomentum) : alpha (b • x)=(b:ℂ) • alpha x :=
  (congrArg diracSlash (show massiveCarrier 0 (b • x)=b • massiveCarrier 0 x by
    ext i; exact Fin.cases (by simp [massiveCarrier]) (fun _ => rfl) i)).trans (diracSlash_real_smul ..)

private theorem alpha_anticomm (d v : ChargeSpatialMomentum) :
    alpha d * alpha v + alpha v * alpha d = ((2*⟪d,v⟫ : ℝ):ℂ) • (1 : DiracMatrix) := by
  rw [alpha,alpha,wilson_slash_anticommutator]
  have h : ⟪massiveCarrier 0 d,massiveCarrier 0 v⟫=⟪d,v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,star_trivial]
    simp [dotProduct,Fin.sum_univ_succ,massiveCarrier]
  rw [h]

private theorem alpha_sq (d : SectorPlane.UnitVector ChargeSpatialMomentum) :
    alpha d.val * alpha d.val = 1 := by
  have h := thinSpatialPoint_norm_sq 0 d.val
  change ‖massiveCarrier 0 d.val‖^2 = _ at h
  rw [d.property] at h
  simp only [zero_pow (by decide : (2:ℕ)≠0),one_pow,zero_add] at h
  simp [alpha,diracSlash_sq,h]

/-- Hermitian Dirac spin lift on a genuine spatial unit direction. -/
def pairSpinBoost (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ) : DiracMatrix :=
  (Real.cosh (η/2):ℂ) • 1 + (Real.sinh (η/2):ℂ) • alpha d.val

/-- The density and three-current tested on each real direction. -/
def pairCurrentTest (t : ℝ) (k : ChargeSpatialMomentum) : DiracMatrix :=
  (t:ℂ) • 1 + alpha k

private theorem boost_star (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ) :
    (pairSpinBoost d η)ᴴ=pairSpinBoost d η := by
  simp only [pairSpinBoost,alpha,conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_one,FurtherOptical.slash_adjoint]

private theorem sandwich {A X : DiracMatrix} {z : ℂ} (hA : A*A=1)
    (h : A*X+X*A=z • 1) : A*X*A=z • A-X := by
  calc
    _ = (A*X+X*A)*A-X*(A*A) := by noncomm_ring
    _ = _ := by rw [h,hA,smul_mul_assoc,one_mul,mul_one]

private theorem boost_expansion (d : SectorPlane.UnitVector ChargeSpatialMomentum)
    (t : ℝ) (v : ChargeSpatialMomentum) (c s : ℂ) :
    let A := alpha d.val
    let X := alpha v
    let q := (⟪d.val,v⟫:ℂ)
    (c • (1:DiracMatrix)+s • A)*pairCurrentTest t v*(c • (1:DiracMatrix)+s • A) =
      (((t:ℂ)*(c^2+s^2)+2*c*s*q) • (1:DiracMatrix)) +
      ((c^2-s^2) • X) + ((2*c*s*t+2*s^2*q) • A) := by
  intro A X q
  have aa : A*A=1 := alpha_sq d
  have ax : A*X+X*A=(2*q) • (1:DiracMatrix) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using alpha_anticomm d.val v
  have axa := sandwich aa ax
  change (c • (1:DiracMatrix)+s • A)*((t:ℂ) • (1:DiracMatrix)+X)*(c • (1:DiracMatrix)+s • A)=_
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,aa,axa,smul_sub,smul_smul]
  linear_combination (norm := module) (c*s) • ax

/-- Active boost on a carrier four-vector expressed using the intrinsic
time and the spatial inner product of the same plane. -/
def pairBoostMotion (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η t : ℝ)
    (k : ChargeSpatialMomentum) : ℝ × ChargeSpatialMomentum :=
  (Real.cosh η*t+Real.sinh η*⟪d.val,k⟫,
    k+((Real.cosh η-1)*⟪d.val,k⟫+Real.sinh η*t) • d.val)

private theorem boost_scalars (η : ℝ) :
    let c : ℂ := Real.cosh (η/2)
    let s : ℂ := Real.sinh (η/2)
    c^2+s^2=(Real.cosh η:ℂ) ∧ 2*c*s=(Real.sinh η:ℂ) ∧ c^2-s^2=1 := by
  intro c s
  have hh : 2*(η/2)=η := by ring
  have hc := Real.cosh_two_mul (η/2)
  have hs := Real.sinh_two_mul (η/2)
  rw [hh] at hc hs
  dsimp only [c,s]
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast hc.symm
  · exact_mod_cast (show 2*Real.cosh (η/2)*Real.sinh (η/2)=Real.sinh η by rw [hs]; ring)
  · exact_mod_cast Real.cosh_sq_sub_sinh_sq (η/2)

/-- Full four-current matrix transformation before summing spin or averaging
angular directions. Both spinors are transformed by the same spin lift. -/
theorem pair_boost_current_matrix (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η t : ℝ)
    (k : ChargeSpatialMomentum) :
    (pairSpinBoost d η)ᴴ*pairCurrentTest t k*pairSpinBoost d η =
      pairCurrentTest (pairBoostMotion d η t k).1 (pairBoostMotion d η t k).2 := by
  rw [boost_star,pairSpinBoost,boost_expansion]
  obtain ⟨c,s,h⟩ := boost_scalars η
  dsimp only [pairBoostMotion,pairCurrentTest]
  rw [alpha_add,alpha_smul,c,h,one_smul]
  push_cast
  linear_combination (norm := module) (⟪d.val,k⟫:ℂ) • (congrArg (fun z : ℂ => z • alpha d.val) (show
    2*(Real.sinh (η/2):ℂ)^2=(Real.cosh η:ℂ)-1 by linear_combination c-h)) +
    ((t:ℂ) • (congrArg (fun z : ℂ => z • alpha d.val) s)) +
    ((⟪d.val,k⟫:ℂ) • (congrArg (fun z : ℂ => z • (1:DiracMatrix)) s))

/-- Minkowski mass is unchanged under this boost for every real four-vector. -/
theorem pair_boost_mass (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η t : ℝ)
    (k : ChargeSpatialMomentum) :
    (pairBoostMotion d η t k).1^2-‖(pairBoostMotion d η t k).2‖^2 = t^2-‖k‖^2 := by
  let q := ⟪d.val,k⟫
  let a := (Real.cosh η-1)*q+Real.sinh η*t
  change (Real.cosh η*t+Real.sinh η*q)^2-‖k+a • d.val‖^2=_
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm d.val k,norm_smul,d.property,mul_one,
    Real.norm_eq_abs,sq_abs]
  change (Real.cosh η*t+Real.sinh η*q)^2-(‖k‖^2+2*(a*q)+a^2)=_
  dsimp [a]
  linear_combination (t^2-q^2)*(Real.cosh_sq_sub_sinh_sq η)

/-- A future massive momentum stays on the positive-energy sheet. -/
theorem pair_boost_energy (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ)
    {m : ℝ} (hm : 0<m) (k : ChargeSpatialMomentum) :
    let p := pairBoostMotion d η (FurtherOptical.energy m k) k
    p.1=FurtherOptical.energy m p.2 := by
  intro p
  let E := FurtherOptical.energy m k
  have e := FurtherOptical.energy_sq m k
  have epos := FurtherOptical.energy_pos hm k
  have egt : ‖k‖ < E := by dsimp [E]; nlinarith [sq_pos_of_pos hm,norm_nonneg k]
  have cpos := Real.cosh_pos η
  have sh : |Real.sinh η| ≤ Real.cosh η := by
    nlinarith [Real.cosh_sq_sub_sinh_sq η,sq_abs (Real.sinh η),abs_nonneg (Real.sinh η)]
  have q : |⟪d.val,k⟫| ≤ ‖k‖ := by simpa [d.property] using abs_real_inner_le_norm d.val k
  have h1 := mul_le_mul sh q (abs_nonneg _) cpos.le
  have h2 := mul_lt_mul_of_pos_left egt cpos
  have : 0 < p.1 := by
    change 0<Real.cosh η*E+Real.sinh η*⟪d.val,k⟫
    rw [←abs_mul] at h1
    linarith [neg_abs_le (Real.sinh η*⟪d.val,k⟫)]
  have mass := pair_boost_mass d η E k
  change p.1^2-‖p.2‖^2=E^2-‖k‖^2 at mass
  dsimp only [E] at mass
  nlinarith [FurtherOptical.energy_pos hm p.2,FurtherOptical.energy_sq m p.2]

private theorem alpha_beta (d : SectorPlane.UnitVector ChargeSpatialMomentum) :
    alpha d.val * euclideanGamma 0+euclideanGamma 0 * alpha d.val=0 := by
  rw [←diracSlash_single 0]
  change diracSlash _*diracSlash _+diracSlash _*diracSlash _=0
  rw [wilson_slash_anticommutator,EuclideanSpace.inner_single_right]
  simp [massiveCarrier]

private theorem boost_beta (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ) :
    pairSpinBoost d η*euclideanGamma 0*(pairSpinBoost d η)ᴴ=euclideanGamma 0 := by
  let A := alpha d.val
  let B := euclideanGamma 0
  let c : ℂ := Real.cosh (η/2)
  let s : ℂ := Real.sinh (η/2)
  have anti : A*B+B*A=0 := alpha_beta d
  have hs : A*B*A= -B := by simpa using sandwich (z:=0) (alpha_sq d) (by simpa using anti)
  rw [boost_star]
  change (c • 1+s • A)*B*(c • 1+s • A)=B
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hs,smul_neg]
  have hsc : c^2-s^2=1 := (boost_scalars η).2.2
  linear_combination (norm := module) (s*c) • anti + congrArg (fun z : ℂ => z • B) hsc

private theorem carrier_band_symbol {m : ℝ} (hm : 0<m) (k : ChargeSpatialMomentum) :
    (FurtherOptical.energy m k:ℂ) • diracSlash (FurtherOptical.coefficients m 0 k)=
      (m:ℂ) • euclideanGamma 0 + alpha k := by
  let E := FurtherOptical.energy m k
  have ep : E ≠ 0 := (FurtherOptical.energy_pos hm k).ne'
  have hd : FurtherOptical.diagonal m 0 k=m := by
    simp [FurtherOptical.diagonal,FurtherOptical.attenuation,FurtherOptical.energy_sq,Real.sqrt_sq hm.le]
  rw [←diracSlash_real_smul,←diracSlash_single 0,←diracSlash_real_smul,alpha,←diracSlash_add]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change E*(FurtherOptical.diagonal m 0 k/E)=_
    rw [hd]
    simp [massiveCarrier,EuclideanSpace.single_apply]
    field_simp
  · change E*(FurtherOptical.attenuation 0 k*k j/E)=_
    simp [FurtherOptical.attenuation,massiveCarrier,EuclideanSpace.single_apply]
    field_simp

/-- The covariantly normalized free spin sums in both physical slots. The
occupied electron momentum for an outgoing antiparticle is minus its physical
spatial momentum. The Dirac mass has opposite signs in these two spin sums. -/
theorem covariant_sea_spin_sum (b : Bool) {m : ℝ} (hm : 0<m) (k : ChargeSpatialMomentum) :
    ((2*FurtherOptical.energy m k : ℝ):ℂ) • seaEnergyBand b m (if b then k else -k) =
      pairCurrentTest (FurtherOptical.energy m k) k +
        ((if b then m else -m : ℝ):ℂ) • euclideanGamma 0 := by
  have h := carrier_band_symbol hm k
  cases b
  · have hn := carrier_band_symbol hm (-k)
    have en : FurtherOptical.energy m (-k)=FurtherOptical.energy m k := by simp [FurtherOptical.energy]
    have an : alpha (-k)= -alpha k := by
      simpa using alpha_smul (-1) k
    rw [en,an] at hn
    simp only [Bool.false_eq_true,if_false,seaEnergyBand,FurtherOptical.projector,
      pairCurrentTest,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_neg,smul_sub,smul_smul]
    linear_combination (norm := module) -hn
  · simp only [if_true,seaEnergyBand,FurtherOptical.projector,pairCurrentTest,
      Complex.ofReal_mul,Complex.ofReal_ofNat,smul_sub,smul_smul]
    linear_combination (norm := module) h

/-- The same lift sends both covariantly normalized energy-band projectors
onto the correct massive projectors at the boosted physical momentum. -/
theorem pair_boost_sea_spin_sum (b : Bool) (d : SectorPlane.UnitVector ChargeSpatialMomentum)
    (η : ℝ) {m : ℝ} (hm : 0<m) (k : ChargeSpatialMomentum) :
    let p := pairBoostMotion d η (FurtherOptical.energy m k) k
    let W := pairSpinBoost d η
    W*(((2*FurtherOptical.energy m k:ℝ):ℂ) • seaEnergyBand b m (if b then k else -k))*Wᴴ =
      ((2*FurtherOptical.energy m p.2:ℝ):ℂ) • seaEnergyBand b m (if b then p.2 else -p.2) := by
  intro p W
  rw [covariant_sea_spin_sum b hm,covariant_sea_spin_sum b hm,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc,boost_beta]
  have j := pair_boost_current_matrix d η (FurtherOptical.energy m k) k
  rw [boost_star] at j
  rw [show Wᴴ=W from boost_star ..,j,←pair_boost_energy d η hm k]

/-- A single uncontracted matrix element between arbitrary four-spinor
columns, including independently polarized massive particle and hole slots. -/
def pairSpinElement (u v : Matrix (Fin 4) (Fin 1) ℂ) (t : ℝ) (k : ChargeSpatialMomentum) : ℂ :=
  (uᴴ * pairCurrentTest t k * v) 0 0

theorem pair_boost_spin_element (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η t : ℝ)
    (k : ChargeSpatialMomentum) (u v : Matrix (Fin 4) (Fin 1) ℂ) :
    let W := pairSpinBoost d η
    let x := pairBoostMotion d η t k
    pairSpinElement (W*u) (W*v) t k = pairSpinElement u v x.1 x.2 := by
  intro W x
  unfold pairSpinElement
  rw [conjTranspose_mul]
  have h : (uᴴ*Wᴴ)*pairCurrentTest t k*(W*v)=uᴴ*(Wᴴ*pairCurrentTest t k*W)*v := by
    simp only [Matrix.mul_assoc]
  rw [h,pair_boost_current_matrix]

private theorem alpha_zero : alpha 0=0 := by
  have z := alpha_smul 0 (0:ChargeSpatialMomentum)
  simpa using z

/-- Intrinsic coordinate components of the test are the four current matrices
used in the manuscript's projected spin-tensor integral. -/
theorem pair_current_test_axes : pairCurrentTest 1 0=currentGamma 0 ∧
    ∀ j : Fin 3, pairCurrentTest 0 (EuclideanSpace.single j 1)=currentGamma j.succ := by
  constructor
  · simp [pairCurrentTest,alpha_zero,currentGamma]
  · intro j
    simp only [pairCurrentTest,Complex.ofReal_zero,zero_smul,zero_add,currentGamma,
      if_neg (Fin.succ_ne_zero _),alpha]
    congr 1
    ext i
    refine Fin.cases ?_ (fun h => ?_) i
    · simp [massiveCarrier,osAxis,EuclideanSpace.single_apply,Ne.symm (Fin.succ_ne_zero j)]
    · simp [massiveCarrier,osAxis,EuclideanSpace.single_apply]

private def SpatialLift (R : ChargeSpatialMomentum ≃ₗᵢ[ℝ] ChargeSpatialMomentum)
    (U : DiracMatrix) : Prop := Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ Uᴴ*euclideanGamma 0*U=euclideanGamma 0 ∧
      ∀ k, Uᴴ*alpha k*U=alpha (R k)

private theorem star_conj_comp (A B X : DiracMatrix) :
    (A*B)ᴴ*X*(A*B)=Bᴴ*(Aᴴ*X*A)*B := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem lift_unit_reflection (d : SectorPlane.UnitVector ChargeSpatialMomentum) :
    ∃ U, SpatialLift (ℝ ∙ d.val)ᗮ.reflection U := by
  let N := alpha d.val
  let J := normalCoverGamma5
  let B := euclideanGamma 0
  have hermN : Nᴴ=N := FurtherOptical.slash_adjoint _
  have hermJ : Jᴴ=J := normal_chirality_hermitian
  have nn : N*N=1 := alpha_sq d
  have jj : J*J=1 := normal_chirality_square
  have jneg (p : DiracMomentum) : J*diracSlash p*J= -diracSlash p := by
    change normalCoverGamma5*diracSlash p*normalCoverGamma5= -diracSlash p
    rw [normal_chirality_anticommutes,neg_mul,mul_assoc,normal_chirality_square,mul_one]
  have jb : J*B*J= -B := by simpa only [B,diracSlash_single] using jneg (EuclideanSpace.single 0 1)
  have nb : N*B*N= -B := by
    have h : N*B+B*N=0 := alpha_beta d
    simpa using sandwich (z:=0) nn (by simpa using h)
  refine ⟨J*N,?_,?_,?_,?_⟩
  · rw [conjTranspose_mul,hermJ,hermN]
    calc N*J*(J*N) = N*(J*J)*N := by noncomm_ring
         _ = 1 := by rw [jj,mul_one,nn]
  · rw [conjTranspose_mul,hermJ,hermN]
    calc J*N*(N*J)=J*(N*N)*J := by noncomm_ring
         _ = 1 := by rw [nn,mul_one,jj]
  · change (J*N)ᴴ*B*(J*N)=B
    rw [star_conj_comp,hermJ,hermN,jb,mul_neg,neg_mul,nb,neg_neg]
  · intro k
    have jx : J*alpha k*J= -alpha k := jneg _
    have ax := sandwich nn (alpha_anticomm d.val k)
    rw [star_conj_comp,hermJ,hermN,jx,mul_neg,neg_mul,ax]
    have hr : (ℝ ∙ d.val)ᗮ.reflection k=k+(-(2*⟪d.val,k⟫)) • d.val := by
      rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,d.property]
      simp [two_smul,two_mul,add_smul,sub_eq_add_neg]
    rw [hr,alpha_add,alpha_smul,Complex.ofReal_neg]
    module

private theorem lift_reflection (k : ChargeSpatialMomentum) :
    ∃ U, SpatialLift (ℝ ∙ k)ᗮ.reflection U := by
  by_cases hk : k=0
  · subst k
    refine ⟨1,by simp,by simp,by simp,?_⟩
    intro x
    simp only [Submodule.span_zero_singleton,Submodule.bot_orthogonal_eq_top,
      conjTranspose_one,one_mul,mul_one]
    rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ _))]
  · let d : SectorPlane.UnitVector ChargeSpatialMomentum := ⟨‖k‖⁻¹ • k,
        by simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),hk]⟩
    have hs : (ℝ ∙ d.val)=(ℝ ∙ k) := Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hk))) k
    let reflect := fun K : Submodule ℝ ChargeSpatialMomentum => Kᗮ.reflection
    change ∃ U, SpatialLift (reflect (ℝ ∙ k)) U
    rw [←hs]
    exact lift_unit_reflection d

private theorem spatial_lift_exists (R : ChargeSpatialMomentum ≃ₗᵢ[ℝ] ChargeSpatialMomentum) :
    ∃ U, SpatialLift R U := by
  obtain ⟨l,hl,rfl⟩ := R.reflections_generate_dim
  clear hl
  induction l with
  | nil => exact ⟨1,by simp,by simp,by simp,fun _ => by simp⟩
  | cons k ks ih =>
    obtain ⟨A,a1,a2,ab,ax⟩ := lift_reflection k
    obtain ⟨B,b1,b2,bb,bx⟩ := ih
    refine ⟨B*A,?_,?_,?_,?_⟩
    · rw [conjTranspose_mul]
      calc Aᴴ*Bᴴ*(B*A)=Aᴴ*(Bᴴ*B)*A := by noncomm_ring
           _=1 := by rw [b1,mul_one,a1]
    · rw [conjTranspose_mul]
      calc B*A*(Aᴴ*Bᴴ)=B*(A*Aᴴ)*Bᴴ := by noncomm_ring
           _=1 := by rw [a2,mul_one,b2]
    · rw [star_conj_comp,bb,ab]
    · intro x
      rw [star_conj_comp,bx,ax,List.map_cons,List.prod_cons,LinearIsometryEquiv.coe_mul]
      rfl

/-- Every spatial orthogonal change of the intrinsic frame has a unitary
spin lift for the whole current and the physical mass matrix. -/
theorem pair_rotation_current (R : ChargeSpatialMomentum ≃ₗᵢ[ℝ] ChargeSpatialMomentum) :
    ∃ U : DiracMatrix, Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ Uᴴ*euclideanGamma 0*U=euclideanGamma 0 ∧
      ∀ t k, Uᴴ*pairCurrentTest t k*U=pairCurrentTest t (R k) := by
  obtain ⟨U,h,h',hm,hk⟩ := spatial_lift_exists R
  refine ⟨U,h,h',hm,fun t k => ?_⟩
  simp only [pairCurrentTest,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,h,hk]

private abbrev Four := ℝ × ChargeSpatialMomentum

private def boostLinear (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ) : Four →ₗ[ℝ] Four where
  toFun x := pairBoostMotion d η x.1 x.2
  map_add' x y := by
    apply Prod.ext
    · simp only [pairBoostMotion,Prod.fst_add,Prod.snd_add,inner_add_right]; ring
    · simp only [pairBoostMotion,Prod.snd_add,Prod.fst_add,inner_add_right]; module
  map_smul' b x := by
    apply Prod.ext
    · simp only [pairBoostMotion,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,
        smul_eq_mul,RingHom.id_apply]; ring
    · simp only [pairBoostMotion,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,
        smul_eq_mul,RingHom.id_apply]; module

private theorem boost_neg (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ) (x : Four) :
    boostLinear d (-η) (boostLinear d η x)=x := by
  let c := Real.cosh η
  let s := Real.sinh η
  let q := ⟪d.val,x.2⟫
  let a := (c-1)*q+s*x.1
  have inner : ⟪d.val,x.2+a • d.val⟫=q+a := by
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,d.property,one_pow,mul_one]
  have cs : c^2-s^2=1 := Real.cosh_sq_sub_sinh_sq η
  change pairBoostMotion d (-η) (c*x.1+s*q) (x.2+a • d.val)=x
  apply Prod.ext
  · dsimp only [pairBoostMotion]
    rw [inner,Real.cosh_neg,Real.sinh_neg]
    change c*(c*x.1+s*q) + -s*(q+a)=x.1
    dsimp [a]
    linear_combination x.1*cs
  · dsimp only [pairBoostMotion]
    rw [inner,Real.cosh_neg,Real.sinh_neg,add_assoc,←add_smul]
    change x.2+(a+((c-1)*(q+a)+ -s*(c*x.1+s*q))) • d.val=x.2
    have h : a+((c-1)*(q+a)+ -s*(c*x.1+s*q))=0 := by
      dsimp [a]; linear_combination q*cs
    rw [h,zero_smul,add_zero]

private theorem rest_to_future {x : Four} (ht : 0<x.1) (hx : x.1^2-‖x.2‖^2=1) :
    ∃ (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ), boostLinear d η (1,0)=x := by
  by_cases h : x.2=0
  · let e : SectorPlane.UnitVector ChargeSpatialMomentum := ⟨EuclideanSpace.single 0 1, by simp⟩
    have t : x.1=1 := by rw [h,norm_zero] at hx; nlinarith
    refine ⟨e,0,Prod.ext ?_ ?_⟩ <;> simp [boostLinear,pairBoostMotion,h,t]
  · let d : SectorPlane.UnitVector ChargeSpatialMomentum := ⟨‖x.2‖⁻¹ • x.2,
        by simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),h]⟩
    let η := Real.arsinh ‖x.2‖
    have c : Real.cosh η=x.1 := by
      rw [Real.cosh_arsinh,show 1+‖x.2‖^2=x.1^2 by linarith,Real.sqrt_sq ht.le]
    have s : Real.sinh η=‖x.2‖ := Real.sinh_arsinh _
    refine ⟨d,η,Prod.ext ?_ ?_⟩
    · simp [boostLinear,pairBoostMotion,c]
    · simp [boostLinear,pairBoostMotion,s,d,smul_smul,h]

private theorem rest_frame (F : Four →ₗ[ℝ] Four)
    (mass : ∀ x, (F x).1^2-‖(F x).2‖^2=x.1^2-‖x.2‖^2) (rest : F (1,0)=(1,0)) :
    ∃ R : ChargeSpatialMomentum ≃ₗᵢ[ℝ] ChargeSpatialMomentum, ∀ x, F x=(x.1,R x.2) := by
  have time (x : Four) : (F x).1=x.1 := by
    have h := mass (x+(1,0))
    rw [map_add,rest] at h
    simp only [Prod.fst_add,Prod.snd_add,add_zero] at h
    linarith only [show 2*((F x).1-x.1)=0 by linear_combination h-mass x]
  let f : ChargeSpatialMomentum →ₗ[ℝ] ChargeSpatialMomentum :=
    (LinearMap.snd ℝ ℝ ChargeSpatialMomentum).comp (F.comp (LinearMap.inr ℝ ℝ ChargeSpatialMomentum))
  let g : ChargeSpatialMomentum →ₗᵢ[ℝ] ChargeSpatialMomentum :=
    { toLinearMap := f
      norm_map' k := by
        have h := mass (0,k)
        rw [time] at h
        change ‖(F (0,k)).2‖=‖k‖
        nlinarith [norm_nonneg (F (0,k)).2,norm_nonneg k] }
  refine ⟨g.toLinearIsometryEquiv rfl,fun x => Prod.ext (time x) ?_⟩
  change (F x).2=(F (0,x.2)).2
  have split : x=x.1 • (1,0)+(0,x.2) := by ext <;> simp
  conv_lhs => rw [split,map_add,map_smul,rest]
  simp

private theorem lorentz_decomposition (Λ : Four →ₗ[ℝ] Four)
    (mass : ∀ x, (Λ x).1^2-‖(Λ x).2‖^2=x.1^2-‖x.2‖^2) (future : 0<(Λ (1,0)).1) :
    ∃ (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ)
      (R : ChargeSpatialMomentum ≃ₗᵢ[ℝ] ChargeSpatialMomentum), ∀ x, Λ x=boostLinear d η (x.1,R x.2) := by
  obtain ⟨d,η,hrest⟩ := rest_to_future future (by simpa using mass (1,0))
  let F := (boostLinear d (-η)).comp Λ
  have fixF : F (1,0)=(1,0) := by
    change boostLinear d (-η) (Λ (1,0))=(1,0)
    rw [←hrest,boost_neg]
  have massF (x : Four) : (F x).1^2-‖(F x).2‖^2=x.1^2-‖x.2‖^2 :=
    (pair_boost_mass d (-η) (Λ x).1 (Λ x).2).trans (mass x)
  obtain ⟨R,hR⟩ := rest_frame F massF fixF
  refine ⟨d,η,R,fun x => ?_⟩
  rw [←hR]
  change Λ x=boostLinear d η (boostLinear d (-η) (Λ x))
  simpa using (boost_neg d (-η) (Λ x)).symm

private theorem spinBoost_unit (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ) :
    IsUnit (pairSpinBoost d η) := by
  let W := pairSpinBoost d η
  have hW : pairSpinBoost d (-η)*W=1 := by
    simp only [W,pairSpinBoost,neg_div,Real.cosh_neg,Real.sinh_neg,Complex.ofReal_neg,
      add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,alpha_sq]
    linear_combination (norm := module) congrArg (fun z : ℂ => z • (1:DiracMatrix)) (boost_scalars η).2.2
  exact Matrix.isUnit_of_left_inverse hW

/-- Every future-preserving real linear Lorentz transformation on the
intrinsic carrier admits an invertible Dirac spin lift. The statement uses
only preservation of the Minkowski square and the future time orientation.
It applies to each polarized matrix element before spin or momentum sums. -/
theorem lorentz_pair_spin_element (Λ : (ℝ × ChargeSpatialMomentum) →ₗ[ℝ] (ℝ × ChargeSpatialMomentum))
    (mass : ∀ x, (Λ x).1^2-‖(Λ x).2‖^2=x.1^2-‖x.2‖^2) (future : 0<(Λ (1,0)).1) :
    ∃ U : DiracMatrix, IsUnit U ∧ ∀ (x : ℝ × ChargeSpatialMomentum)
      (u v : Matrix (Fin 4) (Fin 1) ℂ),
      pairSpinElement (U*u) (U*v) x.1 x.2=pairSpinElement u v (Λ x).1 (Λ x).2 := by
  obtain ⟨d,η,R,fac⟩ := lorentz_decomposition Λ mass future
  obtain ⟨V,vv,_,_,cv⟩ := pair_rotation_current R
  let W := pairSpinBoost d η
  have uW : IsUnit W := spinBoost_unit d η
  have uV : IsUnit V := Matrix.isUnit_of_left_inverse vv
  refine ⟨V*W,uV.mul uW,?_⟩
  intro x u v
  unfold pairSpinElement
  rw [conjTranspose_mul]
  have h : (uᴴ*(V*W)ᴴ)*pairCurrentTest x.1 x.2*((V*W)*v)=
      uᴴ*((V*W)ᴴ*pairCurrentTest x.1 x.2*(V*W))*v := by simp only [Matrix.mul_assoc]
  rw [h,star_conj_comp,cv,pair_boost_current_matrix,fac]
  rfl

private theorem boost_pair_dual (d : SectorPlane.UnitVector ChargeSpatialMomentum) (η : ℝ) (x y : Four) :
    x.1*(boostLinear d η y).1+⟪x.2,(boostLinear d η y).2⟫ =
    (boostLinear d η x).1*y.1+⟪(boostLinear d η x).2,y.2⟫ := by
  change x.1*(Real.cosh η*y.1+Real.sinh η*⟪d.val,y.2⟫)+
    ⟪x.2,y.2+((Real.cosh η-1)*⟪d.val,y.2⟫+Real.sinh η*y.1) • d.val⟫=_
  change _=(Real.cosh η*x.1+Real.sinh η*⟪d.val,x.2⟫)*y.1+
    ⟪x.2+((Real.cosh η-1)*⟪d.val,x.2⟫+Real.sinh η*x.1) • d.val,y.2⟫
  rw [inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,real_inner_comm d.val x.2]
  ring

/-- For one and the same physical Lorentz motion, the covariant spin sums
move to their new on-shell momenta and the uncontracted matrix element
transforms by the dual action on test components. The pairing below defines
that dual in intrinsic coordinates, without identifying a rotation with its
transpose. No average over spin or polarization occurs. -/
theorem physical_pair_lorentz_covariance
    (Λ : (ℝ × ChargeSpatialMomentum) →ₗ[ℝ] (ℝ × ChargeSpatialMomentum))
    (mass : ∀ x, (Λ x).1^2-‖(Λ x).2‖^2=x.1^2-‖x.2‖^2) (future : 0<(Λ (1,0)).1) :
    ∃ (U : DiracMatrix) (T : (ℝ × ChargeSpatialMomentum) →ₗ[ℝ] (ℝ × ChargeSpatialMomentum)),
      IsUnit U ∧ (∀ x y, x.1*(Λ y).1+⟪x.2,(Λ y).2⟫=(T x).1*y.1+⟪(T x).2,y.2⟫) ∧
      (∀ (x : ℝ × ChargeSpatialMomentum) (u v : Matrix (Fin 4) (Fin 1) ℂ),
        pairSpinElement (U*u) (U*v) x.1 x.2=pairSpinElement u v (T x).1 (T x).2) ∧
      (∀ (b : Bool) {m : ℝ}, 0<m → ∀ (k : ChargeSpatialMomentum),
        let p := Λ (FurtherOptical.energy m k,k)
        p.1=FurtherOptical.energy m p.2 ∧
        U*(((2*FurtherOptical.energy m k:ℝ):ℂ) • seaEnergyBand b m (if b then k else -k))*Uᴴ=
          ((2*FurtherOptical.energy m p.2:ℝ):ℂ) • seaEnergyBand b m (if b then p.2 else -p.2)) := by
  obtain ⟨d,η,R,fac⟩ := lorentz_decomposition Λ mass future
  obtain ⟨V,vv,vu,vb,cv⟩ := pair_rotation_current R
  let W := pairSpinBoost d η
  let U := W*Vᴴ
  let T := (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) R.symm.toLinearEquiv.toLinearMap).comp (boostLinear d η)
  refine ⟨U,T,(spinBoost_unit d η).mul (Matrix.isUnit_of_left_inverse vu),?_,?_,?_⟩
  · intro x y
    rw [fac,boost_pair_dual]
    change _= (boostLinear d η x).1*y.1+⟪R.symm ((boostLinear d η x).2),y.2⟫
    rw [R.symm.inner_map_eq_flip]
    rfl
  · intro x u v
    have rot (t : ℝ) (k : ChargeSpatialMomentum) : V*pairCurrentTest t k*Vᴴ=pairCurrentTest t (R.symm k) := by
      have h := cv t (R.symm k)
      rw [R.apply_symm_apply] at h
      calc
        _ = V*(Vᴴ*pairCurrentTest t (R.symm k)*V)*Vᴴ := by rw [h]
        _ = (V*Vᴴ)*pairCurrentTest t (R.symm k)*(V*Vᴴ) := by noncomm_ring
        _ = _ := by rw [vu,one_mul,mul_one]
    unfold pairSpinElement
    rw [conjTranspose_mul]
    have h : (uᴴ*Uᴴ)*pairCurrentTest x.1 x.2*(U*v)=uᴴ*(Uᴴ*pairCurrentTest x.1 x.2*U)*v := by simp only [Matrix.mul_assoc]
    rw [h,show U=W*Vᴴ by rfl,star_conj_comp,conjTranspose_conjTranspose,pair_boost_current_matrix,rot]
    rfl
  · intro b m hm k p
    have en : FurtherOptical.energy m (R k)=FurtherOptical.energy m k := by simp [FurtherOptical.energy]
    have hp : p=boostLinear d η (FurtherOptical.energy m (R k),R k) := by simpa only [en] using fac (FurtherOptical.energy m k,k)
    have rot : Vᴴ*(((2*FurtherOptical.energy m k:ℝ):ℂ) • seaEnergyBand b m (if b then k else -k))*V=
        ((2*FurtherOptical.energy m (R k):ℝ):ℂ) • seaEnergyBand b m (if b then R k else -R k) := by
      rw [covariant_sea_spin_sum b hm,covariant_sea_spin_sum b hm,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,vb,cv,en]
    rw [hp]
    refine ⟨pair_boost_energy d η hm (R k),?_⟩
    change (W*Vᴴ)*_*(W*Vᴴ)ᴴ=_
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    calc
      _ = W*(Vᴴ*(((2*FurtherOptical.energy m k:ℝ):ℂ) • seaEnergyBand b m (if b then k else -k))*V)*Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [rot]; exact pair_boost_sea_spin_sum b d η hm (R k)

private theorem sea_projection (b : Bool) {m : ℝ} (hm : 0<m) (k : ChargeSpatialMomentum) :
    (seaEnergyBand b m k)ᴴ=seaEnergyBand b m k ∧ seaEnergyBand b m k*seaEnergyBand b m k=seaEnergyBand b m k := by
  let A := FurtherOptical.projector (FurtherOptical.coefficients m 0 k)
  have a : Aᴴ=A := FurtherOptical.projector_adjoint _
  have aa : A*A=A := FurtherOptical.projector_idempotent _ (FurtherOptical.coefficients_norm_sq hm le_rfl k)
  cases b
  · exact ⟨a,aa⟩
  · change (1-A)ᴴ=1-A ∧ (1-A)*(1-A)=1-A
    rw [conjTranspose_sub,conjTranspose_one,a]
    simp [mul_sub,sub_mul,aa]

private theorem normalized_band_isometry {S P Q : DiracMatrix} {f g : ℝ} (hf : 0<f) (hg : 0<g)
    (hu : IsUnit S) (pa : Pᴴ=P) (pp : P*P=P) (qq : Q*Q=Q)
    (spin : S*((2*f:ℝ):ℂ) • P*Sᴴ=((2*g:ℝ):ℂ) • Q) :
    let V := ((Real.sqrt (f/g):ℝ):ℂ) • (S*P)
    Vᴴ*V=P ∧ V*Vᴴ=Q := by
  let r : ℂ := ((g/f:ℝ):ℂ)
  have f0 : (f:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hf.ne'
  have g0 : (g:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have h : S*P*Sᴴ=r • Q := by
    rw [mul_smul_comm,smul_mul_assoc] at spin
    have h := congrArg (fun X : DiracMatrix => ((2*(f:ℂ))⁻¹) • X) spin
    dsimp only at h
    push_cast at h
    rw [smul_smul,inv_mul_cancel₀ (mul_ne_zero (by norm_num) f0),one_smul,smul_smul] at h
    exact h.trans (congrArg (fun z : ℂ => z • Q) (by dsimp [r]; push_cast; field_simp))
  have f' : (S*P)ᴴ*(S*P)=r • P := by
    apply (show IsUnit Sᴴ from hu.star).mul_right_cancel
    apply hu.mul_left_cancel
    rw [conjTranspose_mul,pa]
    calc
      _=(S*P*Sᴴ)*(S*P*Sᴴ) := by noncomm_ring
      _=r • (S*P*Sᴴ) := by rw [h,smul_mul_smul_comm,qq,smul_smul]
      _=_ := by simp only [mul_smul_comm,smul_mul_assoc,mul_assoc]
  have g' : (S*P)*(S*P)ᴴ=r • Q := by
    rw [conjTranspose_mul,pa,←mul_assoc,show S*P*P=S*P by rw [mul_assoc,pp],h]
  let c : ℂ := Real.sqrt (f/g)
  have cc : c*c=((f/g:ℝ):ℂ) := by dsimp only [c]; exact_mod_cast Real.mul_self_sqrt (div_pos hf hg).le
  have cr : c*c*r=1 := by rw [cc]; dsimp [r]; push_cast; field_simp
  have cstar : star c=c := by simp only [c,Complex.star_def,Complex.conj_ofReal]
  intro V
  change (c • (S*P))ᴴ*(c • (S*P))=P ∧ (c • (S*P))*(c • (S*P))ᴴ=Q
  simp only [conjTranspose_smul,cstar,smul_mul_smul_comm,f',g',smul_smul,cr,one_smul,true_and]

/-- The Wigner map on each normalized spin fiber is an actual partial
isometry. Its adjoint products are exactly the original and transported
energy-band projections. The covariant measure supplies the square root
of the ratio of energies. -/
theorem physical_pair_spin_fibers
    (Λ : (ℝ × ChargeSpatialMomentum) →ₗ[ℝ] (ℝ × ChargeSpatialMomentum))
    (mass : ∀ x, (Λ x).1^2-‖(Λ x).2‖^2=x.1^2-‖x.2‖^2) (future : 0<(Λ (1,0)).1) :
    ∃ U : DiracMatrix, IsUnit U ∧ ∀ (b : Bool) {m : ℝ}, 0<m → ∀ k : ChargeSpatialMomentum,
      let E := FurtherOptical.energy m k
      let p := Λ (E,k)
      let P := seaEnergyBand b m (if b then k else -k)
      let Q := seaEnergyBand b m (if b then p.2 else -p.2)
      let V := ((Real.sqrt (E/p.1):ℝ):ℂ) • (U*P)
      Vᴴ*V=P ∧ V*Vᴴ=Q := by
  obtain ⟨U,_,hu,_,_,hs⟩ := physical_pair_lorentz_covariance Λ mass future
  refine ⟨U,hu,?_⟩
  intro b m hm k E p P Q V
  obtain ⟨ep,spin⟩ := hs b hm k
  change p.1=FurtherOptical.energy m p.2 at ep
  rw [←ep] at spin
  exact normalized_band_isometry (FurtherOptical.energy_pos hm k) (ep ▸ FurtherOptical.energy_pos hm p.2)
    hu (sea_projection b hm _).1 (sea_projection b hm _).2 (sea_projection b hm _).2 spin

end UV.PairCurvature
