import Mathlib.Algebra.DualNumber
import UV.Convergence
import UV.ContinueCompressedModesFockWick
import UV.ContinueCompressedModesPairWard
import UV.ContinuePairBoostRawResponse

/-! Vacuum selection for the number-preserving kinetic and pair-curvature
vertices. The two species occupy disjoint sets of spin slots. -/

noncomputable section
open Matrix MeasureTheory
namespace UV.PairCurvature.Vacuum

abbrev Slot := Fin 4 ⊕ Fin 4
abbrev OneParticle := Slot → ℂ
abbrev State := UV.FermionWick.Fock OneParticle
abbrev Vertex := Module.End ℂ State

private def orbital (i : Slot) : OneParticle := Pi.single i 1
private def generator (i : Slot) : State := ExteriorAlgebra.ι ℂ (orbital i)
private def create (i : Slot) : Vertex := LinearMap.mulLeft ℂ (generator i)
private def remove (i : Slot) : Vertex := FermionWick.annihilate (LinearMap.proj i)

private theorem remove_vac (i : Slot) : remove i 1=0 := CliffordAlgebra.contractLeft_one ..
private theorem vac_create (i : Slot) (z : State) : FermionWick.vacuum (create i z)=0 := by
  change FermionWick.vacuum (generator i*z)=0
  simp [generator,FermionWick.vacuum]

private theorem remove_generator (i j : Slot) (z : State) :
    remove i (create j z)=(if i=j then (1:ℂ) else 0) • z-create j (remove i z) := by
  have hij : (LinearMap.proj i : OneParticle →ₗ[ℂ] ℂ) (orbital j)=(if i=j then 1 else 0) := by
    change (Pi.single j 1 : OneParticle) i=_
    simp [Pi.single_apply]
  rw [←hij]
  exact CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ OneParticle)) (d := LinearMap.proj i) (orbital j) z

/-- Any one-particle transfer, including a momentum-changing magnetic
kinetic transfer on a space of smooth packets, preserves both the Fock
vacuum and its degree-zero functional. No finite-rank hypothesis enters. -/
theorem free_transfer_vacuum {M : Type*} [AddCommGroup M] [Module ℂ M] (T : M →ₗ[ℂ] M) :
    ExteriorAlgebra.map T (1 : FermionWick.Fock M)=1 ∧
    ∀ z : FermionWick.Fock M, FermionWick.vacuum (ExteriorAlgebra.map T z)=FermionWick.vacuum z := by
  have h : FermionWick.vacuum.comp (ExteriorAlgebra.map T)=FermionWick.vacuum := by
    apply ExteriorAlgebra.hom_ext
    ext m
    simp [FermionWick.vacuum]
  exact ⟨map_one _,fun z => congrArg (fun f : FermionWick.Fock M →ₐ[ℂ] ℂ => f z) h⟩

/-- The difference of two arbitrary number-preserving background slice
transfers vanishes at either vacuum end, even beside an independent source
insertion. Hence their first and mixed kinetic variations cannot supply a
missing vacuum contact through an off-diagonal momentum kernel. -/
theorem kinetic_transfer_variation {M : Type*} [AddCommGroup M] [Module ℂ M] (S T : M →ₗ[ℂ] M)
    (G : FermionWick.Fock M →ₗ[ℂ] FermionWick.Fock M) :
    let Δ := (ExteriorAlgebra.map S).toLinearMap-(ExteriorAlgebra.map T).toLinearMap
    FermionWick.vacuum (G (Δ 1))=0 ∧ ∀ z, FermionWick.vacuum (Δ (G z))=0 := by
  intro Δ
  simp only [Δ,LinearMap.sub_apply,AlgHom.toLinearMap_apply,map_one,sub_self,map_zero,map_sub,
    (free_transfer_vacuum S).2,(free_transfer_vacuum T).2,implies_true,true_and]

/-- Normal-ordered number-preserving derivative. Allowing all one-particle
matrices also includes independent particle/hole kinetic and temporal sources. -/
def kinetic (A : Matrix Slot Slot ℂ) : Vertex :=
  ∑ i, ∑ j, A i j • (create i).comp (remove j)

/-- Pair addition plus its adjoint in the same particle/hole basis. -/
def pair (K : DiracMatrix) : Vertex :=
  ∑ i, ∑ j, (K i j • (create (.inl i)).comp (create (.inr j)) +
    star (K i j) • (remove (.inr j)).comp (remove (.inl i)))

private def pairKet (K : DiracMatrix) : State := ∑ i, ∑ j,
  K i j • create (.inl i) (create (.inr j) 1)

private theorem kinetic_right (A : Matrix Slot Slot ℂ) : kinetic A 1=0 := by
  simp [kinetic,LinearMap.sum_apply,remove_vac]

private theorem kinetic_left (A : Matrix Slot Slot ℂ) (z : State) :
    FermionWick.vacuum (kinetic A z)=0 := by
  simp [kinetic,LinearMap.sum_apply,vac_create]

private theorem pair_right (K : DiracMatrix) : pair K 1=pairKet K := by
  simp [pair,pairKet,LinearMap.sum_apply,remove_vac]

private theorem pair_vac (K : DiracMatrix) : FermionWick.vacuum (pair K 1)=0 := by
  simp [pair_right,pairKet,vac_create]

/-- Normal ordering fixes every number-preserving and single-pair vacuum
contact at zero, for any background values of the two coefficient matrices. -/
theorem source_vacuum_zero (K : Matrix Slot Slot ℂ) (A : DiracMatrix) :
    FermionWick.vacuum ((kinetic K+pair A) 1)=0 := by
  rw [LinearMap.add_apply,kinetic_right,zero_add,pair_vac]

private theorem ordered_pair_slots (h l i j : Fin 4) :
    remove (.inr l) (remove (.inl h) (create (.inl i) (create (.inr j) 1))) =
      (if h=i ∧ l=j then 1 else 0) := by
  rw [remove_generator,remove_generator]
  simp only [Sum.inl_injective.eq_iff,Sum.inl_ne_inr,if_false,zero_smul,remove_vac,map_zero,
    sub_zero,map_smul,remove_generator,Sum.inr_injective.eq_iff]
  by_cases hh : h=i <;> by_cases hl : l=j <;> simp [hh,hl]

private theorem read_ket (B : DiracMatrix) (i j : Fin 4) : remove (.inr j) (remove (.inl i) (pairKet B))=B i j • (1:State) := by
  simp only [pairKet,map_sum,map_smul,ordered_pair_slots]
  simp [ite_and,smul_ite,Finset.sum_ite_irrel]

/-- The two distinct species yield the Hilbert–Schmidt spin contraction
with its fermionic sign, before integrating either momentum. -/
theorem pair_vacuum_trace (A B : DiracMatrix) :
    FermionWick.vacuum (pair A (pairKet B))=(Aᴴ*B).trace := by
  classical
  simp only [pair,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    map_sum,map_add,map_smul,vac_create,mul_zero,zero_add,read_ket,map_one,smul_eq_mul,mul_one]
  rw [Finset.sum_comm]
  rfl

private def transferMultiplier (E F t : ℝ) : OneParticle →ₗ[ℂ] OneParticle where
  toFun v := fun i => ((Real.exp (-t*Sum.elim (fun _ => E) (fun _ => F) i):ℝ):ℂ)*v i
  map_add' v w := by ext i; exact mul_add ..
  map_smul' a v := by ext i; change _*(a*v i)=a*(_*v i); ring

/-- Free number-preserving transfer on the exterior algebra of the two sets
of spin modes with their independently specified positive shell roots. -/
def transfer (E F t : ℝ) : State →ₐ[ℂ] State := ExteriorAlgebra.map (transferMultiplier E F t)

private theorem transfer_generator (E F t : ℝ) (i : Slot) :
    transfer E F t (generator i)=((Real.exp (-t*(Sum.elim (fun _ => E) (fun _ => F) i)):ℝ):ℂ) • generator i := by
  rw [transfer,generator,ExteriorAlgebra.map_apply_ι,←map_smul]
  congr 1
  ext j
  by_cases h : j=i <;> simp [transferMultiplier,orbital,h]

private theorem transfer_ket (E F t : ℝ) (B : DiracMatrix) :
    transfer E F t (pairKet B)=((Real.exp (-(E+F)*t):ℝ):ℂ) • pairKet B := by
  unfold pairKet
  simp only [map_sum,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change B i j • transfer E F t (generator (.inl i)*(generator (.inr j)*1))=_
  rw [map_mul,map_mul,map_one,transfer_generator,transfer_generator]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]
  change _ • (generator (.inl i)*generator (.inr j))=
    (↑(Real.exp (-(E+F)*t))*B i j:ℂ) • (generator (.inl i)*(generator (.inr j)*1))
  rw [mul_one,show -(E+F)*t= -t*E+ -t*F by ring,Real.exp_add,Complex.ofReal_mul]
  module

/-- The complete time-ordered vacuum coefficient from first-order kinetic and
pair vertices, and second-order kinetic and dressing contacts. All contact
and mixed terms vanish by the actual vacuum action of their operators. -/
def timeResponse (E F t : ℝ) (H J C : Matrix Slot Slot ℂ) (A B D : DiracMatrix) : ℂ :=
  FermionWick.vacuum ((kinetic H+pair A) (transfer E F t ((kinetic J+pair B) 1))) +
    FermionWick.vacuum ((kinetic C+pair D) 1)

theorem ordered_vacuum_response (E F t : ℝ) (H J C : Matrix Slot Slot ℂ) (A B D : DiracMatrix) :
    timeResponse E F t H J C A B D = (Real.exp (-(E+F)*t):ℂ)*(Aᴴ*B).trace := by
  simp only [timeResponse,LinearMap.add_apply,kinetic_right,zero_add,pair_right,
    map_add,kinetic_left,transfer_ket,map_smul,pair_vacuum_trace,smul_eq_mul]
  have vac : FermionWick.vacuum (pairKet D)=0 := by rw [←pair_right]; exact pair_vac _
  rw [vac,add_zero]

private theorem physical_spin_trace (m ℓ : ℝ) (P k : ChargeSpatialMomentum) (i j l h : Fin 4) :
    ((physicalPairTensor m ℓ P k i j)ᴴ*physicalPairTensor m ℓ P k l h).trace =
      (Real.exp (-(2*ℓ^4)*invariantMassSq m P k^2):ℂ) *
      ((spinTensor m P k i j)ᴴ*spinTensor m P k l h).trace := by
  let a := Real.exp (-(ℓ^4)*invariantMassSq m P k^2)
  have e : Real.exp (-(2*ℓ^4)*invariantMassSq m P k^2)=a*a := by
    rw [←Real.exp_add]; congr 1; ring
  rw [e,Complex.ofReal_mul]
  simp only [physicalPairTensor,conjTranspose_smul,smul_mul_smul_comm,Matrix.trace_smul,smul_eq_mul,
    Complex.star_def,map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal]
  change _=((a:ℂ)*a)*_
  dsimp [a]
  linear_combination (norm := ring) -((Real.exp (-(ℓ^4)*invariantMassSq m P k^2):ℂ)^2 *
    ((spinTensor m P k i j)ᴴ*spinTensor m P k l h).trace)*Complex.I_sq

/-- Fourier transformation of the actual vacuum component at fixed relative
momentum gives its original two-pole kernel, with either real frequency. -/
theorem physical_ordered_raw {m : ℝ} (hm : 0<m) (ℓ ω : ℝ) (P k : ChargeSpatialMomentum)
    (i j l h : Fin 4) (H J C : Matrix Slot Slot ℂ) (D : DiracMatrix) :
    (∫ t in Set.Ioi (0:ℝ), Complex.exp (-Complex.I*(ω:ℂ)*(t:ℂ))*
      timeResponse (FurtherOptical.energy m k) (FurtherOptical.energy m (P-k)) t H J C
        (physicalPairTensor m ℓ P k i j) (physicalPairTensor m ℓ P k l h) D) = rawTransfer m ℓ ω P k i j l h := by
  let E := relativeEnergy m P k
  have pos : 0<E := add_pos (FurtherOptical.energy_pos hm _) (FurtherOptical.energy_pos hm _)
  simp only [ordered_vacuum_response,physical_spin_trace,←mul_assoc]
  have combine (t : ℝ) : Complex.exp (-Complex.I*(ω:ℂ)*(t:ℂ))*
      (Real.exp (-(FurtherOptical.energy m k+FurtherOptical.energy m (P-k))*t):ℂ) =
      Complex.exp (-((E:ℂ)+Complex.I*(ω:ℂ))*(t:ℂ)) := by
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    dsimp [E,relativeEnergy]
    push_cast
    ring
  simp only [combine,MeasureTheory.integral_mul_const,ordered_pair_frequency pos,rawTransfer]
  change _=_/((E:ℂ)+Complex.I*(ω:ℂ))
  ring

/-- The equal-time curvature insertion creates a square-integrable spin
wave in the full relative momentum at fixed total momentum, even before
free transfer. Its squared norm is summed over both spin indices. -/
theorem physical_pair_wave_square_integrable {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ)
    (P : ChargeSpatialMomentum) (i j : Fin 4) :
    Integrable (fun k => chargeInclusiveSquare (physicalPairTensor m ℓ P k i j)) := by
  let E := relativeEnergy m P
  let s := invariantMassSq m P
  let b := 2*ℓ^4-2*(ℓ/2)^4
  have bp : 0<b := by dsimp [b]; ring_nf; positivity
  let g (k : ChargeSpatialMomentum) := E k*Real.exp (-(b*(s k)^2))
  let A (k : ChargeSpatialMomentum) := rawTransfer m (ℓ/2) 0 P k i j i j
  have hi : Integrable A := rawTransfer_integrable hm (half_pos hℓ) 0 P i j i j
  have ep (k) : 0<E k := add_pos (FurtherOptical.energy_pos hm _) (FurtherOptical.energy_pos hm _)
  have eq (k) : chargeInclusiveSquare (physicalPairTensor m ℓ P k i j)=g k*(A k).re := by
    rw [chargeInclusiveSquare_eq_trace,physical_spin_trace]
    change _ = (_ : ℝ)* (rawTransfer m (ℓ/2) 0 P k i j i j).re
    rw [show g k * (rawTransfer m (ℓ/2) 0 P k i j i j).re =
        (((g k:ℝ):ℂ)*rawTransfer m (ℓ/2) 0 P k i j i j).re by simp]
    congr 1
    have ex : Real.exp (-(2*ℓ^4)*(s k)^2)=Real.exp (-(b*(s k)^2))*Real.exp (-(2*(ℓ/2)^4)*(s k)^2) := by
      rw [←Real.exp_add]; congr 1; dsimp [b]; ring
    change (Real.exp (-(2*ℓ^4)*(s k)^2):ℂ)*_=_
    rw [ex,rawTransfer]
    dsimp only [g]
    simp only [Complex.ofReal_mul,Complex.ofReal_zero,mul_zero,add_zero]
    change _=(((E k:ℂ)*_)*(_/((E k):ℂ)))
    field_simp [(Complex.ofReal_ne_zero.mpr (ep k).ne')]
    dsimp only [s]
    ring
  have gc : Continuous g := (continuous_relativeEnergy m P).mul
    (Real.continuous_exp.comp ((continuous_const.mul ((continuous_invariantMassSq m P).pow 2)).neg))
  have bound (k) : ‖g k‖≤2+‖P‖^2+1/b := by
    let z := s k
    let a := Real.exp (-(b*z^2))
    have a0 : 0≤a := (Real.exp_pos _).le
    have a1 : a≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg bp.le (sq_nonneg _)))
    have ec : (E k)^2=z+‖P‖^2 := by dsimp [z,s,E,invariantMassSq]; ring
    have e : E k≤(2+‖P‖^2)+z^2 := by
      nlinarith [sq_nonneg (E k-1/2),sq_nonneg (z-1/2)]
    have za : z^2*a≤1/b := by simpa [a] using pow_mul_exp_neg_le bp (sq_nonneg z) 1
    change ‖E k*a‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (ep k).le a0)]
    have c := mul_le_mul_of_nonneg_right e a0
    rw [add_mul] at c
    nlinarith [mul_le_mul_of_nonneg_left a1 (show 0≤2+‖P‖^2 by positivity)]
  simp_rw [eq]
  exact hi.re.bdd_mul (μ:=volume) gc.aestronglyMeasurable ⟨_,bound⟩

abbrev PairSpinSpace := EuclideanSpace ℂ (Fin 4 × Fin 4)

/-- The free continuum pair wave in its sixteen particle/hole spin entries. -/
def pairWave (m ℓ : ℝ) (P : ChargeSpatialMomentum) (i j : Fin 4) (k : ChargeSpatialMomentum) : PairSpinSpace :=
  WithLp.toLp 2 (fun a => physicalPairTensor m ℓ P k i j a.1 a.2)

private theorem wave_sq (m ℓ : ℝ) (P k : ChargeSpatialMomentum) (i j : Fin 4) :
    ‖pairWave m ℓ P i j k‖^2=chargeInclusiveSquare (physicalPairTensor m ℓ P k i j) := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp [pairWave,chargeInclusiveSquare,Complex.sq_norm]

private theorem wave_continuous {m : ℝ} (hm : 0<m) (ℓ : ℝ) (P : ChargeSpatialMomentum) (i j : Fin 4) :
    Continuous (pairWave m ℓ P i j) := by
  have hc := FurtherOptical.coefficients_continuous (τ:=0) hm
  have slash (k l : Fin 4) : Continuous (fun p : DiracMomentum => diracSlash p k l) := by
    simp only [diracSlash,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have band (b : Bool) (a d : Fin 4) : Continuous (fun k => seaEnergyBand b m k a d) := by
    cases b <;> simp only [seaEnergyBand,Bool.false_eq_true,if_false,if_true,FurtherOptical.projector,
      Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] <;> fun_prop (disch := exact (slash _ _).comp hc)
  have block (s a d : Fin 4) : Continuous (fun k => currentBlock m P k s a d) := by
    simp only [currentBlock,Matrix.mul_apply]
    fun_prop (disch := first | exact band .. | exact (band false _ _).comp (continuous_id.sub_const P))
  have denom (k) : invariantMassSq m P k≠0 :=
    ((show 0<4*m^2 by positivity).trans_le (invariantMassSq_threshold hm P k)).ne'
  have invmass : Continuous (fun k => ((invariantMassSq m P k:ℂ)⁻¹)) :=
    (Complex.continuous_ofReal.comp (continuous_invariantMassSq m P)).inv₀ (fun k => Complex.ofReal_ne_zero.mpr (denom k))
  have coord (s : Fin 4) : Continuous (fun k => totalComponent m P k s) :=
    Fin.cases (continuous_relativeEnergy m P) (fun _ => continuous_const) s
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 × Fin 4 => ℂ)).comp
  apply continuous_pi
  intro v
  dsimp only [physicalPairTensor,spinTensor,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  fun_prop (disch := first | exact block .. | exact coord .. | exact invmass | exact fun k => Complex.ofReal_ne_zero.mpr (denom k) | exact denom _)

theorem physical_pair_wave_memLp {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : ChargeSpatialMomentum) (i j : Fin 4) :
    MemLp (pairWave m ℓ P i j) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (wave_continuous hm ℓ P i j).aestronglyMeasurable).mpr
  simpa only [wave_sq] using physical_pair_wave_square_integrable hm hℓ P i j

private theorem pair_inner (m ℓ : ℝ) (P k : ChargeSpatialMomentum) (i j l h : Fin 4) :
    inner ℂ (pairWave m ℓ P i j k) (pairWave m ℓ P l h k)=
      ((physicalPairTensor m ℓ P k i j)ᴴ*physicalPairTensor m ℓ P k l h).trace := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  exact mul_comm ..

/-- The two-particle Hilbert-space matrix element of the free transfer,
including the continuum momentum measure. Both states are in L² before
the relative Euclidean-time evolution. -/
theorem physical_pair_hilbert_transfer {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : ChargeSpatialMomentum)
    {t : ℝ} (ht : 0≤t) (i j l h : Fin 4) :
    let f := pairWave m ℓ P i j
    let g := fun k => (Real.exp (-relativeEnergy m P k*t):ℂ) • pairWave m ℓ P l h k
    ∃ (hf : MemLp f 2 volume) (hg : MemLp g 2 volume),
      inner ℂ (hf.toLp f) (hg.toLp g)=∫ k, (Real.exp (-relativeEnergy m P k*t):ℂ)*
        ((physicalPairTensor m ℓ P k i j)ᴴ*physicalPairTensor m ℓ P k l h).trace := by
  intro f g
  have hf := physical_pair_wave_memLp hm hℓ P i j
  have hj := physical_pair_wave_memLp hm hℓ P l h
  have hg : MemLp g 2 volume := by
    refine hj.of_le ?_ <| ae_of_all _ fun k => ?_
    · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_relativeEnergy m P).neg.mul continuous_const))).smul (wave_continuous hm ℓ P l h)).aestronglyMeasurable
    · have ep : 0≤relativeEnergy m P k := (add_pos (FurtherOptical.energy_pos hm _) (FurtherOptical.energy_pos hm _)).le
      change ‖(Real.exp (-relativeEnergy m P k*t):ℂ) • _‖≤_
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ep) ht))
  refine ⟨hf,hg,?_⟩
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with k hx hy
  rw [hx,hy]
  change inner ℂ (pairWave m ℓ P i j k) (_ • pairWave m ℓ P l h k)=_
  rw [inner_smul_right,pair_inner]

/-- Unsummed source response in the original relative momentum and positive
relative time. The kinetic and dressing variations can depend on the modes. -/
def physicalTime (m ℓ ω : ℝ) (P : ChargeSpatialMomentum) (i j l h : Fin 4)
    (H J C : ChargeSpatialMomentum → Matrix Slot Slot ℂ) (D : ChargeSpatialMomentum → DiracMatrix)
    (z : ChargeSpatialMomentum × ℝ) : ℂ :=
  Complex.exp (-Complex.I*(ω:ℂ)*(z.2:ℂ))*
    timeResponse (FurtherOptical.energy m z.1) (FurtherOptical.energy m (P-z.1)) z.2
      (H z.1) (J z.1) (C z.1) (physicalPairTensor m ℓ P z.1 i j) (physicalPairTensor m ℓ P z.1 l h) (D z.1)

/-- Absolute joint convergence in the physical relative spin-transfer
momentum and positive relative time, including all proposed contacts.
The angular-frequency integral yields the same raw tensor as the two-pole
calculation. -/
theorem physical_ordered_joint {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (ω : ℝ) (P : ChargeSpatialMomentum)
    (i j l h : Fin 4) (H J C : ChargeSpatialMomentum → Matrix Slot Slot ℂ) (D : ChargeSpatialMomentum → DiracMatrix) :
    let μ := (volume : Measure ChargeSpatialMomentum).prod (volume.restrict (Set.Ioi (0:ℝ)))
    let f := physicalTime m ℓ ω P i j l h H J C D
    Integrable f μ ∧ (∫ z, f z ∂μ)=∫ k, rawTransfer m ℓ ω P k i j l h := by
  intro μ f
  let E := relativeEnergy m P
  let A := fun k => rawTransfer m ℓ 0 P k i j l h
  let ν := volume.restrict (Set.Ioi (0:ℝ))
  have ep (k) : 0<E k := add_pos (FurtherOptical.energy_pos hm _) (FurtherOptical.energy_pos hm _)
  have ai : Integrable A := rawTransfer_integrable hm hℓ 0 P i j l h
  have eq (k : ChargeSpatialMomentum) (t : ℝ) :
      f (k,t)=Complex.exp (-((E k:ℂ)+Complex.I*(ω:ℂ))*(t:ℂ))*((E k:ℂ)*A k) := by
    simp only [f,physicalTime,ordered_vacuum_response,physical_spin_trace]
    have he : (E k:ℂ)*A k = (Real.exp (-(2*ℓ^4)*invariantMassSq m P k^2):ℂ)*
        ((spinTensor m P k i j)ᴴ*spinTensor m P k l h).trace := by
      dsimp only [A,rawTransfer]
      simp only [Complex.ofReal_zero,mul_zero,add_zero]
      change (E k:ℂ)*(_/(E k:ℂ))=_
      field_simp [(Complex.ofReal_ne_zero.mpr (ep k).ne')]
    rw [he,←mul_assoc,Complex.ofReal_exp,←Complex.exp_add]
    congr 2
    dsimp [E,relativeEnergy]
    push_cast
    ring
  have em : Measurable E := (continuous_relativeEnergy m P).measurable
  have norm_eq (k : ChargeSpatialMomentum) (t : ℝ) :
      ‖f (k,t)‖=Real.exp (-(E k)*t)*(E k*‖A k‖) := by
    rw [eq,norm_mul,Complex.norm_exp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (ep k).le]
    simp [Complex.mul_re]
  have meas : AEStronglyMeasurable f μ := by
    have ha : AEStronglyMeasurable (fun z : ChargeSpatialMomentum × ℝ => A z.1) μ :=
      ai.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hf : f=fun z => Complex.exp (-((E z.1:ℂ)+Complex.I*(ω:ℂ))*(z.2:ℂ))*((E z.1:ℂ)*A z.1) :=
      funext fun z => eq z.1 z.2
    rw [hf]
    apply AEStronglyMeasurable.mul _ ((Complex.measurable_ofReal.comp (em.comp measurable_fst)).aestronglyMeasurable.mul ha)
    exact (show Measurable (fun z : ChargeSpatialMomentum × ℝ => Complex.exp (-((E z.1:ℂ)+Complex.I*(ω:ℂ))*(z.2:ℂ))) by fun_prop).aestronglyMeasurable
  have cost (k) : (∫ t, ‖f (k,t)‖ ∂ν)=‖A k‖ := by
    simp only [norm_eq,ν,integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr (ep k)),
      mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]
    field_simp [(ep k).ne']
  have joint : Integrable f μ := by
    refine (integrable_prod_iff meas).mpr ⟨ae_of_all _ fun k => ?_,?_⟩
    · have ht : (-((E k:ℂ)+Complex.I*(ω:ℂ))).re<0 := by simpa using ep k
      have hi := (integrableOn_exp_mul_complex_Ioi ht 0).mul_const ((E k:ℂ)*A k)
      exact hi.congr (ae_of_all _ fun t => (eq k t).symm)
    · change Integrable (fun k => ∫ t, ‖f (k,t)‖ ∂ν)
      simpa only [cost] using ai.norm
  refine ⟨joint,?_⟩
  rw [integral_prod _ joint]
  apply integral_congr_ae <| ae_of_all _ fun k => physical_ordered_raw hm ℓ ω P k i j l h (H k) (J k) (C k) (D k)

/-- Apply the actual antiparticle and particle annihilators to read a
vacuum-to-pair matrix element resolved in both spin coordinates. -/
def readPair (i j : Fin 4) (z : State) : ℂ :=
  FermionWick.vacuum (remove (.inr j) (remove (.inl i) z))

theorem pair_source_matrix (K : Matrix Slot Slot ℂ) (A : DiracMatrix) (i j : Fin 4) :
    readPair i j ((kinetic K+pair A) 1)=A i j := by
  simp [readPair,kinetic_right,pair_right,read_ket]

/-- Matrix element of the action's zero-background tensor in both charged
spin slots, with the invariant denominator and its original complex phase. -/
theorem curvature_pair_matrix_element (m ℓ : ℝ) (P k : ChargeSpatialMomentum)
    (ν μ a b : Fin 4) :
    readPair a b (pair (physicalPairTensor m ℓ P k ν μ) 1)=
      (-Complex.I*(Real.exp (-(ℓ^4)*invariantMassSq m P k^2):ℂ)) *
      (((totalComponent m P k ν:ℂ)*currentBlock m P k μ a b-
        (totalComponent m P k μ:ℂ)*currentBlock m P k ν a b)/(invariantMassSq m P k:ℂ)) := by
  simp only [readPair,pair_right,read_ket,map_smul,map_one,smul_eq_mul,mul_one,
    physicalPairTensor,spinTensor,Matrix.smul_apply,Matrix.sub_apply]
  ring

/-- The first variation of the field-strength vertex, including the time
component of the same pair momentum. Number-preserving insertions drop
out on the vacuum at each spin component. -/
theorem vacuum_source_current {m : ℝ} (hm : 0<m) (ℓ : ℝ) (P k : ChargeSpatialMomentum)
    (j a b : Fin 4) (K : Fin 4 → Matrix Slot Slot ℂ) :
    Complex.I * (∑ i : Fin 4, ((metricSign i*totalComponent m P k i:ℝ):ℂ) *
      readPair a b ((kinetic (K i)+pair (physicalPairTensor m ℓ P k i j)) 1)) =
      (Real.exp (-(ℓ^4)*invariantMassSq m P k^2):ℂ)*currentBlock m P k j a b := by
  simpa only [pair_source_matrix,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply] using
    congrArg (fun X : DiracMatrix => X a b) (physical_pair_current hm ℓ P k j)

private def fieldStrength (φ : Fin 4 → Fin 4 → ℂ)
    (Q : DiracMomentum) (u : SectorPlane.UnitVector DiracMomentum) (a : Fin 4 × Fin 4) :=
  φ a.1 a.2 * (((Q a.1*u.val a.2-Q a.2*u.val a.1)/2:ℝ):ℂ)

/-- Contraction by both external field strengths, on the intrinsic carrier,
with its full unbounded relative momentum and positive Euclidean time. -/
def orderedSource (φ : Fin 4 → Fin 4 → ℂ) (m ℓ ω : ℝ) (P : ChargeSpatialMomentum) (Q : DiracMomentum)
    (u v : SectorPlane.UnitVector DiracMomentum)
    (H J C : ChargeSpatialMomentum → Matrix Slot Slot ℂ) (D : ChargeSpatialMomentum → DiracMatrix) : ℂ :=
  ∑ a : Fin 4 × Fin 4, ∑ b : Fin 4 × Fin 4,
    fieldStrength φ Q u a*star (fieldStrength φ Q v b)*
      ∫ z, physicalTime m ℓ ω P b.1 b.2 a.1 a.2 H J C D z
        ∂(volume : Measure ChargeSpatialMomentum).prod (volume.restrict (Set.Ioi (0:ℝ)))

/-- Identification of both time orderings of the complete spin-resolved
vacuum calculation with the original relative two-source response. -/
theorem ordered_source_identification (φ : Fin 4 → Fin 4 → ℂ) {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ)
    (ω : ℝ) (P : ChargeSpatialMomentum) (Q : DiracMomentum) (u v : SectorPlane.UnitVector DiracMomentum)
    (H J C : ChargeSpatialMomentum → Matrix Slot Slot ℂ) (D : ChargeSpatialMomentum → DiracMatrix) :
    orderedSource φ m ℓ ω P Q u v H J C D + orderedSource φ m ℓ (-ω) P Q v u J H C D=
      relativeTwoSourceResponse φ m ℓ ω P Q u v := by
  unfold orderedSource
  simp only [(physical_ordered_joint hm hℓ ..).2]
  rfl

/-- Uniform quadratic soft bound at every fixed bounded spatial transfer for
this vacuum source. External test directions retain their unit norms. -/
theorem complete_vacuum_source_quadratic (φ : Fin 4 → Fin 4 → ℂ) (hφ : ∀ i j, ‖φ i j‖≤1)
    {m ℓ R : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (hR : 0≤R) :
    ∃ B : ℝ, 0≤B ∧ ∀ (P : ChargeSpatialMomentum), ‖P‖≤R → ∀ (ω : ℝ) (Q : DiracMomentum)
      (u v : SectorPlane.UnitVector DiracMomentum) (H J C : ChargeSpatialMomentum → Matrix Slot Slot ℂ)
      (D : ChargeSpatialMomentum → DiracMatrix),
      ‖orderedSource φ m ℓ ω P Q u v H J C D + orderedSource φ m ℓ (-ω) P Q v u J H C D‖≤B*‖Q‖^2 := by
  obtain ⟨B,hB,cost⟩ := relative_two_source_quadratic φ hφ hm hℓ hR
  refine ⟨B,hB,?_⟩
  intro P hP ω Q u v H J C D
  rw [ordered_source_identification φ hm hℓ]
  exact cost P hP ω Q u v

/-! Coefficient extraction in the two commuting square-zero background
parameters. Intermediate transfers and the source operators remain fully
noncommuting. Working at bare second order makes this truncation exact. -/

abbrev TwoProbe (A : Type*) := DualNumber (DualNumber A)

def insertion {A : Type*} [Zero A] (x y xy : A) : TwoProbe A := ((0,x),(y,xy))
def unmarked {A : Type*} [Zero A] (U : A) : TwoProbe A := ((U,0),(0,0))
def mixed {A : Type*} (u : TwoProbe A) : A := u.snd.snd

private theorem two_insertions {A : Type*} [Ring A] (x y c u v d G : A) :
    insertion x y c*unmarked G*insertion u v d=insertion 0 0 (x*G*v+y*G*u) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [insertion,unmarked]

private theorem attach_transfer {A : Type*} [Ring A] (G x y c : A) :
    unmarked G*insertion x y c=insertion (G*x) (G*y) (G*c) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [insertion,unmarked]

/-- Mixed coefficient of a time-ordered source word with independent free
intervals. At three or more interacting insertions the whole bidegree
(1,1) truncation vanishes for every interval operator. -/
theorem higher_mixed_source_vanishes {A : Type*} [Ring A] (word : List (A × A × A × A))
    (hlen : 3≤word.length) :
    ((word.map (fun z => unmarked z.1 * insertion z.2.1 z.2.2.1 z.2.2.2)).prod : TwoProbe A)=0 := by
  match word with
  | [] | [_] | [_,_] => simp at hlen
  | a::b::c::rest =>
    simp only [List.map_cons,List.prod_cons]
    have triple (a b c : A × A × A × A) :
        ((unmarked a.1*insertion a.2.1 a.2.2.1 a.2.2.2)*
          (unmarked b.1*insertion b.2.1 b.2.2.1 b.2.2.2))*
          (unmarked c.1*insertion c.2.1 c.2.2.1 c.2.2.2)=0 := by
      simp only [attach_transfer]
      apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
        simp [insertion]
    rw [←mul_assoc (unmarked b.1*_),←mul_assoc (unmarked a.1*_),←mul_assoc, triple,zero_mul]

set_option synthInstance.maxHeartbeats 100000 in
/-- At the only two surviving Duhamel lengths, coefficient extraction from
the source operators produces the contact and both ordered assignments of
the two probes. Kinetic variations and the single pair contact then vanish
on the vacuum; only the two explicit pair propagations survive. -/
theorem mixed_dyson_vacuum (E F t : ℝ) (K₁ K₂ L₁ L₂ K₁₂ : Matrix Slot Slot ℂ)
    (A₁ A₂ B₁ B₂ A₁₂ : DiracMatrix) :
    let x := insertion (kinetic K₁+pair A₁) (kinetic K₂+pair A₂) (kinetic K₁₂+pair A₁₂)
    let y := insertion (kinetic L₁+pair B₁) (kinetic L₂+pair B₂) (kinetic K₁₂+pair A₁₂)
    FermionWick.vacuum ((mixed x + mixed (x*unmarked ((transfer E F t).toLinearMap : Vertex)*y)) 1) =
      (Real.exp (-(E+F)*t):ℂ)*((A₁ᴴ*B₂).trace+(A₂ᴴ*B₁).trace) := by
  intro x y
  have vac : FermionWick.vacuum (pairKet A₁₂)=0 := by rw [←pair_right]; exact pair_vac _
  dsimp only [x,y]
  rw [two_insertions]
  simp only [mixed,insertion,TrivSqZeroExt.snd_mk,LinearMap.add_apply,Module.End.mul_apply,
    AlgHom.toLinearMap_apply,map_add,kinetic_right,zero_add,vac,kinetic_left,pair_right,
    transfer_ket,map_smul,pair_vacuum_trace,smul_eq_mul]
  ring

end UV.PairCurvature.Vacuum
