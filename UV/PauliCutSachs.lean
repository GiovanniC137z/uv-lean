import UV.PauliCutDensity
import UV.PauliRectHessian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The unshifted pair cut, with separate transverse and axial magnetic
couplings. Its rectangular insertion and the Sachs inequality are
computed with the same spin and unit-Dirac phase-space normalization. -/
noncomputable section
namespace UV.PauliCut
open Complex Real MeasureTheory Set Matrix
open scoped ComplexConjugate Interval

def unshiftedCut (m E : ℝ) (f kT kL : ℂ) :=
  density (m/E) f ((E/m:ℝ)*kT) ((E/m:ℝ)*kL) 0

theorem unshifted_optical {m E : ℝ} (hm : 0<m) (hE : m≤E) (f kT kL : ℂ) :
    let τ := E^2/m^2
    12*π^2*unshiftedCut m E f kT kL = speed (m/E)*
      (Complex.normSq (f+kT)+Complex.normSq (f+(τ:ℂ)*kL)/(2*τ)) := by
  intro τ
  have ep := hm.trans_le hE
  have mne : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have ene : (E:ℂ)≠0 := by exact_mod_cast ep.ne'
  have xx : ((m/E:ℝ):ℂ)*((E/m:ℝ):ℂ)=1 := by push_cast; field_simp [mne,ene]
  have yy : ((m/E:ℝ):ℂ)*(τ:ℂ)=((E/m:ℝ):ℂ) := by dsimp [τ]; push_cast; field_simp
  have long : ((m/E:ℝ):ℂ)*f+((E/m:ℝ):ℂ)*kL=((m/E:ℝ):ℂ)*(f+(τ:ℂ)*kL) := by rw [mul_add,←mul_assoc,yy]
  rw [unshiftedCut,density,spin_sum_formula (div_nonneg hm.le ep.le) ((div_le_one ep).mpr hE),
    ←mul_assoc ((m/E:ℝ):ℂ),xx,one_mul,long,Complex.normSq_mul,Complex.normSq_ofReal]
  simp only [map_zero,mul_zero,add_zero]
  dsimp [τ]
  field_simp; ring

/-- Dirac-adjoint commutator with both tensor slots explicit. The factor
of i in the magnetic tensor is combined with the vertex convention. -/
def spinTensor (a b : Fin 4) : Op :=
  let γ : Fin 4 → Op := Fin.cases timeMatrix spaceMatrix
  (1/2:ℂ) • (timeMatrix*(γ a*γ b-γ b*γ a))

theorem tensor_clock (i : Fin 3) : spinTensor 0 i.succ=spaceMatrix i := by
  change (1/2:ℂ) • (timeMatrix*(timeMatrix*spaceMatrix i-spaceMatrix i*timeMatrix))=spaceMatrix i
  have anti : spaceMatrix i*timeMatrix= -(timeMatrix*spaceMatrix i) := by
    simp [spaceMatrix,timeMatrix,fromBlocks_multiply,fromBlocks_neg]
  have sq : timeMatrix*timeMatrix=1 := by simp [timeMatrix,fromBlocks_multiply,Matrix.fromBlocks_one]
  rw [anti,sub_neg_eq_add,mul_add,←mul_assoc,sq,Matrix.one_mul]
  module

def rectangleCurrent (M : Matrix (Fin 4) (Fin 4) ℂ) (L m E coupling : ℝ) (i : Fin 3) : Op :=
  alphaMatrix i + ((E/m*coupling/L^4:ℝ):ℂ) •
    ∑ a, ∑ b, (M 0 a*M i.succ b) • spinTensor a b

theorem rectangle_row (M : Matrix (Fin 4) (Fin 4) ℂ) (diag : ∀ i j, i≠j → M i j=0)
    (L m E coupling : ℝ) (i : Fin 3) :
    rectangleCurrent M L m E coupling i=current i 1
      (((E/m:ℝ):ℂ)*((coupling:ℂ)*M 0 0*M i.succ i.succ/(L:ℂ)^4)) 0 := by
  unfold rectangleCurrent
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun a _ h => by simp [diag 0 a (Ne.symm h)]),
    Finset.sum_eq_single_of_mem i.succ (Finset.mem_univ _) (fun b _ h => by simp [diag _ b (Ne.symm h)]),
    tensor_clock,smul_smul]
  simp only [current,one_smul,zero_smul,add_zero,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow]
  congr 2; ring

/-- The actual radial A4 Hessian and the clock contraction of both its
indices in the rectangular Pauli insertion at the two physical poles. -/
def rectCut (L m E coupling : ℝ) :=
  let M := rectangleMoment (RestShell.squaredMark L) E (Real.sqrt (E^2-m^2))
  let x := m/E
  speed x*(∑ i : Fin 3, intensity (row (large x) (small x) (rectangleCurrent M L m E coupling i)))/(24*π^2)

theorem rectangular_pair_optical {m E : ℝ} (hm : 0<m) (hE : m≤E) (L coupling : ℝ) :
    let f := RestShell.squaredMark L
    let S := 4*E^2
    let τ := E^2/m^2
    let P := Real.sqrt (E^2-m^2)
    let Mclock := -2*deriv f (-(m:ℂ)^2)
    let Mperp := -2*averageSlope f m S
    let Maxial := Mperp-4*(P:ℂ)^2*averageSecond f m S
    let κT := (coupling:ℂ)*Mclock*Mperp/(L:ℂ)^4
    let κL := (coupling:ℂ)*Mclock*Maxial/(L:ℂ)^4
    12*π^2*rectCut L m E coupling =
      speed (m/E)*(Complex.normSq (1+κT)+Complex.normSq (1+(τ:ℂ)*κL)/(2*τ)) := by
  dsimp only
  have hp := Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ hm.le (hm.trans_le hE).le).mpr hE))
  obtain ⟨clock,transverse,transverse',axial,diag⟩ := rectangle_rest (RestShell.squaredMark_entire L) (hm.trans_le hE) hp
  let M := rectangleMoment (RestShell.squaredMark L) E (Real.sqrt (E^2-m^2))
  let kT := (coupling:ℂ)*M 0 0*M 1 1/(L:ℂ)^4
  let kL := (coupling:ℂ)*M 0 0*M 3 3/(L:ℂ)^4
  have vtx (i : Fin 3) : rectangleCurrent M L m E coupling i =
      current i 1 (if i=2 then ((E/m:ℝ):ℂ)*kL else ((E/m:ℝ):ℂ)*kT) 0 := by
    rw [rectangle_row _ diag]
    have h22 : M 2 2=M 1 1 := transverse'.trans transverse.symm
    fin_cases i
    · rfl
    · change current 1 1 (((E/m:ℝ):ℂ)*((coupling:ℂ)*M 0 0*M 2 2/(L:ℂ)^4)) 0=_
      rw [h22]; rfl
    · rfl
  have red : rectCut L m E coupling=unshiftedCut m E 1 kT kL := by
    let x := m/E
    have rows := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ =>
      congrArg (fun J => intensity (row (large x) (small x) J)) (vtx i))
    exact congrArg (fun z : ℝ => speed x*z/(24*π^2)) rows
  rw [red,unshifted_optical hm hE]
  dsimp only [kT,kL,M]; rw [clock,transverse,axial]

/-- The two rest-frame angular weights integrate with ratio 2τ to 1.
Here z is the cosine of the pair's angle to the unit beam axis. -/
theorem angular_weights (τ : ℝ) :
    (∫ z : ℝ in -1..1, 1+z^2)=8/3 ∧
    (∫ z : ℝ in -1..1, (1-z^2)/τ)=4/(3*τ) := by
  have i₀ := (continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable (μ:=volume) (-1) 1
  have i₂ := (continuous_id.pow 2 : Continuous (fun z : ℝ => z^2)).intervalIntegrable (μ:=volume) (-1) 1
  change IntervalIntegrable (fun z : ℝ => z^2) volume (-1) 1 at i₂
  constructor
  · rw [intervalIntegral.integral_add i₀ i₂,intervalIntegral.integral_const,integral_pow]
    norm_num
  · rw [intervalIntegral.integral_div,intervalIntegral.integral_sub i₀ i₂,intervalIntegral.integral_const,integral_pow]
    norm_num; ring

/-- R is the ratio of the inclusive cut to the unit Dirac cut. The
uncounted final states supply nonnegative spectral weight at this energy. -/
theorem sachs_bound {m E : ℝ} (hm : 0<m) (hE : m<E) (f k : ℂ) {other : ℝ} (ho : 0≤other) :
    let τ := E^2/m^2
    let R := (unshiftedCut m E f k k+other)/unshiftedCut m E 1 0 0
    2*τ*Complex.normSq (f+k)+Complex.normSq (f+(τ:ℂ)*k) ≤ (2*τ+1)*R := by
  intro τ R
  have ep := hm.trans hE
  have tt : 0<τ := by dsimp [τ]; positivity
  have β : 0<speed (m/E) := Real.sqrt_pos.mpr (sub_pos.mpr
    ((sq_lt_one_iff_abs_lt_one _).mpr (by rw [abs_of_pos (div_pos hm ep)]; exact (div_lt_one ep).mpr hE)))
  have one := unshifted_optical hm hE.le 1 0 0
  simp only [mul_zero,add_zero,map_one] at one
  have pair := unshifted_optical hm hE.le f k k
  change 12*π^2*unshiftedCut m E f k k = speed (m/E)*
    (Complex.normSq (f+k)+Complex.normSq (f+(τ:ℂ)*k)/(2*τ)) at pair
  change 12*π^2*unshiftedCut m E 1 0 0=speed (m/E)*(1+1/(2*τ)) at one
  have u : 0<unshiftedCut m E 1 0 0 := pos_of_mul_pos_right (one ▸ by positivity) (by positivity : 0≤12*π^2)
  let A := 2*τ*Complex.normSq (f+k)+Complex.normSq (f+(τ:ℂ)*k)
  let C := 2*τ+1
  let N := 24*π^2*τ
  have hu : N*unshiftedCut m E 1 0 0=speed (m/E)*C := by
    calc _=(12*π^2*unshiftedCut m E 1 0 0)*(2*τ) := by unfold N; ring
         _=_ := by rw [one]; unfold C; field_simp
  have hp : N*unshiftedCut m E f k k=speed (m/E)*A := by
    calc _=(12*π^2*unshiftedCut m E f k k)*(2*τ) := by unfold N; ring
         _=_ := by rw [pair]; unfold A; field_simp
  have identity : A*unshiftedCut m E 1 0 0 = C*unshiftedCut m E f k k := by
    apply mul_left_cancel₀ (a:=N) (by dsimp [N]; positivity)
    calc _=A*(N*unshiftedCut m E 1 0 0) := by ring
         _=C*(N*unshiftedCut m E f k k) := by rw [hu,hp]; ring
         _=_ := by ring
  change A≤C*R
  calc A ≤ (C*(unshiftedCut m E f k k+other))/unshiftedCut m E 1 0 0 :=
         (le_div_iff₀ u).mpr (identity.le.trans (mul_le_mul_of_nonneg_left
           (le_add_of_nonneg_right ho) (by dsimp [C]; positivity)))
       _=C*R := mul_div_assoc _ _ _

/-- Sharp minimum over the Pauli amplitude for a fixed unit electric
amplitude. The equality case holds for complex boundary values as well. -/
theorem pauli_minimum {τ : ℝ} (hτ : 1<τ) (k : ℂ) :
    let R := (2*τ*Complex.normSq (1+k)+Complex.normSq (1+(τ:ℂ)*k))/(2*τ+1)
    2*(τ-1)^2/((τ+2)*(2*τ+1)) ≤ R ∧
    (R=2*(τ-1)^2/((τ+2)*(2*τ+1)) ↔ k= -(3/(τ+2):ℝ)) := by
  intro R
  have t : 0<τ := zero_lt_one.trans hτ
  have id : R-2*(τ-1)^2/((τ+2)*(2*τ+1)) =
      τ*(τ+2)/(2*τ+1) * Complex.normSq (k+(3/(τ+2):ℝ)) := by
    dsimp [R]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    field_simp; ring
  have coeff : 0<τ*(τ+2)/(2*τ+1) := by positivity
  refine ⟨sub_nonneg.mp (id ▸ mul_nonneg coeff.le (Complex.normSq_nonneg _)),?_⟩
  rw [←sub_eq_zero,id,mul_eq_zero,or_iff_right coeff.ne',Complex.normSq_eq_zero,add_eq_zero_iff_eq_neg]

theorem unit_dirac_at_forty (k : ℂ) :
    169/189 ≤ (80*Complex.normSq (1+k)+Complex.normSq (1+40*k))/81 := by
  have h := (pauli_minimum (τ:=40) (by norm_num) k).1
  norm_num at h ⊢
  exact h

end UV.PauliCut
