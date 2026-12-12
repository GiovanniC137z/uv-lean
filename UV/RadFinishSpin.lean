import UV.RadFinishTorus
import UV.ThermalPairContinuum

/-! Isotropic spinor and scalar specializations. With the conventional
hole identification iσ₂ the Pauli current in a unit spatial direction
is a unitary matrix. Its direction is fixed at each nonzero momentum;
no change of frame depends on r or θ. -/
noncomputable section
open Set Real Filter MeasureTheory Matrix
open scoped Matrix ComplexConjugate Topology ENNReal
namespace UV.RadFinish
open SectorPlane ThermalPair

abbrev Spin := Matrix (Fin 2) (Fin 2) ℂ

def symbol (k : Spatial) : Spin :=
  let x : ℂ := k 0
  let y : ℂ := k 1
  let z : ℂ := k 2
  !![z,x-Complex.I*y; x+Complex.I*y,-z] * !![0,1;-1,0]

theorem spin_unitary (u : UnitVector Spatial) : (spinPair u)ᴴ * spinPair u = 1 := by
  have hu : u.val 0^2 + u.val 1^2 + u.val 2^2 = 1 := by
    have h : ‖u.val‖^2=1 := by rw [u.property]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,add_assoc] using h
  have h : (u.val 0:ℂ)^2 + (u.val 1:ℂ)^2 + (u.val 2:ℂ)^2 = 1 := by simpa using congrArg Complex.ofReal hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinPair,conjTranspose_apply,mul_apply,Fin.sum_univ_two,one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> linear_combination h

theorem spin_slots (k : Spatial) :
    ∃ U : Spin, Uᴴ*U = 1 ∧ Uᴴ * symbol k = (‖k‖:ℂ) • (1:Spin) := by
  by_cases hk : k = 0
  · refine ⟨1,by simp,?_⟩
    subst k
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symbol,mul_apply,Fin.sum_univ_two]
  have hn := norm_pos_iff.mpr hk
  let u : UnitVector Spatial :=
    ⟨‖k‖⁻¹ • k,by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']⟩
  have h (i : Fin 3) : (k i:ℂ) = (‖k‖:ℂ)*(u.val i:ℂ) := by
    have he : ‖k‖ • u.val = k := by
      change ‖k‖ • ‖k‖⁻¹ • k = _
      rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    have he' : ‖k‖*(u.val i) = k i := congrArg (fun w : Spatial => w i) he
    exact_mod_cast he'.symm
  have hs : symbol k = (‖k‖:ℂ) • spinPair u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symbol,spinPair,Matrix.smul_apply,h] <;> ring
  exact ⟨spinPair u,spin_unitary u,by rw [hs,mul_smul_comm,spin_unitary]⟩

variable {X N I : Type} [MeasurableSpace X] {μ : Measure X}

def angular (θ : X → ℝ) (ℓ : ℤ) (t : X) := Complex.exp ((ℓ*θ t : ℝ)*Complex.I)

omit [MeasurableSpace X] in
theorem angular_unit (θ : X → ℝ) (ℓ : ℤ) (t : X) : ‖angular θ ℓ t‖ = 1 := by
  simp [angular,Complex.norm_exp]

def isotropic (S : Slots I) (R : Normal N μ) (g : ℝ) (θ : X → ℝ) (hm : Measurable θ)
    (ℓ : ℤ) : Hop S R :=
  optical S R g (fun i => ‖S.k i‖) (fun _ => by rw [abs_of_nonneg (norm_nonneg _)]; linarith)
    (angular θ ℓ) (by unfold angular; fun_prop) (angular_unit _ _)

def scalar (S : Slots I) (R : Normal N μ) (g : ℝ) (θ : X → ℝ) (hm : Measurable θ)
    (ℓ : ℤ) : Hop S R :=
  optical S R g (fun _ => 1) (fun _ => by simp) (angular θ ℓ)
    (by unfold angular; fun_prop) (angular_unit _ _)

/-- For each k the same unitary U works simultaneously for all normal
points and all strengths of the spinor hop. -/
theorem isotropic_slots (S : Slots I) (R : Normal N μ) (θ : X → ℝ) (hm : Measurable θ)
    (ℓ : ℤ) (i : I) : ∃ U : Spin, Uᴴ*U = 1 ∧ ∀ (g : ℝ) (t : X),
      Uᴴ * ((((g*exp (-(R.a t^2*‖S.k i‖^2)) : ℝ):ℂ)*angular θ ℓ t) • symbol (S.k i)) =
        (isotropic S R g θ hm ℓ).h i t • (1:Spin) := by
  obtain ⟨U,hu,he⟩ := spin_slots (S.k i)
  refine ⟨U,hu,fun g t => ?_⟩
  rw [mul_smul_comm,he,smul_smul]
  congr 1
  simp only [isotropic,optical,Complex.ofReal_mul]
  ring

end UV.RadFinish
