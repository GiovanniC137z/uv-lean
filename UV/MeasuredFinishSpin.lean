import UV.PauliCutBasis
import Mathlib.Tactic

/-! Scalar polarization of the two-record contact. The charged
Hamiltonian is evaluated as a quadratic form, so no boundedness of
the underlying field operators is needed. The angular spin calculation
uses the fixed sector's Pauli basis and the positive radial forms. -/
noncomputable section
namespace UV.MeasuredFinish
open Matrix PauliCut
open scoped RealInnerProductSpace ComplexConjugate

/-- Pole-free replacement in the bilinear contact. The inputs c
are the extended divided derivatives, also at a zero transfer. -/
def contact (x m T h₁ h₂ c₁ c₂ : ℝ) :=
  h₁ * h₂ / 12 * (T + m^2*T^2) - x/8 * ((1-h₁)*c₂ + (1-h₂)*c₁)

theorem contact_gram (x m T : ℝ) (h c : ℝ → ℝ) (X Y : ℝ) :
    let b := fun t => 1-h t
    let R := T+m^2*T^2
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![R/12,0,0;0,0,-x/8;0,-x/8,0]
    let r := fun t => ![h t,b t,c t]
    contact x m T (h X) (h Y) (c X) (c Y) =
        R/12*h X*h Y-x/8*(b X*c Y+c X*b Y) ∧
      contact x m T (h X) (h Y) (c X) (c Y) = dotProduct (r X) (M *ᵥ r Y) ∧
      contact x m T (h X) (h Y) (c X) (c Y) = contact x m T (h Y) (h X) (c Y) (c X) ∧
      (h X=0 → contact x m T (h X) (h X) (c X) (c X) = -x*c X/4) := by
  intro b R M r
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [contact,R,b]; ring
  · simp [contact,M,r,R,b,mulVec,dotProduct,Fin.sum_univ_succ]; ring
  · unfold contact; ring
  · intro e
    rw [e]
    unfold contact; ring

/-- Eliminating the Gauss variable in the Hilbert norm on a state:
the variational term is attained at the dressed charge, and the
free electric term is already counted in the photon Hamiltonian. -/
theorem dipole_reduction {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e HF Hγ : ℝ) (pT P : E)
    (ρ divP : F) (L : F →ₗ[ℝ] F) :
    IsGreatest (Set.range (fun u : F => HF + Hγ + (‖pT+e • P‖^2-‖pT‖^2)/2 +
        e*⟪L (ρ-divP),u⟫ - ‖u‖^2/2))
      (HF + Hγ + e*⟪pT,P⟫ + e^2/2*‖P‖^2 + e^2/2*‖L (ρ-divP)‖^2) := by
  have form (u : F) : HF + Hγ + (‖pT+e • P‖^2-‖pT‖^2)/2 +
        e*⟪L (ρ-divP),u⟫ - ‖u‖^2/2 =
      HF + Hγ + e*⟪pT,P⟫ + e^2/2*‖P‖^2 + e^2/2*‖L (ρ-divP)‖^2 -
        ‖e • L (ρ-divP)-u‖^2/2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_left]
    simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  constructor
  · exact ⟨e • L (ρ-divP),by dsimp only; rw [form]; simp⟩
  · rintro _ ⟨u,rfl⟩
    dsimp only; rw [form]
    exact sub_le_self _ (by positivity)

def circulation (a b d : ℝ) := (1-a/b)/(2*d)

theorem circulation_unique {a b d : ℝ} (hb : 0<b) (hd : 0<d) (c : ℝ) :
    b*(1-2*c*d) = a ↔ c=circulation a b d := by
  unfold circulation
  field_simp
  constructor <;> intro h <;> linarith

def restSlot (b d c : ℝ) (i : Fin 3) := (Complex.I * (b*(1-2*c*d):ℝ)) • pauli i

theorem circulation_match {a b d : ℝ} (ha : 0<a) (hb : 0<b) (hd : 0<d) (i j : Fin 3) :
    let V := restSlot b d (circulation a b d)
    (a:ℂ)⁻¹ • V i = Complex.I • pauli i ∧
    (V i * (V j)ᴴ).trace = if i=j then 2*(a:ℂ)^2 else 0 := by
  have basis : (pauli i * pauli j).trace = if i=j then 2 else 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [pauli,Matrix.trace,Matrix.diag,mul_apply,Fin.sum_univ_succ,Complex.I_sq]
  intro V
  have vr (l) : V l = (Complex.I * (a:ℂ)) • pauli l := by
    dsimp only [V,restSlot]
    rw [(circulation_unique hb hd _).mpr rfl]
  rw [vr i,vr j,smul_smul,conjTranspose_smul,pauli_hermitian,smul_mul_assoc,
    mul_smul_comm,Matrix.trace_smul,Matrix.trace_smul,basis]
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  constructor
  · congr 1
    field_simp
  · simp only [Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,smul_eq_mul]
    split <;> ring_nf
    simp [Complex.I_sq]

/-- Comparison on the trial space. For the numerator use the 3/2
maximizer in the 1/2 form. The latter is smaller by the integrated
potential gap, positive on every nonzero trial vector. -/
theorem spin_order {E : Type*} [Zero E] (coupling kinetic gap : E → ℝ)
    (hg : ∀ u, u ≠ 0 → 0 < gap u)
    (hz : coupling 0=0) (hk : kinetic 0=0) (h0 : gap 0=0)
    {C₁ C₃ : ℝ} (h₁ : IsGreatest (Set.range (fun u => 2*coupling u-kinetic u)) C₁)
    (h₃ : IsGreatest (Set.range (fun u => 2*coupling u-kinetic u-gap u)) C₃)
    (ht : ∃ u, kinetic u+gap u<2*coupling u) : 0<C₃ ∧ C₃<C₁ := by
  obtain ⟨u,hu⟩ := ht
  have hp := lt_of_lt_of_le (show 0<2*coupling u-kinetic u-gap u by linarith)
    (h₃.2 (Set.mem_range_self u))
  obtain ⟨w,hw⟩ := h₃.1
  have hn : w≠0 := by rintro rfl; simp [hz,hk,h0] at hw; linarith
  refine ⟨hp,?_⟩
  rw [←hw]
  exact (sub_lt_self _ (hg w hn)).trans_le (h₁.2 (Set.mem_range_self w))

/-- Antisymmetric contraction of a spatial pair with the Pauli
matrices. The commutator has the -i e F orientation. -/
theorem spin_magnetic (C₁ C₃ : ℝ) (e F : ℝ) :
    let d := (C₁+2*C₃)/9
    let b := (C₁-C₃)/9
    let G := fun i j => ((C₃:ℂ)/3) • (if i=j then (1:Two) else 0) +
      (((C₁:ℂ)-C₃)/9) • (pauli i * pauli j)
    (∀ i, G i i = (d:ℂ) • (1:Two)) ∧
      (-Complex.I * e * F) • G 0 1 = ((e*F*b:ℝ):ℂ) • pauli 2 := by
  intro d b G
  have e01 : pauli 0 * pauli 1 = Complex.I • pauli 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pauli,mul_apply,Fin.sum_univ_succ,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  constructor
  · intro i
    simp only [G,if_true,pauli_sq,←add_smul]
    congr 1
    dsimp [d]; push_cast; ring
  · simp only [G,if_neg (show (0:Fin 3)≠1 by decide),smul_zero,zero_add,e01,smul_smul]
    congr 1
    dsimp [b]; push_cast; ring_nf
    simp [Complex.I_sq]; ring

theorem spin_soft {C₁ C₃ : ℝ} (h : 0<C₃ ∧ C₃<C₁) :
    let d := (C₁+2*C₃)/9
    let b := (C₁-C₃)/9
    0<b/d ∧ b/d=(C₁-C₃)/(C₁+2*C₃) ∧ b/d<1 := by
  intro d b
  have hd : 0<d := by unfold d; linarith
  refine ⟨div_pos (by unfold b; linarith) hd,?_,(div_lt_one hd).mpr ?_⟩
  · unfold d b
    rw [div_div_div_cancel_right₀ (by norm_num : (9:ℝ)≠0)]
  · unfold d b; linarith

end UV.MeasuredFinish
