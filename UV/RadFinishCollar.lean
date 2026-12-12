import UV.RadFinishFree

/-! The free quartic collar in the unitary radial coordinate u = r² ψ.
Use a closed form in the sine × full angular Fourier chart. Its squared
norm is the flat shifted form plus 2/r² and the nonnegative extra angular
kinetic term. This gives *both* compactness and the required radial weight
estimate. The measure space can be any realization of the unweighted
cylinder. Neither compact spectrum nor a Hardy inequality is input. -/

noncomputable section
open Set Real Filter MeasureTheory ContinuousLinearMap
open scoped ComplexInnerProductSpace Topology ENNReal
namespace UV.RadFinish
open ThermalPair

abbrev Mode := ℕ × ℤ

def flat (i : Mode) : ℝ :=
  1+(π*((i.1:ℝ)+1))^2+(i.2:ℝ)^2

theorem flat_one (i : Mode) : 1 ≤ flat i :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem flat_proper (M : ℝ) : {i | flat i ≤ M}.Finite := by
  let L := ⌈|M|⌉₊
  have hL : M ≤ L := (le_abs_self M).trans (Nat.le_ceil _)
  apply ((Set.finite_Iic L).prod (Set.finite_Icc (-(L:ℤ)) (L:ℤ))).subset
  rintro ⟨n,j⟩ h
  change 1+(π*((n:ℝ)+1))^2+(j:ℝ)^2 ≤ M at h
  have hn : (n:ℝ)+1 ≤ π*((n:ℝ)+1) :=
    le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) hn 2
  have h₁ : (n:ℝ) ≤ L := by nlinarith [sq_nonneg (j:ℝ)]
  have h₂ : -(L:ℝ) ≤ j := by nlinarith [sq_nonneg ((j:ℝ)+1), sq_nonneg (π*((n:ℝ)+1))]
  have h₃ : (j:ℝ) ≤ L := by nlinarith [sq_nonneg ((j:ℝ)-1), sq_nonneg (π*((n:ℝ)+1))]
  exact ⟨show n ≤ L by exact_mod_cast h₁,show -(L:ℤ) ≤ j by exact_mod_cast h₂,
    show j ≤ L by exact_mod_cast h₃⟩

def flatWeight (i : Mode) : ℂ := ((√(flat i))⁻¹ : ℝ)

theorem flat_le (i : Mode) : ‖flatWeight i‖ ≤ 1 := by
  rw [flatWeight,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr (flat_one _))

def flatJ := occupationDiagonal flatWeight zero_le_one flat_le

theorem flat_compact : IsCompactOperator flatJ := by
  apply occupationDiagonal_compact
  intro ε hε
  apply (flat_proper (ε⁻¹^2)).subset
  intro i hi
  have hn : 0 < flat i := lt_of_lt_of_le zero_lt_one (flat_one i)
  change ε ≤ ‖flatWeight i‖ at hi
  rw [flatWeight,Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hi
  simpa only [sq_sqrt hn.le] using pow_le_pow_left₀ (sqrt_nonneg _)
    ((le_inv_comm₀ hε (by positivity)).mp hi) 2

variable {V X : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [MeasurableSpace X] {μ : Measure X}

/-- Closed form data, in graph coordinates. F is the flat sine/Fourier
transform with multiplier √(1+π²(n+1)²+j²). A is the remaining weighted
angular derivative, √(r⁻⁸−1) ∂θ for the quartic collar. The proof works
for *any* A, and thus for the unrestricted angular dynamics. -/
structure Collar (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (μ : Measure X) where
  r : X → ℝ
  mr : Measurable r
  range : ∀ᵐ t ∂μ, 0 < r t ∧ r t ≤ 1
  fourier : HilbertBasis Mode ℂ (Lp ℂ 2 μ)
  F : V →L[ℂ] Wave Mode
  A : V →L[ℂ] Lp ℂ 2 μ
  J : V →L[ℂ] Lp ℂ 2 μ
  coords : ∀ x, J x = fourier.repr.symm (flatJ (F x))
  dense : DenseRange J
  injective : Function.Injective J
  radial : ∀ x, Integrable (fun t => ‖J x t‖^2 / r t^2) μ
  norm : ∀ x, ‖x‖^2 = ‖F x‖^2 + 2*(∫ t, ‖J x t‖^2/r t^2 ∂μ)+‖A x‖^2

namespace Collar
variable (C : Collar V μ)

omit [CompleteSpace V] in
theorem compact : IsCompactOperator C.J := by
  have he : C.J = C.fourier.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (flatJ.comp C.F) := ContinuousLinearMap.ext C.coords
  rw [he]
  exact (flat_compact.comp_clm C.F).clm_comp C.fourier.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

def form : Form V (Lp ℂ 2 μ) :=
  ⟨C.J,C.dense,C.injective,C.compact,0,by simp,by simp⟩

omit [CompleteSpace V] in
theorem bounds (x : V) :
    ‖C.J x‖^2 ≤ ‖x‖^2 ∧ (∫ t, ‖C.J x t‖^2/C.r t^2 ∂μ) ≤ ‖x‖^2 := by
  have hi : 0 ≤ ∫ t, ‖C.J x t‖^2/C.r t^2 ∂μ := integral_nonneg fun _ => by positivity
  have h : ‖C.J x‖^2 ≤ ‖C.F x‖^2 := by
    rw [C.coords,LinearIsometryEquiv.norm_map]
    refine hasSum_le ?_ (sq_coords _) (sq_coords _)
    intro i
    rw [flatJ,occupationDiagonal_apply,norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (flat_le _)) 2
  rw [C.norm x]
  constructor <;> linarith [sq_nonneg ‖C.A x‖,sq_nonneg ‖C.F x‖]

def normal : Normal C.form.levels.ι μ where
  basis := C.form.levels.basis
  e := C.form.freeEnergy
  nn := C.form.free_nn rfl (fun x => (C.bounds x).1)
  proper := C.form.free_proper
  a t := C.r t ^ (1/3:ℝ)
  measurable := C.mr.pow_const _
  range := by
    filter_upwards [C.range] with t ht
    exact ⟨rpow_pos_of_pos ht.1 _,rpow_le_one ht.1.le ht.2 (by norm_num)⟩
  C := 1
  Cpos := zero_lt_one
  hardy := by
    intro v h u
    obtain ⟨x,hx,he⟩ := C.form.free_expansion rfl v h
    change C.J x = u at hx
    have ha : (fun t => ‖u t‖^2/(C.r t^(1/3:ℝ))^6) =ᵐ[μ]
        (fun t => ‖C.J x t‖^2/C.r t^2) := by
      filter_upwards [C.range] with t ht
      rw [hx,← Real.rpow_natCast (C.r t ^ (1/3:ℝ)) 6,← Real.rpow_mul ht.1.le]
      norm_num
    refine ⟨(C.radial x).congr ha.symm,?_⟩
    rw [integral_congr_ae ha,one_mul,← he]
    exact (C.bounds x).2

theorem inhabited : Nonempty C.form.levels.ι := by
  by_contra! he
  have h := C.form.levels.basis.hasSum_repr (C.fourier (0,0))
  have h₁ := h.tsum_eq
  simp at h₁
  exact C.fourier.orthonormal.ne_zero _ h₁.symm

end Collar
end UV.RadFinish
