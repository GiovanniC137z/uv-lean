import UV.PairCurvatureDressing

/-! The bare second variation on the continuum vacuum and its orthogonal
complement. Only the first vacuum column, the last vacuum row and the free
two-particle evolution occur. In particular, no derivative of an
interacting semigroup is used to define a bare coefficient. -/
noncomputable section
open MeasureTheory Filter Matrix
open scoped Topology InnerProductSpace
namespace UV.PairCurvature.Continuum
open Vacuum Dressing

section Blocks
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- All number-preserving terms and all pair terms between non-vacuum
states are in K. The vacuum column is the pair creation wave, the row
its adjoint. K need not be diagonal, bounded, or momentum preserving. -/
def vertex (f : H) (K : Module.End ℂ H) : Module.End ℂ (ℂ × H) where
  toFun z := (inner ℂ f z.2,z.1 • f + K z.2)
  map_add' z w := by simp [inner_add_right,add_smul,add_add_add_comm]
  map_smul' c z := by simp [inner_smul_right,MulAction.mul_smul,smul_add]

def intervalOp (G : Module.End ℂ H) : Module.End ℂ (ℂ × H) :=
  LinearMap.prodMap LinearMap.id G

/-- The kinetic part cancels identically even when it changes both
relative and total momentum. A single dressing contact drops out too. -/
theorem ordered_block (G K L M : Module.End ℂ H) (f g d : H) :
    (vertex f K (intervalOp G (vertex g L (1,0)))).1 + (vertex d M (1,0)).1 =
    inner ℂ f (G g) := by
  simp [vertex,intervalOp]

/-- The unbounded form version. Insert the vacuum on either side of a
normal ordered quadratic form on the excited sector. The only inputs
needed are its values against the zero vector on its form domain. -/
theorem vacuum_form {D : Type*} [AddCommGroup D] [Module ℂ D]
    (B : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ) (x : D) :
    B 0 x = 0 ∧ B x 0 = 0 := by simp

private theorem two_marks {A : Type*} [Ring A] (x y c u v d G : A) :
    insertion x y c*unmarked G*insertion u v d=insertion 0 0 (x*G*v+y*G*u) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [insertion,unmarked]

set_option synthInstance.maxHeartbeats 100000 in
theorem mixed_block (G K₁ K₂ L₁ L₂ M : Module.End ℂ H) (f₁ f₂ g₁ g₂ d : H) :
    let x := insertion (vertex f₁ K₁) (vertex f₂ K₂) (vertex d M)
    let y := insertion (vertex g₁ L₁) (vertex g₂ L₂) (vertex d M)
    ((mixed x + mixed (x * unmarked (intervalOp G) * y)) (1,0)).1 =
      inner ℂ f₁ (G g₂) + inner ℂ f₂ (G g₁) := by
  intro x y
  have he : x * unmarked (intervalOp G) * y = insertion 0 0
      (vertex f₁ K₁ * intervalOp G * vertex g₂ L₂ + vertex f₂ K₂ * intervalOp G * vertex g₁ L₁) := by
    exact two_marks ..
  rw [he]
  simp [x,insertion,mixed,Module.End.mul_apply,vertex,intervalOp]

end Blocks

abbrev PairH := Lp PairSpinSpace 2 (volume : Measure Spatial)

def ket {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) (i j : Fin 4) : PairH :=
  (physical_pair_wave_memLp hm hℓ P i j).toLp _

def evolved (m : ℝ) (P : Spatial) (t : ℝ) (f : PairH) (k : Spatial) :=
  (Real.exp (-relativeEnergy m P k*t):ℂ) • f k

private theorem evolved_mem {m : ℝ} (hm : 0<m) (P : Spatial) {t : ℝ} (ht : 0≤t) (f : PairH) :
    MemLp (evolved m P t f) 2 volume := by
  refine (Lp.memLp f).of_le ?_ (ae_of_all _ fun k => ?_)
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_relativeEnergy m P).neg.mul continuous_const))).aestronglyMeasurable.smul
        (Lp.memLp f).aestronglyMeasurable)
  · have ep : 0≤relativeEnergy m P k := (add_pos (FurtherOptical.energy_pos hm _) (FurtherOptical.energy_pos hm _)).le
    unfold evolved
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ep) ht))

def free {m : ℝ} (hm : 0<m) (P : Spatial) {t : ℝ} (ht : 0≤t) : Module.End ℂ PairH where
  toFun f := (evolved_mem hm P ht f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(evolved_mem hm P ht (f+g)).coeFn_toLp,Lp.coeFn_add f g,
      Lp.coeFn_add ((evolved_mem hm P ht f).toLp _) ((evolved_mem hm P ht g).toLp _),
      (evolved_mem hm P ht f).coeFn_toLp,(evolved_mem hm P ht g).coeFn_toLp] with k hx ha hs hf hg
    rw [hx,hs,Pi.add_apply,hf,hg]
    simp only [evolved,ha,Pi.add_apply,smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(evolved_mem hm P ht (c • f)).coeFn_toLp,Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((evolved_mem hm P ht f).toLp _),
      (evolved_mem hm P ht f).coeFn_toLp] with k hx ha hs hf
    simp only [RingHom.id_apply,hx,hs,Pi.smul_apply,hf,evolved,ha,smul_comm c]

theorem continuum_element {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) {t : ℝ} (ht : 0≤t)
    (i j a b : Fin 4) (K L M : Module.End ℂ PairH) (d : PairH) :
    (vertex (ket hm hℓ P i j) K (intervalOp (free hm P ht)
      (vertex (ket hm hℓ P a b) L (1,0)))).1 + (vertex d M (1,0)).1 =
    ∫ k, (Real.exp (-relativeEnergy m P k*t):ℂ)*
      ((physicalPairTensor m ℓ P k i j)ᴴ * physicalPairTensor m ℓ P k a b).trace := by
  rw [ordered_block]
  obtain ⟨hf,hg,h⟩ := physical_pair_hilbert_transfer hm hℓ P ht i j a b
  rw [←h]
  congr 1
  apply Lp.ext
  filter_upwards [(evolved_mem hm P ht (ket hm hℓ P a b)).coeFn_toLp,
    (physical_pair_wave_memLp hm hℓ P a b).coeFn_toLp,hg.coeFn_toLp] with k hk hp hg'
  change ((evolved_mem hm P ht (ket hm hℓ P a b)).toLp _) k = _
  rw [hk,hg']
  unfold evolved ket
  rw [hp]


abbrev Index := Fin 4 × Fin 4
abbrev Excited := Index → Module.End ℂ PairH

/-- Read the contact and ordered term on the continuum before doing the
time integral. K and L act on excited states, D is a mixed dressing wave.
No estimate or differentiability of the excited-sector blocks is needed. -/
def orderedKernel {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) (ω : ℝ)
    (i j : Index) (K L : Excited) (M : Module.End ℂ PairH) (D : PairH) (t : ℝ) :=
  if ht : 0≤t then Complex.exp (-Complex.I*(ω:ℂ)*(t:ℂ)) *
    ((vertex (ket hm hℓ P i.1 i.2) (K i) (intervalOp (free hm P ht)
      (vertex (ket hm hℓ P j.1 j.2) (L j) (1,0)))).1 + (vertex D M (1,0)).1)
  else 0

theorem continuum_ordered {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (P : Spatial) (ω : ℝ)
    (i j : Index) (K L : Excited) (M : Module.End ℂ PairH) (D : PairH) :
    IntegrableOn (orderedKernel hm hℓ P ω i j K L M D) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), orderedKernel hm hℓ P ω i j K L M D t) =
      ∫ k, rawTransfer m ℓ ω P k i.1 i.2 j.1 j.2 := by
  let f := physicalTime m ℓ ω P i.1 i.2 j.1 j.2 0 0 0 0
  obtain ⟨hi,he⟩ := physical_ordered_joint hm hℓ ω P i.1 i.2 j.1 j.2 0 0 0 0
  have eq : orderedKernel hm hℓ P ω i j K L M D =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t => ∫ k, f (k,t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0≤t := (Set.mem_Ioi.mp ht).le
    rw [orderedKernel,dif_pos ht',continuum_element,←integral_const_mul]
    simp only [f,physicalTime,ordered_vacuum_response,relativeEnergy]
  refine ⟨hi.integral_prod_right.congr eq.symm,?_⟩
  rw [integral_congr_ae eq,←he,integral_prod_symm _ hi]

end UV.PairCurvature.Continuum
