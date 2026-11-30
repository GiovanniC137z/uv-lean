import UV.MarkedRootSkew
import UV.MarkedRootAmplitudes
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! The actual shifted spectrum of any full Euclidean reciprocal lattice
in dimension four, including skew tori, in an orthonormal carrier frame. -/
noncomputable section
open MeasureTheory Real Set InnerProductSpace
open scoped RealInnerProductSpace
namespace UV.MarkedRoot

private def axes (b : NormalReciprocalBasis) : OrthonormalBasis (Fin 4) ℝ OSFourSpace :=
  gramSchmidtOrthonormalBasis (by rw [finrank_euclideanSpace_fin,Fintype.card_fin]) b

private def coeff (b : NormalReciprocalBasis) (i j : Fin 4) := (axes b).repr (b j.rev) i.rev

private theorem coeff_upper (b : NormalReciprocalBasis) {i j : Fin 4} (h : i<j) : coeff b i j=0 :=
  gramSchmidtOrthonormalBasis_inv_triangular' _ b (Fin.rev_lt_rev.mpr h)

private theorem diag_ne (b : NormalReciprocalBasis) (i : Fin 4) : coeff b i i ≠ 0 := by
  have h := ((axes b).toBasis.isUnit_det b).ne_zero
  rw [show (axes b).toBasis.det b = ∏ j,⟪axes b j,b j⟫ from gramSchmidtOrthonormalBasis_det _ _] at h
  rw [coeff,OrthonormalBasis.repr_apply_apply]
  exact Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ _)

private def row (b : NormalReciprocalBasis) (a : OSFourSpace) (i : Fin 4) : Row where
  spacing := |coeff b i i|
  positive := abs_pos.mpr (diag_ne b i)
  shift h := -((axes b).repr a i.rev + ∑ j : Fin 4, if j < i then
    coeff b i j*(h.getD (i.val-1-j.val) 0:ℝ) else 0)/coeff b i i

private def rows (b : NormalReciprocalBasis) (a : OSFourSpace) :=
  [row b a 0,row b a 1,row b a 2,row b a 3]

/-- Physical volume in the reciprocal convention k⋅x∈2πℤ. The determinant
is taken relative to an orthonormal frame and hence has the dimensions of
a reciprocal cell volume. -/
def torusVolume (b : NormalReciprocalBasis) := (2*π)^4/|(axes b).toBasis.det b|

private theorem volume_diag (b : NormalReciprocalBasis) : carrierVolume (fun i => |coeff b i i|)=torusVolume b := by
  unfold carrierVolume torusVolume
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  rw [show (axes b).toBasis.det b = ∏ j,⟪axes b j,b j⟫ from gramSchmidtOrthonormalBasis_det _ _,Finset.abs_prod]
  simpa only [coeff,OrthonormalBasis.repr_apply_apply,Fin.revPerm_apply] using Equiv.prod_comp Fin.revPerm (fun j : Fin 4 => |⟪axes b j,b j⟫|)

private def modes (b : NormalReciprocalBasis) : (Fin 4 → ℤ) ≃ NormalReciprocalLattice b :=
  ((Fin.revPerm : Equiv.Perm (Fin 4)).arrowCongr (Equiv.refl ℤ)).trans (b.restrictScalars ℤ).equivFun.symm.toEquiv

private theorem mode_coord (b : NormalReciprocalBasis) (a : OSFourSpace) (n : Fin 4 → ℤ) (i : Fin 4) :
    (axes b).repr ((modes b n:OSFourSpace)+a) i.rev =
      (axes b).repr a i.rev+∑ j,coeff b i j*(n j:ℝ) := by
  simp only [map_add,PiLp.add_apply,add_comm _ ((axes b).repr a i.rev)]
  congr 1
  change (axes b).repr ((((b.restrictScalars ℤ).equivFun.symm (fun j => n j.rev)):NormalReciprocalLattice b):OSFourSpace) i.rev=_
  rw [Module.Basis.equivFun_symm_apply,Submodule.coe_sum,map_sum]
  simp only [Submodule.coe_smul_of_tower,Module.Basis.restrictScalars_apply,map_zsmul]
  change (EuclideanSpace.proj i.rev : OSFourSpace →L[ℝ] ℝ) (∑ j,n j.rev • (axes b).repr (b j))=_
  rw [map_sum]
  simp only [map_zsmul,zsmul_eq_mul]
  change (∑ j,(n j.rev:ℝ)*(axes b).repr (b j) i.rev)=_
  rw [←Equiv.sum_comp Fin.revPerm (fun j : Fin 4 => (n j.rev:ℝ)*(axes b).repr (b j) i.rev)]
  simp [coeff,mul_comm]

private theorem row_energy (b : NormalReciprocalBasis) (a : OSFourSpace) (n : Fin 4 → ℤ) :
    skewEnergy (rows b a) [] n=‖(modes b n:OSFourSpace)+a‖^2 := by
  have one (i : Fin 4) (h : List ℤ) (H : ∀ j : Fin 4, j < i → h.getD (i.val-1-j.val) 0=n j) :
      ((row b a i).spacing*((n i:ℝ)-(row b a i).shift h))^2 =
        ((axes b).repr ((modes b n:OSFourSpace)+a) i.rev)^2 := by
    rw [mode_coord]; dsimp only [row]
    have splitSum : (∑ j,coeff b i j*(n j:ℝ)) =
        coeff b i i*(n i:ℝ) + ∑ j : Fin 4, if j < i then coeff b i j*(h.getD (i.val-1-j.val) 0:ℝ) else 0 := by
      rw [←Finset.add_sum_erase Finset.univ (fun j => coeff b i j*(n j:ℝ)) (Finset.mem_univ i)]
      congr 1
      rw [←Finset.sum_erase_add (f := fun j : Fin 4 => if j < i then coeff b i j*(h.getD (i.val-1-j.val) 0:ℝ) else 0) _ (Finset.mem_univ i)]
      simp only [lt_irrefl,if_false,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h' : j < i
      · rw [if_pos h',H j h']
      · rw [if_neg h',coeff_upper b (lt_of_le_of_ne (le_of_not_gt h') (Finset.ne_of_mem_erase hj).symm),zero_mul]
    rw [splitSum,mul_pow,sq_abs,←mul_pow]
    field_simp [diag_ne b i];ring
  have e₀ := one 0 [] (fun j hj => (Fin.not_lt_zero _ hj).elim)
  have e₁ := one 1 [n 0] (by intro j; fin_cases j <;> intro hj <;> first | rfl | exact absurd hj (by decide))
  have e₂ := one 2 [n 1,n 0] (by intro j; fin_cases j <;> intro hj <;> first | rfl | exact absurd hj (by decide))
  have e₃ := one 3 [n 2,n 1,n 0] (by intro j; fin_cases j <;> intro hj <;> first | rfl | exact absurd hj (by decide))
  rw [← (axes b).repr.norm_map ((modes b n:OSFourSpace)+a),EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin 4 => ((axes b).repr ((modes b n:OSFourSpace)+a) i)^2)]
  simp only [Fin.sum_univ_four,Fin.revPerm_apply]
  change ((row b a 0).spacing*((n 0:ℝ)-(row b a 0).shift []))^2 +
      (((row b a 1).spacing*((n 1:ℝ)-(row b a 1).shift [n 0]))^2 +
      (((row b a 2).spacing*((n 2:ℝ)-(row b a 2).shift [n 1,n 0]))^2 +
      (((row b a 3).spacing*((n 3:ℝ)-(row b a 3).shift [n 2,n 1,n 0]))^2+0)))=_
  rw [e₀,e₁,e₂,e₃];ring

def basisTrace (b : NormalReciprocalBasis) (a : OSFourSpace) (t : ℝ) :=
  3*∑' k : NormalReciprocalLattice b, exp (-t*‖(k:OSFourSpace)+a‖^2)

theorem basis_trace_weyl (b : NormalReciprocalBasis) (a : OSFourSpace) :
    IntegrableOn (remainder (3*torusVolume b/(16*π^2)) (basisTrace b a)) (Ioi 0) := by
  have h (t : ℝ) (ht : 0<t) : basisTrace b a t = 3*skewTrace (rows b a) [] t := by
    unfold basisTrace
    apply congrArg (3*·)
    rw [← (skew_trace_modes (rows b a) [] ht).2]
    calc _ = ∑' n : Fin 4 → ℤ,exp (-t*‖(modes b n:OSFourSpace)+a‖^2) := ((modes b).tsum_eq _).symm
         _ = _ := tsum_congr (fun n => by rw [row_energy])
  have hi := skew_remainder (row b a 0) (row b a 1) (row b a 2) (row b a 3) []
  have hV : (![ (row b a 0).spacing, (row b a 1).spacing, (row b a 2).spacing, (row b a 3).spacing] : Fin 4 → ℝ) =
      fun i => |coeff b i i| := by funext i; fin_cases i <;> rfl
  dsimp only at hi
  rw [hV,volume_diag] at hi
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold remainder
  rw [h t ht];rfl

/-- The physical volume is independent of the choice of orthonormal axes.
It is (2π)^4 divided by the measured volume of one reciprocal cell. -/
theorem volume_from_cell (b : NormalReciprocalBasis) :
    torusVolume b=(2*π)^4/volume.real (ZSpan.fundamentalDomain b) := by
  rw [torusVolume,ZSpan.measureReal_fundamentalDomain b volume (axes b).toBasis]
  have hv : volume.real (ZSpan.fundamentalDomain (axes b).toBasis)=1 := by
    rw [measureReal_def,measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    simpa only [OrthonormalBasis.coe_toBasis] using congrArg ENNReal.toReal (axes b).volume_parallelepiped
  rw [hv,mul_one]

theorem torus_volume_pos (b : NormalReciprocalBasis) : 0<torusVolume b := by
  unfold torusVolume
  exact div_pos (by positivity) (abs_pos.mpr ((axes b).toBasis.isUnit_det b).ne_zero)

theorem basis_trace_measurable (b : NormalReciprocalBasis) (a : OSFourSpace) : Measurable (basisTrace b a) := by
  let f := fun z : ℝ × NormalReciprocalLattice b => exp (-z.1*‖(z.2:OSFourSpace)+a‖^2)
  have hm : Measurable f := by dsimp [f];fun_prop
  apply measurable_const.mul
  convert (hm.stronglyMeasurable.integral_prod_right' (ν := Measure.count)).measurable using 1
  funext t
  by_cases hi : Integrable (fun k => f (t,k)) Measure.count
  · rw [integral_countable' hi];simp [Measure.real,f]
  · have hn : ¬Summable (fun k => f (t,k)) := by
      intro hs;apply hi;apply integrable_count_iff.mpr
      simpa only [f,Real.norm_of_nonneg (exp_pos _).le] using hs
    rw [integral_undef hi];exact tsum_eq_zero_of_not_summable hn

theorem basis_free_log (b : NormalReciprocalBasis) (a : OSFourSpace) :
    ∃ C : ℝ,0≤C ∧ ∀ r : ℝ,0<r → |freeLog (basisTrace b a) r-(3*torusVolume b/(16*π^3))/r^6|≤C :=
  free_log_estimate (basis_trace_weyl b a)

theorem basis_radial_threshold (b : NormalReciprocalBasis) (a : OSFourSpace)
    {d q E : ℝ} (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hz : u 0=0)
    (hp : ∀ r∈Ioo 0 1,0<u r) (h₁ : ∀ r∈Ioo 0 1,HasDerivAt u (g r) r)
    (h₂ : ∀ r∈Ioo 0 1,HasDerivAt g ((UV.HeatLinkGround.potential d q r-E)*u r) r) (N : ℝ) :
    let p := d-1
    let A := 2*q/p
    let B := 3*torusVolume b/(16*π^3)
    IntegrableOn (weighted (freeLog (basisTrace b a)) u N) (Ioc 0 1) ↔
      6<p ∨ (p=6 ∧ (B<A ∨ (A=B ∧ N<d+1))) :=
  marked_vacuum_threshold (torus_volume_pos b) (basis_trace_measurable b a) (basis_trace_weyl b a)
    hd hq u g hu hz hp h₁ h₂ N

/-- The signed product made out of the actual Fourier vertices is absolutely
integrable. The hypothesis on the radius is the vacuum threshold, and the
only law on the simplex fractions is their joint probability law. -/
theorem basis_amplitude_integrable {I L : ℕ} (b : NormalReciprocalBasis) (a : OSFourSpace)
    {R : RootRouting I L b} (M : Marks R)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → (i : Fin L) → Fin (R.segments i+1) → ℝ) (hwm : ∀ i j,Measurable fun x => w x i j)
    (hw : ∀ s i j,0≤w s i j) (hw1 : ∀ s i,∑ j,w s i j=1)
    {d q E : ℝ} (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hz : u 0=0)
    (hp : ∀ r∈Ioo 0 1, 0<u r) (h₁ : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r)
    (h₂ : ∀ r∈Ioo 0 1, HasDerivAt g ((UV.HeatLinkGround.potential d q r-E)*u r) r)
    (hcrit : 6<d-1 ∨ (d-1=6 ∧ (3*torusVolume b/(16*π^3)<2*q/(d-1) ∨
      (2*q/(d-1)=3*torusVolume b/(16*π^3) ∧ (R.costPower:ℝ)<d+1)))) :
    Integrable (fun z : ℝ × Samples I L b X =>
      weighted (freeLog (basisTrace b a)) u 0 z.1 * M.amplitude z.1 z.2.2.1 z.2.2.2 (w z.2.1))
      (graphLaw I L b μ) :=
  M.integrable_of_weight μ w hwm hw hw1 _ u (free_log_measurable (basis_trace_measurable b a)) hu
    ((basis_radial_threshold b a hd hq u g hu hz hp h₁ h₂ R.costPower).mpr hcrit)

end UV.MarkedRoot
