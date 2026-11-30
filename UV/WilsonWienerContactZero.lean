import UV.WilsonWienerContact

/-! The retained charged constant mode isolates a noncancelling transverse
part of the full Wilson contact at the physical visit coefficient. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus AddCircle MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance contactZeroCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance contactZeroCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance contactZeroCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem constant_charged_inverse {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Chart) :
    ((wilsonPrincipal m w 0:ℂ) • (1:DiracMatrix)+wilsonFreeHop w 0 h)⁻¹=(m:ℂ)⁻¹ • 1 := by
  rw [wilson_free_exact_inverse hm hw]
  have z : wilsonSineMomentum 0 h=0 := by ext j; simp [wilsonSineMomentum]
  have mass : wilsonCosineMass m w 0 h=m := by simp [wilsonCosineMass,wilsonPrincipal]; ring
  simp only [mass,z,freeDiracPropagator,norm_zero,zero_pow (by decide : 2≠0),zero_add,Complex.ofReal_pow,
    freeDiracNumerator,diracSlash,PiLp.zero_apply,Complex.ofReal_zero,zero_smul,sum_const_zero,smul_zero,
    zero_add,smul_smul]
  congr 1
  field_simp

def contactLengthMoment (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (j : Fin 4) (a : ℕ) :=
  ∫ x : LengthTorus, preparedVacuum m w ρ x * (cellLength x j)^a

def constantSpinFactor (m w : ℝ) (s : Bool) (a : ℕ) : ℂ :=
  (-Complex.I)^a*(wilsonHopSign s:ℂ)^a*(m:ℂ)⁻¹*(-2*(w:ℂ))

theorem constant_transverse_amplitude {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (ρ : Fin 4 → ℝ → ℝ) (j : Fin 4) (s : Bool) {a : ℕ}
    (P : Fin a → Frequency) (perp : ∀ i, P i j=0) :
    contactAmplitude m w ρ j s P 0 =
      constantSpinFactor m w s a*(contactLengthMoment m w ρ j a:ℂ) := by
  have form (x : LengthTorus) :
      wilsonMarkCharacter (wilsonHopSign s*(0:Frequency) j) (cellLength x j) *
        (contactCell m w ρ j s P 0 x).trace =
      constantSpinFactor m w s a * ((preparedVacuum m w ρ x*(cellLength x j)^a:ℝ):ℂ) := by
    simp only [contactCell,constant_charged_inverse hm hw,Pi.zero_apply,mul_zero,wilsonMarkCharacter,Int.cast_zero,
      zero_mul,Complex.exp_zero,one_mul,perp,wilson_segment_zero,prod_const,card_univ,Fintype.card_fin,
      smul_mul_assoc,one_mul,Matrix.trace_smul,smul_eq_mul,wilson_visit_spin_trace,constantSpinFactor,
      Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_pow,mul_pow]
    ring
  unfold contactAmplitude
  simp_rw [form]
  rw [integral_const_mul,integral_complex_ofReal]
  rfl

theorem positive_contact_moment {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (nonneg : ∀ j t,0≤ρ j t) (somePos : ∀ j,∃ t,0<ρ j t) (j : Fin 4) (a : ℕ) :
    0<contactLengthMoment m w ρ j a := by
  obtain ⟨B,vac⟩ := prepared_vacuum_symbol hm hw ρ sm supp
  obtain ⟨L,_,smooth,read,_,_⟩ := segment_budget
  let W := preparedVacuum m w ρ
  have cw : Continuous W := by
    let eval := fun A : DiracMatrix => (A 0 0).re
    have ce : Continuous eval := by dsimp [eval]; fun_prop
    simpa [Function.comp_def,eval,realSpin,W,Matrix.smul_apply,Matrix.one_apply] using ce.comp vac.continuous
  let f := fun x : LengthTorus => W x*(L ((fourier 1 (x j)).re))^a
  have cf : Continuous f := by
    have wave : Continuous (fun x : LengthTorus => (fourier (1:ℤ) (x j)).re) :=
      Complex.continuous_re.comp ((fourier (1:ℤ)).continuous.comp (continuous_apply j))
    exact cw.mul ((smooth.continuous.comp wave).pow a)
  have matchLength (x) : f x=W x*(cellLength x j)^a := by
    by_cases box : cellLength x j∈Icc (1:ℝ) 2
    · have eq : (fourier (1:ℤ) (x j)).re=cos (cellLength x j) := by
        conv_lhs => rw [←(cell_read x).2]
        simp only [wave_on_lengthPoint,Complex.exp_ofReal_mul_I_re,Int.cast_one,one_mul]
      simp only [f,eq,read _ box]
    · have z : ρ j (cellLength x j)=0 := Function.notMem_support.mp (fun hn => box (supp j hn))
      have wz : W x=0 := by unfold W preparedVacuum; exact mul_eq_zero_of_left (prod_eq_zero (mem_univ j) z) _
      simp only [f,wz,zero_mul]
  have wn (x : LengthTorus) : 0≤W x := mul_nonneg
    (prod_nonneg (fun i _ => nonneg i _)) (exp_pos _).le
  have fn : 0≤f := fun x => (matchLength x).symm ▸ mul_nonneg (wn x) (pow_nonneg ((cell_read x).1 j).1.le a)
  choose h hp using somePos
  have box (i) : h i∈Icc (1:ℝ) 2 := supp i (Function.mem_support.mpr (hp i).ne')
  let x := lengthPoint h
  have hread (i) : cellLength x i=h i := length_in_cell h i
    ⟨zero_lt_one.trans_le (box i).1,(box i).2.trans (by linarith [Real.pi_gt_three])⟩
  have nz : f x≠0 := by
    rw [matchLength]
    dsimp only [W,preparedVacuum]
    simp_rw [hread]
    exact (mul_pos (mul_pos (prod_pos (fun i _ => hp i)) (exp_pos _))
      (pow_pos (zero_lt_one.trans_le (box j).1) a)).ne'
  have hi := cf.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=volume) (HasCompactSupport.of_compactSpace _) fn nz
  simpa only [matchLength,contactLengthMoment] using hi

end UV.WilsonWiener
