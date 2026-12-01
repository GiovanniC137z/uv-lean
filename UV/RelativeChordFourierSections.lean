import UV.RelativeChordFourierBlocks
import UV.RelativeChordPairing

/-! Actual finite Fourier compressions of YR₀. The trace is evaluated
with an arbitrary scalar Fourier weight, including a sharp projection. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator

def relativeCompression {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (e m : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (S : Finset TorusMode) (w : S → ℂ) :
    Matrix (S × Fin 4) (S × Fin 4) ℂ := fun l k =>
      w k.1 * (relativeFourierBlock hd hs e hA l.1 k.1 * freeDiracPropagator m (boxMomentum d k.1)) l.2 k.2

/-- Cutting off any finite set of momenta and multiplying the returning
modes by arbitrary contractions preserves the same square bound. -/
theorem relative_chord_section_square {d m : ℝ} (hd : 0<d) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : OSFourSpace → OSFourSpace}
      (hA : Continuous A) (S : Finset TorusMode) (w : S → ℂ), (∀ k, ‖w k‖≤1) →
      UV.WilsonCharge.squareSum (relativeCompression hd hs e m hA S w) ≤ C/σ^4 := by
  classical
  obtain ⟨C,hC,H⟩ := relative_chord_fourier_hilbert_schmidt hd hm
  refine ⟨C,hC,?_⟩
  intro σ hs e A hA S w hw
  let X := fun j k => relativeFourierBlock hd hs e hA j k * freeDiracPropagator m (boxMomentum d k)
  let E := fun j k => chargeInclusiveSquare (X j k)
  have nn j k : 0≤E j k := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
  obtain ⟨sc,st,bound⟩ := H σ hs e hA
  have cost (k : S) : (∑ j : S,E j k) ≤ ∑' j,E j k := by
    rw [Finset.sum_coe_sort S (fun j => E j k)]
    exact (sc k).sum_le_tsum S (fun j _ => nn j _)
  have total : (∑ k : S,∑' j,E j (k:TorusMode)) ≤ C/σ^4 := by
    rw [Finset.sum_coe_sort S (fun k => ∑' j,E j k)]
    exact (st.sum_le_tsum S (fun k _ => tsum_nonneg fun j => nn j k)).trans bound
  apply le_trans _ ((Finset.sum_le_sum (fun k _ => cost k)).trans total)
  unfold UV.WilsonCharge.squareSum
  simp_rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ l : S, ∑ i : Fin 4, ∑ k : S, ∑ j : Fin 4, ‖X l k i j‖^2 := by
      simp only [relativeCompression,norm_mul]
      gcongr with l _ i _ k _ j _
      exact mul_le_of_le_one_left (norm_nonneg _) (hw k)
    _ = ∑ l : S, ∑ k : S, ∑ i : Fin 4, ∑ j : Fin 4, ‖X l k i j‖^2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [E,chargeInclusiveSquare,←Complex.sq_norm]; exact Finset.sum_comm

private def entryProduct {d σ : ℝ} (hd : 0<d) (_hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (_ : Continuous A) (l k : TorusMode) (i j : Fin 4) (x y : OSFourSpace) :=
  conj (normalizedWave (boxBasis hd) (boxMomentum d l) x)*
    (relativeChordEndpoint (boxBasis hd) σ e A x y (i,j) * normalizedWave (boxBasis hd) (boxMomentum d k) y)

private theorem entryProduct_integrable {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (l k : TorusMode) (i j : Fin 4) :
    let μ := cellVolume (boxBasis hd)
    Integrable (fun p : OSFourSpace × OSFourSpace => entryProduct hd hs e hA l k i j p.1 p.2) (μ.prod μ) := by
  intro μ
  let b := boxBasis hd
  let K := relativeSquareKernel b hs e hA i j
  have hi := ((memLp_two_iff_integrable_sq_norm K.measurable.aestronglyMeasurable).mpr K.square).integrable one_le_two
  let a := (sqrt (cellSize b))⁻¹
  have wn (q x) : ‖normalizedWave b q x‖=a := by simp [normalizedWave,phase_norm,a,abs_of_nonneg (sqrt_nonneg _)]
  have mw (q : OSFourSpace) : Measurable (normalizedWave b q) := by unfold normalizedWave phase; fun_prop
  apply (hi.norm.const_mul (a*a)).mono'
  · exact (((Complex.continuous_conj.measurable.comp (mw (boxMomentum d l))).comp measurable_fst).mul
      (K.measurable.mul ((mw (boxMomentum d k)).comp measurable_snd))).aestronglyMeasurable
  · exact ae_of_all _ fun p => by
      change ‖conj (normalizedWave b _ p.1)*(_*normalizedWave b _ p.2)‖ ≤ (a*a)*‖K.val p.1 p.2‖
      rw [norm_mul,norm_mul,RCLike.norm_conj,wn,wn]; change a*(‖K.val p.1 p.2‖*a) ≤ _; apply le_of_eq; ring

private theorem entryProduct_integral {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (l k : TorusMode) (i j : Fin 4) :
    let μ := cellVolume (boxBasis hd)
    (∫ p : OSFourSpace × OSFourSpace, entryProduct hd hs e hA l k i j p.1 p.2 ∂μ.prod μ) =
      relativeFourierBlock hd hs e hA l k i j := by
  intro μ
  rw [relative_chord_fourier_entry,integral_prod _ (entryProduct_integrable hd hs e hA l k i j)]
  simp only [entryProduct,integral_const_mul]

/-- Free returning kernel in a finite set of Fourier modes. The phase
is incoming at y and conjugated at x. -/
def returnSection {d : ℝ} (hd : 0<d) (m : ℝ) (S : Finset TorusMode) (w : S → ℂ)
    (x y : OSFourSpace) : DiracMatrix := ∑ k : S, (w k * conj (normalizedWave (boxBasis hd) (boxMomentum d k) x)*
      normalizedWave (boxBasis hd) (boxMomentum d k) y) • freeDiracPropagator m (boxMomentum d k)

def spinContraction (Y : SpinHS) (R : DiracMatrix) := ∑ i : Fin 4, ∑ j : Fin 4, Y (i,j)*R j i

/-- Exact ordinary trace for every finite weighted section of the
relative interaction, with the same Wilson endpoint as in the full pairing. -/
theorem relative_chord_section_trace {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (e m : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (S : Finset TorusMode) (w : S → ℂ) :
    let b := boxBasis hd
    let μ := cellVolume b
    (relativeCompression hd hs e m hA S w).trace =
      ∫ p : OSFourSpace × OSFourSpace, spinContraction (relativeChordEndpoint b σ e A p.1 p.2)
          (returnSection hd m S w p.1 p.2) ∂μ.prod μ := by
  intro b μ
  let Y := relativeChordEndpoint b σ e A
  let R := fun k : S => freeDiracPropagator m (boxMomentum d k)
  let f := fun (k : S) (i j : Fin 4) (p : OSFourSpace × OSFourSpace) =>
    entryProduct hd hs e hA k k i j p.1 p.2 * (w k*R k j i)
  have hi k i j : Integrable (f k i j) (μ.prod μ) := (entryProduct_integrable hd hs e hA k k i j).mul_const _
  have eqn p : spinContraction (Y p.1 p.2) (returnSection hd m S w p.1 p.2) = ∑ k : S,∑ i,∑ j,f k i j p := by
    simp only [spinContraction,returnSection,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    calc
      _ = ∑ i : Fin 4,∑ k : S,∑ j : Fin 4,f k i j p := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset S))]
        apply Finset.sum_congr rfl; intro k _
        exact Finset.sum_congr rfl fun j _ => by dsimp [f,R,Y,entryProduct,b]; ring
      _ = _ := Finset.sum_comm
  change _ = ∫ p, spinContraction (Y p.1 p.2) (returnSection hd m S w p.1 p.2) ∂μ.prod μ
  simp_rw [eqn]
  have h1 k i : (∫ p, ∑ j,f k i j p ∂μ.prod μ) = ∑ j,∫ p,f k i j p ∂μ.prod μ :=
    integral_finset_sum _ (fun j _ => hi k i j)
  have h2 k : (∫ p, ∑ i,∑ j,f k i j p ∂μ.prod μ) = ∑ i,∫ p,∑ j,f k i j p ∂μ.prod μ :=
    integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi k i j))
  rw [integral_finset_sum (f := fun k p => ∑ i,∑ j,f k i j p) _ (fun k _ => integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi k i j)))]
  simp_rw [h2,h1]
  simp only [relativeCompression,Matrix.trace,Matrix.diag,Fintype.sum_prod_type,Matrix.mul_apply,Finset.mul_sum,
    f,integral_mul_const]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _
  exact Finset.sum_congr rfl fun j _ => by rw [entryProduct_integral hd hs e hA k k i j]; dsimp [R]; ring

end UV.RelativeSoft
