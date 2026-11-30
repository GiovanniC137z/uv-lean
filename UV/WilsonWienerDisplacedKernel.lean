import UV.WilsonWienerDisplacedSeries

/-! Absolutely convergent length Fourier series for the displaced heat
trace, localized away from the charged diagonal on the preparation support. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus AddCircle
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

private theorem character_spin (q : Frequency) :
    Represents 1 (fun x => mFourier q x • (1 : DiracMatrix)) := by
  simpa using of_atoms (fun _ : Unit => q) (fun _ => (1:DiracMatrix)) (hasSum_fintype _).summable (B:=1) (by simp)

theorem cosine_budget (q : Frequency) : Represents 1 (fun x => realSpin (mFourier q x).re) := by
  have h := character_spin q
  have both := (h.add h.adjoint).scale ((2:ℂ)⁻¹)
  convert both using 1
  · norm_num
  · funext x
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Complex.star_def,←add_smul,smul_smul,realSpin]
    apply congrArg (fun z : ℂ => z • (1:DiracMatrix))
    rw [Complex.add_conj]; push_cast; ring

theorem cosine_series_budget {c : ℤ → ℝ} (sc : Summable (fun n => |c n|)) (j : Fin 4) :
    Represents (∑' n, |c n|) (fun x => realSpin (∑' n, c n*(fourier n (x j)).re)) := by
  have modes (n : ℤ) : Represents |c n| (fun x => realSpin (c n*(fourier n (x j)).re)) := by
    simpa only [mul_one,length_axis_character] using (cosine_budget (Pi.single j n)).real_scale (c n)
  convert represents_series modes sc using 1
  funext x; symm
  have sx : Summable (fun n => c n*(fourier n (x j)).re) := sc.of_norm_bounded fun n => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))
  exact ((Complex.hasSum_ofReal.mpr sx.hasSum).smul_const (1:DiracMatrix)).tsum_eq

theorem Represents.real_product {B C : ℝ} {f g : LengthTorus → ℝ}
    (hf : Represents B (fun x => realSpin (f x))) (hg : Represents C (fun x => realSpin (g x))) :
    Represents (B*C) (fun x => realSpin (f x*g x)) := by
  simpa only [realSpin,smul_mul_smul,one_mul,Complex.ofReal_mul] using hf.product hg

theorem displaced_kernel_budget (j : Fin 4) :
    ∃ (K : LengthTorus → ℝ) (B : ℝ), Represents B (fun x => realSpin (K x)) ∧
      ∀ h : Chart, h j ∈ Icc (1:ℝ) 2 → K (lengthPoint h)=wilsonDisplacedKernel (h j) := by
  obtain ⟨c,sc,physical⟩ := displaced_cosine_series
  obtain ⟨X,sX,interior,box⟩ := cosine_cut
  let Y := fun z => (1-X z)⁻¹
  have sy : ContDiff ℝ (⊤:ℕ∞) Y := (contDiff_const.sub sX).inv (fun z => (sub_pos.mpr (abs_lt.mp (interior z)).2).ne')
  let A := fun x : LengthTorus => reciprocalOn Y (x j)
  let S := fun x : LengthTorus => ∑' n, c n*(fourier n (x j)).re
  let smooth : SmoothLength (fun x => realSpin (A x)) :=
    ⟨fun a => realSpin (A (chartPoint a)),spin_smul_smooth (Complex.ofRealCLM.contDiff.comp (reciprocal_smooth sy j)) contDiff_const,fun _ => rfl⟩
  have window : Represents _ (fun x => realSpin (A x)) :=
    ⟨_,smooth.summable,le_rfl,haar_reconstruction smooth.continuous smooth.summable⟩
  refine ⟨fun x => A x*S x,_,window.real_product (cosine_series_budget sc j),fun h hh => ?_⟩
  have su : S (lengthPoint h)=(1-cos (h j))*wilsonDisplacedKernel (h j) := by
    simpa only [S,wave_on_lengthPoint,Complex.exp_ofReal_mul_I_re] using (physical (h j)).tsum_eq
  have ch : X (cos (h j))=cos (h j) := box _ hh
  have nz : 1-cos (h j)≠0 := (sub_pos.mpr (ch ▸ (abs_lt.mp (interior _)).2)).ne'
  simp only [A,reciprocalOn,wave_on_lengthPoint,Complex.exp_ofReal_mul_I_re,Int.cast_one,one_mul,Y,ch,su,
    inv_mul_cancel_left₀ nz]

end UV.WilsonWiener
