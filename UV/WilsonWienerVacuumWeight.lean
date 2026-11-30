import UV.WilsonWienerLogSum
import UV.WilsonWienerDisplacedKernel
import UV.ContinueWilsonFreeVacuum

/-! Complete zero-photon Wilson determinant on the original preparation:
the displaced first trace and all subtracted charged modes share one
four-length Fourier expansion. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus MeasureTheory
open scoped Matrix.Norms.L2Operator

theorem Represents.real_exp {B : ℝ} {f : LengthTorus → ℝ} (h : Represents B (fun x => realSpin (f x))) :
    Represents (exp B) (fun x => realSpin (exp (f x))) := by
  have series (z : ℝ) : HasSum (fun n : ℕ => z^n/n.factorial) (exp z) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ℝ z
  have terms (n : ℕ) : Represents (B^n/n.factorial) (fun x => realSpin ((f x)^n/n.factorial)) := by
    have powers := h.powers n
    simp only [realSpin_pow] at powers
    simpa only [abs_of_pos (by positivity : 0<(n.factorial:ℝ)⁻¹),div_eq_inv_mul] using
      powers.real_scale (n.factorial:ℝ)⁻¹
  have e := represents_series terms (series B).summable
  rw [(series B).tsum_eq] at e
  convert e using 1
  funext x; symm
  exact ((Complex.hasSum_ofReal.mpr (series (f x))).smul_const (1:DiracMatrix)).tsum_eq

theorem physical_weight {m w : ℝ} (hm : 0<m) (hw : 0≤w) :
    ∃ (W : LengthTorus → ℝ) (C : ℝ), Represents C (fun x => realSpin (W x)) ∧
      (∀ x,0<W x) ∧ ∀ h, (∀ j,h j∈Icc (1:ℝ) 2) → W (lengthPoint h)=wilsonZeroPhotonWeight m w h := by
  obtain ⟨r,B,rep,agree⟩ := physical_log_sum hm hw
  choose K D kernel read using displaced_kernel_budget
  let a := -4*w/(m+4*w)
  have first (j : Fin 4) := (kernel j).real_scale a
  have total : Represents (∑ j,|a| * D j) (fun x => realSpin (∑ j,a*K j x)) := by
    convert represents_series first (hasSum_fintype _).summable using 1
    · rw [tsum_fintype]
    · funext x; rw [tsum_fintype]
      simp only [realSpin,Complex.ofReal_sum,Finset.sum_smul]
  let W := fun x => exp ((∑ j,a*K j x)+r x)
  refine ⟨W,_,(total.real_add rep).real_exp,fun x => exp_pos _,fun h hh => ?_⟩
  dsimp only [W,wilsonZeroPhotonWeight]; rw [agree h hh]
  apply congrArg exp; congr 1
  unfold wilsonFirstWeight
  simp only [Complex.re_sum,integral_const,measureReal_univ_eq_one,one_smul,
    show (1:ℂ)+1=2 by norm_num,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.re_ofNat]
  apply Finset.sum_congr rfl
  intro j _; rw [read j h (hh j)]; dsimp only [a]; ring

/-- Multiplication by a smooth preparation on the length torus preserves
absolute summability. The function W agrees with the exact vacuum weight
at every physical length, including the edges of the preparation box. -/
theorem prepared_weight {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    {ρ : LengthTorus → ℝ} (H : SmoothLength (fun x => realSpin (ρ x))) :
    ∃ (F : LengthTorus → ℝ) (C : ℝ), Represents C (fun x => realSpin (F x)) ∧
      ∀ h, (∀ j,h j∈Icc (1:ℝ) 2) → F (lengthPoint h)=ρ (lengthPoint h)*wilsonZeroPhotonWeight m w h := by
  obtain ⟨W,B,rep,_,eq⟩ := physical_weight hm hw
  have density : Represents _ (fun x => realSpin (ρ x)) :=
    ⟨_,H.summable,le_rfl,haar_reconstruction H.continuous H.summable⟩
  exact ⟨fun x => ρ x*W x,_,density.real_product rep,fun h hh => congrArg (ρ (lengthPoint h)*·) (eq h hh)⟩

end UV.WilsonWiener
