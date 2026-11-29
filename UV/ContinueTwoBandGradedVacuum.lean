import UV.ContinueTwoBandGradedSchwartz
import UV.ContinueTwoBandFourierVacuum
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! Singular-pair vacuum budgets for arbitrary Hermitian odd Schwartz
matrix symbols on the fixed sector's spatial torus. Positive eigenvalues
are counted with multiplicity; zero and opposite partners contribute
unit overlap and zero sea displacement in this enumeration. -/

noncomputable section
open Matrix Real Filter
open scoped Matrix.Norms.L2Operator SchwartzMap Topology

namespace UV.SectorPlane

theorem graded_mixing_half_angle {m : ℝ} (hm : 0<m) (t : ℝ) :
    twoBandMixingAngle m t = arctan (t/m)/2 := by
  let E := twoBandGap m t
  have hE : m ≤ E := twoBand_mass_le_gap hm t
  have hpos : 0<E+m := by linarith
  have he := twoBand_gap_sq m t
  change E^2=m^2+t^2 at he
  have ha : |t| < E+m := by
    have h := sq_abs t
    nlinarith [abs_nonneg t,sq_nonneg (|t|-(E+m)),mul_pos hm (hm.trans_le hE)]
  have hr : |t/(E+m)|<1 := by rw [abs_div,abs_of_pos (hpos),div_lt_one hpos]; exact ha
  have h := Real.two_mul_arctan (abs_lt.mp hr).1 (abs_lt.mp hr).2
  have hD : 1-(t/(E+m))^2 ≠ 0 := by
    have ⟨h₁,h₂⟩ := abs_lt.mp hr
    nlinarith [mul_pos (show 0<1+t/(E+m) by linarith) (show 0<1-t/(E+m) by linarith)]
  have hid : 2*(t/(E+m))/(1-(t/(E+m))^2) = t/m := by
    apply (div_eq_div_iff hD hm.ne').mpr
    rw [div_pow]
    field_simp [hpos.ne']
    nlinarith [congrArg (· * t) he]
  rw [hid] at h
  change arctan (t/(E+m))=_
  linarith

theorem graded_sea_shift {m : ℝ} (hm : 0<m) (t : ℝ) :
    0 ≤ twoBandGap m t-m ∧ twoBandGap m t-m ≤ t^2/(2*m) := by
  have h := twoBand_mass_le_gap hm t
  refine ⟨sub_nonneg.mpr h,?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith [twoBand_gap_sq m t,sq_nonneg (twoBandGap m t-m)]

/-- The rotation estimates apply to any square-summable family of paired
blocks. The finite cutoff determinants use the actual mixed Gram matrices
of their unit occupied spinors. -/
theorem graded_paired_overlap {κ : Type*} [DecidableEq κ] {m : ℝ} (hm : 0<m) (t : κ → ℝ)
    (ht : Summable fun k => (t k)^2) :
    Summable (fun k => (arctan (t k/m)/2)^2) ∧
    Summable (fun k => twoBandGap m (t k)-m) ∧
    ∃ a : ℝ, 0<a ∧ HasProd (fun k => cos (arctan (t k/m)/2)) a ∧
      Tendsto (fun S : Finset κ => (twoBandCutoffGram m (fun i : S => t i.val)).det) atTop (𝓝 (a:ℂ)) := by
  let θ := fun k => twoBandMixingAngle m (t k)
  have hθ : Summable (fun k => (θ k)^2) := by
    apply (ht.mul_right ((2*m)^2)⁻¹).of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    calc
      (θ k)^2 = |θ k|^2 := (sq_abs _).symm
      _ ≤ (|t k|/(2*m))^2 := pow_le_pow_left₀ (abs_nonneg _) (twoBand_mixing_angle_bound hm _) _
      _ = (t k)^2*((2*m)^2)⁻¹ := by rw [div_pow,sq_abs,div_eq_mul_inv]
  have hsum := (ht.mul_right (2*m)⁻¹).of_nonneg_of_le (fun k => (graded_sea_shift hm (t k)).1)
    (fun k => by simpa [div_eq_mul_inv] using (graded_sea_shift hm (t k)).2)
  have hDev : Summable (fun k => cos (θ k)-1) := by
    apply (hθ.mul_left (1/2:ℝ)).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_of_nonpos (by linarith [cos_le_one (θ k)])]
    linarith [one_sub_sq_div_two_le_cos (x := θ k)]
  have hLog : Summable (fun k => log (cos (θ k))) := (summable_log_one_add_of_summable hDev).congr (fun k => by congr 1; ring)
  have hP := Real.hasProd_of_hasSum_log (fun k => twoBand_onsite_overlap_pos m (t k)) hLog.hasSum
  refine ⟨by simpa only [θ,graded_mixing_half_angle hm] using hθ,hsum,_,exp_pos _,
    by simpa only [graded_mixing_half_angle hm] using hP,?_⟩
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp hP).congr'
  apply Eventually.of_forall
  intro S
  simp only [Function.comp_apply,twoBand_cutoff_gram_det,Complex.ofReal_prod]
  exact (Finset.prod_coe_sort S (fun i => (cos (θ i):ℂ))).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def GradedHopping.pairMagnitude (A : GradedHopping ι) (i : ι) := max 0 (A.hopHermitian.eigenvalues i)

theorem GradedHopping.pair_bound (A : GradedHopping ι) (i : ι) : 0 ≤ A.pairMagnitude i ∧ A.pairMagnitude i ≤ ‖A.hop‖ :=
  ⟨le_max_left _ _,max_le (norm_nonneg _) ((le_abs_self _).trans (spectrum.norm_le_norm_of_mem
    (A.hopHermitian.eigenvalues_mem_spectrum_real i)))⟩

/-- The singular-pair cost of a fixed finite-dimensional graded Schwartz
symbol is square summable on the full rectangular torus, uniformly
including zero hopping modes and spectral multiplicity. -/
theorem graded_lattice_singular_pairs {L₁ L₂ L₃ : ℝ} (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃)
    (A : Spatial → GradedHopping ι) (f : 𝓢(Spatial,Matrix ι ι ℂ)) (hf : ∀ k,(A k).hop=f k)
    (s : Spatial) :
    let t := fun p : (ℤ × ℤ × ℤ) × ι => (A (repairTorusMomentum L₁ L₂ L₃ p.1+s)).pairMagnitude p.2
    Summable (fun k => (t k)^2) := by
  intro t
  let p := fun k => repairTorusMomentum L₁ L₂ L₃ k+s
  let C := SchwartzMap.seminorm ℝ 0 0 f
  obtain ⟨B,hB,hs⟩ := graded_schwartz_lattice_derivatives h₁ h₂ h₃ f 0
  specialize hs s
  simp only [norm_iteratedFDeriv_zero] at hs
  rw [summable_prod_of_nonneg (fun k => sq_nonneg _)]
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simp only [tsum_fintype]
  apply ((hs.1.mul_left C).mul_left (Fintype.card ι:ℝ)).of_nonneg_of_le (fun k => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  intro k
  calc
    _ ≤ ∑ _i : ι, C*‖f (p k)‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hb := (A (p k)).pair_bound i
      rw [hf] at hb
      exact (sq (t (k,i))) ▸ mul_le_mul (hb.2.trans (f.norm_le_seminorm ℝ _)) hb.2 hb.1 (by dsimp [C]; positivity)
    _ = _ := by simp [p]

end UV.SectorPlane
