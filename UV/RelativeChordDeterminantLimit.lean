import UV.RelativeChordFourierAverage
import UV.RelativeChordPositiveWeights
import UV.WilsonChargeInfinite

/-! Unconditional trace-subtracted determinant limit and uniform
ordinary determinant bounds for the relative Wilson Fourier matrices. -/
noncomputable section
namespace UV.RelativeSoft
open Filter MeasureTheory Set Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ENNReal Topology

private theorem positive_weight_mass (hd : ChordFrame) (E : Finset TorusMode) (hE : E.Nonempty) :
    (∫⁻ t, ‖sectionDensity hd (differenceModes E) (fun k => (differenceWeight E k:ℂ)) t‖ₑ
      ∂cellVolume (hd.basis))=1 := by
  let b := hd.basis
  let f := fun x => ((cellSize b*(E.card:ℝ))⁻¹)*‖∑ k∈E,phase (hd.mom k) x‖^2
  have val x : sectionDensity hd (differenceModes E) (fun k => (differenceWeight E k:ℂ)) x = (f x : ℂ) := by
    unfold sectionDensity
    rw [Finset.sum_coe_sort _ (fun k : TorusMode => ((cellSize b)⁻¹:ℝ)*(differenceWeight E k:ℂ)*phase (hd.mom k) x)]
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum,relative_chord_difference_polynomial hd E x]
    dsimp only [f]; push_cast; ring
  have nn x : 0≤f x := by dsimp [f]; have := (cellSize_pos b).le; positivity
  obtain ⟨hi,he⟩ := relative_chord_difference_mass hd E hE
  simp_rw [val,←ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_of_nonneg (nn _)]
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ nn),he,ENNReal.ofReal_one]

/-- Positive, normalized finite Fourier summation gives an ordinary
determinant bound at every real charge, independently of the number or
shape of the retained modes. -/
theorem relative_chord_positive_sections {m : ℝ} (hd : ChordFrame) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : OSFourSpace → OSFourSpace}
      (hA : Continuous A) (E : Finset TorusMode), E.Nonempty →
      ‖(1+relativeCompression hd hs e m hA (differenceModes E) (fun k => (differenceWeight E k:ℂ))).det‖
        ≤ exp (C/σ^4) := by
  obtain ⟨H,hH,square⟩ := relative_chord_section_square hd hm
  obtain ⟨T,hT,trace⟩ := relative_chord_averaged_trace hd hm
  refine ⟨T+H/2,by positivity,?_⟩
  intro σ hs e A hA E hE
  let X := relativeCompression hd hs e m hA (differenceModes E) (fun k => (differenceWeight E k:ℂ))
  have weights (k : differenceModes E) : ‖(differenceWeight E k:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (relative_chord_difference_weight ..).1]
    exact (relative_chord_difference_weight ..).2
  have tr := trace σ hs e hA (differenceModes E) _ (positive_weight_mass hd E hE).le
  exact relative_chord_section_bound X (square σ hs e hA _ _ weights) ((Complex.re_le_norm _).trans tr)

abbrev RelativeSpinMode := Fin 4 × TorusMode

def relativeSpinMatrix {σ : ℝ} (hd : ChordFrame) (hs : σ∈Ioc (0:ℝ) 1) (e m : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (l k : RelativeSpinMode) :=
  (relativeFourierBlock hd hs e hA l.2 k.2*freeDiracPropagator m (hd.mom k.2)) l.1 k.1

private def spinIndex : ((TorusMode×TorusMode) × Fin 4 × Fin 4) ≃ RelativeSpinMode × RelativeSpinMode where
  toFun p := ((p.2.1,p.1.2),(p.2.2,p.1.1))
  invFun p := ((p.2.2,p.1.2),(p.1.1,p.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The second regularized Fredholm determinant exists along unrestricted
finite Fourier-spin sections, at fixed positive mass and geometric width. -/
theorem relative_chord_regularized_limit {m : ℝ} (hd : ChordFrame) (hm : 0<m) :
    ∃ H : ℝ, 0≤H ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : OSFourSpace → OSFourSpace} (hA : Continuous A),
      ∃ z : ℂ, Tendsto (sectionDet (relativeSpinMatrix hd hs e m hA)) atTop (𝓝 z) ∧
        ‖z‖ ≤ exp ((H/σ^4)/2) := by
  obtain ⟨H,hH,bound⟩ := relative_chord_fourier_hilbert_schmidt hd hm
  refine ⟨H,hH,?_⟩
  intro σ hs e A hA
  let X := relativeSpinMatrix hd hs e m hA
  let f := fun p : RelativeSpinMode × RelativeSpinMode => ‖X p.1 p.2‖^2
  let g := fun q : TorusMode × TorusMode =>
    chargeInclusiveSquare (relativeFourierBlock hd hs e hA q.2 q.1*freeDiracPropagator m (hd.mom q.1))
  have pos q : 0≤g q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  obtain ⟨incol,outer,cost⟩ := bound σ hs e hA
  have sm : Summable g := (summable_prod_of_nonneg pos).mpr ⟨incol,outer⟩
  let u := f ∘ spinIndex
  have collapse q : (∑' ij : Fin 4 × Fin 4, u (q,ij)) = g q := by
    rw [tsum_fintype,Fintype.sum_prod_type]
    simp only [g,chargeInclusiveSquare,←Complex.sq_norm]; rfl
  have su : Summable u := (summable_prod_of_nonneg (f := u) (fun _ => sq_nonneg _)).mpr
    ⟨fun _ => summable_of_finite_support (Set.toFinite _), by simpa only [collapse] using sm⟩
  have sf : Summable f := spinIndex.summable_iff.mp su
  obtain ⟨z,hz,hbound⟩ := unrestricted_det_limit X sf
  refine ⟨z,hz,hbound.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by norm_num)))⟩
  calc
    (∑' p,f p) = ∑' p,u p := (spinIndex.tsum_eq f).symm
    _ = ∑' q,g q := by rw [su.tsum_prod]; simp only [collapse]
    _ ≤ _ := by rw [sm.tsum_prod]; exact cost

private def spinTrace {σ : ℝ} (hd : ChordFrame) (hs : σ∈Ioc (0:ℝ) 1) (e m : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (k : TorusMode) :=
  ∑ i : Fin 4, relativeSpinMatrix hd hs e m hA (i,k) (i,k)

private theorem compression_trace {σ : ℝ} (hd : ChordFrame) (hs : σ∈Ioc (0:ℝ) 1) (e m : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (S : Finset TorusMode) (w : TorusMode → ℂ) :
    (relativeCompression hd hs e m hA S (fun k => w k)).trace = ∑ k∈S,w k*spinTrace hd hs e m hA k := by
  simp only [Matrix.trace,Matrix.diag,relativeCompression,Fintype.sum_prod_type,spinTrace,Finset.mul_sum]
  exact Finset.sum_coe_sort S (fun k => ∑ i : Fin 4, w k * relativeSpinMatrix hd hs e m hA (i,k) (i,k))

/-- If the Fourier spin trace is absolutely summable, the same uniform
bound holds for its full sum, with every Fourier weight removed. -/
theorem relative_chord_trace_sum {m : ℝ} (hd : ChordFrame) (hm : 0<m) :
    ∃ T : ℝ, 0≤T ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : OSFourSpace → OSFourSpace} (hA : Continuous A),
      let τ := fun k => ∑ i : Fin 4, relativeSpinMatrix hd hs e m hA (i,k) (i,k)
      Summable τ → ‖∑' k,τ k‖≤T/σ^4 := by
  obtain ⟨T,hT,H⟩ := relative_chord_averaged_trace hd hm
  refine ⟨T,hT,?_⟩
  intro σ hs e A hA τ hτ
  let a := fun N k => (differenceWeight (modeBox N) k:ℂ)*τ k
  have lim : Tendsto (fun N => ∑' k,a N k) atTop (𝓝 (∑' k,τ k)) := by
    apply tendsto_tsum_of_dominated_convergence hτ.norm
    · intro k
      simpa only [Complex.ofReal_one,one_mul] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (relative_chord_difference_exhaustion k)).mul_const (τ k)
    · exact Eventually.of_forall fun N k => by
        rw [show ‖a N k‖=‖(differenceWeight (modeBox N) k:ℂ)‖*‖τ k‖ from norm_mul ..,
          Complex.norm_real,Real.norm_of_nonneg (relative_chord_difference_weight ..).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (relative_chord_difference_weight ..).2
  apply le_of_tendsto lim.norm
  apply Eventually.of_forall
  intro N
  let E := modeBox N
  have hE : E.Nonempty := ⟨0,(mem_modeBox ..).mpr (fun i => by simp)⟩
  have hz (k) (hk : k∉differenceModes E) : a N k=0 := by
    have empty : differencePairs E k=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp; exact hk (Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩)
    simp [a,←show E=modeBox N from rfl,differenceWeight,empty]
  rw [tsum_eq_sum hz]
  exact (compression_trace hd hs e m hA (differenceModes E) (fun k => (differenceWeight E k:ℂ))) ▸
    H σ hs e hA (differenceModes E) _ (positive_weight_mass hd E hE).le

/-- Unweighted ordinary determinants converge along every exhaustion by complete
momentum spin blocks if the spin-summed Fourier diagonal is absolutely summable.
The constant in the modulus bound is independent of the charge and field. -/
theorem relative_chord_ordinary_limit {m : ℝ} (hd : ChordFrame) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : OSFourSpace → OSFourSpace} (hA : Continuous A),
      let X := relativeSpinMatrix hd hs e m hA
      Summable (fun k => ∑ i : Fin 4, X (i,k) (i,k)) →
      ∃ z : ℂ, Tendsto (fun s : Finset TorusMode => (1+spinCut X s).det) atTop (𝓝 z) ∧
        ‖z‖ ≤ exp (C/σ^4) := by
  obtain ⟨H,hH,reg⟩ := relative_chord_regularized_limit hd hm
  obtain ⟨T,hT,trace⟩ := relative_chord_trace_sum hd hm
  refine ⟨T+H/2,by positivity,?_⟩
  intro σ hs e A hA X hτ
  let τ := fun k => ∑ i : Fin 4,X (i,k) (i,k)
  obtain ⟨z,hz,hbound⟩ := reg σ hs e hA
  have tr (s : Finset TorusMode) : (spinCut X s).trace = ∑ k∈s,τ k := by
    rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
    exact Finset.sum_coe_sort s τ
  have trlim : Tendsto (fun s => (spinCut X s).trace) atTop (𝓝 (∑' k,τ k)) :=
    hτ.hasSum.congr (fun s => (tr s).symm)
  have restored := (Complex.continuous_exp.continuousAt.tendsto.comp trlim).mul (spin_section_limit X hz)
  refine ⟨Complex.exp (∑' k,τ k)*z,restored.congr (fun s => ?_),?_⟩
  · change Complex.exp (spinCut X s).trace * ((1+spinCut X s).det*Complex.exp (-(spinCut X s).trace))=_
    rw [mul_left_comm,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  · rw [norm_mul,Complex.norm_exp]
    have first := (Complex.re_le_norm _).trans (trace σ hs e hA hτ)
    exact (mul_le_mul (exp_le_exp.mpr first) hbound (norm_nonneg _) (exp_pos _).le).trans_eq
      (by rw [←exp_add]; congr 1; ring)

/-- The same integrable majorant controls every normalized difference section on
the minimizing-width branch, even after an arbitrary fixed inverse radial power.
No measurability of a field selected separately at each radius is required for
the pointwise inequality. -/
theorem relative_chord_section_radial_majorant {m κ a : ℝ}
    (hd : ChordFrame) (hm : 0<m) (hκ : 0<κ) (ha : 0<a) (p : ℝ) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Ioc 0 1) ∧
      ∀ r ∈ Ioc (0:ℝ) 1, ∀ σ (hs : σ∈Ioc (0:ℝ) 1), σ^2=κ*r →
      ∀ e {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (E : Finset TorusMode), E.Nonempty →
      r^(4-p)*exp (-a*(r⁻¹)^3)*
        ‖(1+relativeCompression hd hs e m hA (differenceModes E) (fun k => (differenceWeight E k:ℂ))).det‖
        ≤ M r := by
  obtain ⟨C,hC,bound⟩ := relative_chord_positive_sections hd hm
  refine ⟨_,relative_chord_radial_margin ha (div_nonneg hC (sq_pos_of_pos hκ).le) p,?_⟩
  intro r hr σ hs width e A hA E hE
  have scale : C/σ^4=(C/κ^2)*(r⁻¹)^2 := by
    rw [show σ^4=(σ^2)^2 by ring,width,mul_pow,div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
  have factor := mul_nonneg (rpow_nonneg hr.1.le (4-p)) (exp_pos (-a*(r⁻¹)^3)).le
  exact (mul_le_mul_of_nonneg_left (bound σ hs e hA E hE) factor).trans_eq
    (by rw [mul_assoc,←exp_add,scale])

end UV.RelativeSoft
