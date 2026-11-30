import UV.ContinueOpeningGaussianWaves
import UV.ContinuationSectorPlane
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Angular-frequency Parseval on a finite time interval for bounded measurable
weights. Averaging the exact circle Parseval identity over one frequency cell
covers the entire real frequency axis. -/

noncomputable section
open Real MeasureTheory Set Filter AddCircle
open scoped ENNReal
namespace UV.MovingChargedDepth

def intervalAmplitude (a b : ℝ) (f : ℝ → ℂ) (ν : ℝ) : ℂ :=
  ∫ t in a..b, f t * UV.openingFourierWave ν t

private theorem amplitude_grid (a T x : ℝ) (hT : 0<T) (f : ℝ → ℂ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ s, ‖f s‖≤M) :
    HasSum (fun n : ℤ => ‖intervalAmplitude a (a+T) f (-(2*π/T)*(x+n))‖^2)
      (T*(∫ t in Ioc a (a+T), ‖f t‖^2)) := by
  letI : Fact (0<T) := ⟨hT⟩
  let D := 2*π/T
  let v := fun t => f t * UV.openingFourierWave (-D*x) t
  let V := AddCircle.liftIoc T a v
  have hV : Measurable V := (hf.mul (UV.opening_fourier_wave_continuous _).measurable).comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc T a).measurable)
  have hv (t : ℝ) : ‖v t‖=‖f t‖ := by simp [v,UV.opening_fourier_wave_norm]
  have hL : MemLp V 2 haarAddCircle := MemLp.of_bound hV.aestronglyMeasurable M
    (ae_of_all _ fun s => (hv _).le.trans (hM _))
  let F := hL.toLp V
  have hcoe : ⇑F =ᵐ[haarAddCircle] V := hL.coeFn_toLp
  have hcoeff (n : ℤ) : fourierCoeff F n = (T:ℂ)⁻¹ * intervalAmplitude a (a+T) f (-D*(x+n)) := by
    have e : fourierCoeff F n = fourierCoeff V n := by
      apply integral_congr_ae
      filter_upwards [hcoe] with s hs
      rw [hs]
    rw [e,fourierCoeff_eq_intervalIntegral _ _ a,intervalAmplitude,one_div,Complex.real_smul,Complex.ofReal_inv]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change fourier (-n) (t:AddCircle T) * liftIoc T a v t = _
    rw [liftIoc_coe_apply ht,fourier_coe_apply]
    simp only [v,UV.openingFourierWave]
    rw [mul_left_comm,←Complex.exp_add]
    congr 2
    dsimp [D]
    push_cast
    ring
  have hsum : Summable fun n : ℤ => ‖fourierCoeff F n‖^2 := by
    have hs := Memℓp.summable (by norm_num : 0<(2:ℝ≥0∞).toReal) (fourierBasis.repr F).property
    simpa only [ENNReal.toReal_ofNat,rpow_two,fourierBasis_repr] using hs
  have hn (n : ℤ) : T^2 * ‖fourierCoeff F n‖^2 = ‖intervalAmplitude a (a+T) f (-D*(x+n))‖^2 := by
    rw [hcoeff,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hT.le]
    field_simp
  have hi : T * (∫ s : AddCircle T, ‖F s‖^2 ∂haarAddCircle) = ∫ t in Ioc a (a+T), ‖f t‖^2 := by
    rw [integral_congr_ae (hcoe.mono fun _ e => congrArg (fun z : ℂ => ‖z‖^2) e)]
    have he := AddCircle.integral_preimage T a (fun s => ‖V s‖^2)
    rw [volume_eq_smul_haarAddCircle,integral_smul_measure,ENNReal.toReal_ofReal hT.le,smul_eq_mul] at he
    rw [←he]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp only [V,liftIoc_coe_apply ht,hv])
  have hh := hsum.hasSum.mul_left (T^2)
  rw [tsum_sq_fourierCoeff,show T^2=T*T from (sq T),mul_assoc,hi] at hh
  exact hh.congr_fun fun n => by simpa only [sq] using (hn n).symm

private theorem grid_integral (F : ℝ → ℝ) (hf : Measurable F) (hpos : ∀ x, 0≤F x) (C : ℝ)
    (h : ∀ x : ℝ, HasSum (fun n : ℤ => F (x+n)) C) :
    Integrable F ∧ (∫ x,F x)=C := by
  let G := fun x => ENNReal.ofReal (F x)
  have hg : Measurable G := hf.ennreal_ofReal
  have shift (n : ℤ) : (∫⁻ x in Ioc (0:ℝ) 1, G (x+n)) = ∫⁻ x in Ioc ((0:ℝ)+n) (0+n+1), G x := by
    have he : (fun x : ℝ => x+n) ⁻¹' Ioc ((0:ℝ)+n) (0+n+1)=Ioc (0:ℝ) 1 := by
      ext s
      simp only [mem_preimage,mem_Ioc,zero_add]
      constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
    rw [←he]
    exact (measurePreserving_add_right volume (n:ℝ)).setLIntegral_comp_preimage measurableSet_Ioc hg
  have hc (x : ℝ) : ∑' n : ℤ, G (x+n)=ENNReal.ofReal C := by
    rw [←(h x).tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun n => hpos _) (h x).summable]
  have hgint : (∫⁻ x, G x)=ENNReal.ofReal C := by
    calc _ = ∫⁻ x in ⋃ n : ℤ, Ioc ((0:ℝ)+n) (0+n+1), G x := by rw [iUnion_Ioc_add_intCast,Measure.restrict_univ]
         _ = ∑' n : ℤ, ∫⁻ x in Ioc ((0:ℝ)+n) (0+n+1), G x :=
           lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_intCast (0:ℝ)) _
         _ = ∫⁻ x in Ioc (0:ℝ) 1, ∑' n : ℤ, G (x+n) := by
           rw [lintegral_tsum (f := fun (n : ℤ) (x : ℝ) => G (x+n)) (fun n : ℤ => (hg.comp (measurable_id.add_const (n:ℝ))).aemeasurable)]
           exact tsum_congr (fun n => (shift n).symm)
         _ = _ := by simp [hc]
  have hi : Integrable F := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    change (∫⁻ x, ‖F x‖ₑ)<⊤
    simp_rw [Real.enorm_eq_ofReal (hpos _)]
    exact hgint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpos) hf.aestronglyMeasurable,hgint]
  exact ENNReal.toReal_ofReal ((h 0).nonneg (fun n => hpos _))

private theorem amplitude_measurable (a b : ℝ) (f : ℝ → ℂ) (hf : Measurable f) :
    Measurable (intervalAmplitude a b f) := by
  have hm : Measurable (fun z : ℝ × ℝ => f z.2 * UV.openingFourierWave z.1 z.2) := by
    unfold UV.openingFourierWave
    exact (hf.comp measurable_snd).mul (by fun_prop)
  unfold intervalAmplitude intervalIntegral
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.sub hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Finite-slab real-line Parseval with the manuscript's angular frequency
normalization, for every bounded measurable weight. -/
theorem interval_parseval {a b : ℝ} (hab : a<b) (f : ℝ → ℂ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ s, ‖f s‖≤M) :
    Integrable (fun ν => ‖intervalAmplitude a b f ν‖^2) ∧
    (∫ ν, ‖intervalAmplitude a b f ν‖^2)=2*π*(∫ t in Ioc a b, ‖f t‖^2) := by
  let T := b-a
  have hT : 0<T := sub_pos.mpr hab
  have hb : a+T=b := by dsimp [T]; ring
  let D := 2*π/T
  have hD : 0<D := by dsimp [D]; positivity
  let G := fun ν => ‖intervalAmplitude a b f ν‖^2
  let F := fun x : ℝ => G (-D*x)
  have hg : Measurable G := (amplitude_measurable _ _ _ hf).norm.pow_const 2
  obtain ⟨hi,he⟩ := grid_integral F (hg.comp (measurable_const.mul measurable_id)) (fun x => sq_nonneg _)
    (T*(∫ t in Ioc a b, ‖f t‖^2)) (fun x => by simpa only [hb] using amplitude_grid a T x hT f hf M hM)
  refine ⟨(integrable_comp_mul_left_iff G (neg_ne_zero.mpr hD.ne')).mp hi,?_⟩
  change (∫ x,G (-D*x))=_ at he
  rw [Measure.integral_comp_mul_left,inv_neg,abs_neg,abs_of_pos (inv_pos.mpr hD),smul_eq_mul] at he
  calc _ = D*(D⁻¹*(∫ ν,G ν)) := by field_simp; rfl
       _ = _ := by rw [he,←mul_assoc]; congr 1; dsimp [D]; field_simp

/-- The two possible orientations and a zero-duration segment. -/
theorem directed_interval_parseval (a b : ℝ) (f : ℝ → ℂ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ s, ‖f s‖≤M) :
    Integrable (fun ν => ‖intervalAmplitude a b f ν‖^2) ∧
    (∫ ν, ‖intervalAmplitude a b f ν‖^2)=2*π*(∫ t in uIoc a b, ‖f t‖^2) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simpa [uIoc_of_le h.le] using interval_parseval h f hf M hM
  · simp [intervalAmplitude]
  · have rev (ν) : ‖intervalAmplitude a b f ν‖=‖intervalAmplitude b a f ν‖ := by
      unfold intervalAmplitude
      rw [intervalIntegral.integral_symm]
      exact norm_neg _
    simp only [rev,uIoc_of_ge h.le]
    exact interval_parseval h f hf M hM

open UV.SectorPlane

def scalarEnd (r : ℝ → ℝ) (a b ν : ℝ) (p : Spatial) : ℂ :=
  intervalAmplitude a b (fun t => (exp (-(r t)*‖p‖) : ℂ)) ν

private theorem scalar_end_square (r : ℝ → ℝ) (hr : Measurable r) (hp : ∀ t, 0≤r t)
    (a b : ℝ) (p : Spatial) :
    Integrable (fun ν => ‖scalarEnd r a b ν p‖^2) ∧
    (∫ ν, ‖scalarEnd r a b ν p‖^2)=2*π*(∫ t in uIoc a b, exp (-2*r t*‖p‖)) := by
  let f := fun t => (exp (-(r t)*‖p‖) : ℂ)
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp
    (continuous_exp.measurable.comp (hr.neg.mul_const _))
  have hn (t) : ‖f t‖=exp (-(r t)*‖p‖) := by simp only [f,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  have hM (t) : ‖f t‖≤1 := by rw [hn,exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp _)) (norm_nonneg p)
  obtain ⟨h1,h2⟩ := directed_interval_parseval a b f hf 1 hM
  refine ⟨h1,h2.trans ?_⟩
  simp only [hn,← Real.exp_nat_mul]
  congr 1
  apply integral_congr_ae; filter_upwards with t
  congr 1; ring

/-- Absolute scalar end pairing before any hop-time integral. Both
directed intervals may coincide and the radial trajectory need only be
measurable. The spatial momentum stays on the selected plane. -/
theorem coulomb_interval_pair (r : ℝ → ℝ) (hr : Measurable r) (hp : ∀ t, 0≤r t)
    (a b c d : ℝ) (p : Spatial) :
    let K := fun ν => ‖scalarEnd r a b ν p * scalarEnd r c d (-ν) (-p)‖
    Integrable K ∧ (∫ ν, K ν) ≤ π*((∫ t in uIoc a b, exp (-2*r t*‖p‖))+
      (∫ t in uIoc c d, exp (-2*r t*‖p‖))) := by
  intro K
  let A := fun ν => scalarEnd r a b ν p
  let B := fun ν => scalarEnd r c d (-ν) (-p)
  have hm (a b : ℝ) (p : Spatial) : Measurable (fun ν => scalarEnd r a b ν p) :=
    amplitude_measurable _ _ _ (Complex.continuous_ofReal.measurable.comp
      (continuous_exp.measurable.comp (hr.neg.mul_const _)))
  obtain ⟨hA,eA⟩ := scalar_end_square r hr hp a b p
  obtain ⟨hB,eB⟩ := scalar_end_square r hr hp c d (-p)
  have hi : Integrable (fun ν => (1/2:ℝ)*(‖A ν‖^2+‖B ν‖^2)) := (hA.add hB.comp_neg).const_mul _
  have hle (ν : ℝ) : K ν≤(1/2:ℝ)*(‖A ν‖^2+‖B ν‖^2) := by
    change ‖A ν*B ν‖≤_
    rw [norm_mul]; nlinarith [sq_nonneg (‖A ν‖-‖B ν‖)]
  have hK : Integrable K := hi.mono' ((hm a b p).mul ((hm c d (-p)).comp measurable_neg)).norm.aestronglyMeasurable
    (ae_of_all _ fun ν => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle ν)
  refine ⟨hK,(integral_mono hK hi hle).trans_eq ?_⟩
  rw [integral_const_mul,integral_add hA hB.comp_neg]
  have eB' := integral_neg_eq_self (fun ν => ‖scalarEnd r c d ν (-p)‖^2) volume
  rw [eB',eA,eB,norm_neg]
  ring

end UV.MovingChargedDepth
