import UV.ThermalPairCARTraceFourier
import UV.ThermalPairCARTraceOrdered
import Mathlib.Analysis.Fourier.AddCircle

/-! Exact coupled Fourier identity for two sharp charged lines. The
half-integer twist is included before using the periodic Hilbert basis. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open Real MeasureTheory Set AddCircle UV.SectorPlane
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal NNReal

private def kernel (β d m : ℝ) (i : PairFermionMode) (τ : ℝ) : ℂ :=
  ((exp (-τ*energy d m i)/(1+exp (-β*energy d m i)):ℝ):ℂ)

private theorem kernel_eq {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (i : PairFermionMode) {τ : ℝ} (hτ : τ∈Icc 0 β) :
    kernel β d m i τ=forwardTime β d m i i τ := by
  have ht : 0≤τ ∧ τ≤β := hτ
  rw [forwardTime,dif_pos ht,(ordered_rows hβ hd hm hτ.1 hτ.2 i i).1]
  simp only [kernel,if_true,one_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one]

private def twistedCoefficient (β : ℝ) (q : ℤ) : ℝ :=
  Graph.fermionFrequency (2*π/β) q

private def twistedFunction (β d m : ℝ) (q : ℤ) (i : PairFermionMode) (τ : ℝ) : ℂ :=
  Complex.exp (Complex.I*(twistedCoefficient β q:ℂ)*(τ:ℂ))*kernel β d m i τ

private def twistedCircle (β d m : ℝ) [Fact (0<β)] (q : ℤ) (i : PairFermionMode) :
    AddCircle β → ℂ := AddCircle.liftIoc β 0 (twistedFunction β d m q i)

private theorem twisted_control {β : ℝ} [hβ : Fact (0<β)] (d m : ℝ) (q : ℤ) (i : PairFermionMode) :
    Measurable (twistedCircle β d m q i) ∧ ∀ z, ‖twistedCircle β d m q i z‖ ≤ 1 := by
  let e := AddCircle.measurableEquivIoc β (0:ℝ)
  have real : Continuous (twistedFunction β d m q i) := by unfold twistedFunction kernel; fun_prop
  have meas : Measurable (twistedCircle β d m q i) :=
    real.measurable.comp (measurable_subtype_coe.comp e.measurable)
  refine ⟨meas,?_⟩
  intro z
  let τ := (e z).val
  have hτ : 0≤τ := (e z).property.1.le
  have hE : 0≤energy d m i := sqrt_nonneg _
  change ‖Complex.exp (Complex.I*(twistedCoefficient β q:ℂ)*(τ:ℂ))*kernel β d m i τ‖≤1
  rw [norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,
    mul_zero,sub_zero,exp_zero,one_mul,kernel,Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity)]
  apply (div_le_one (by positivity)).mpr
  exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hE)).trans
    (le_add_of_nonneg_right (exp_pos _).le)

private theorem twisted_memLp {β : ℝ} [Fact (0<β)] (d m : ℝ) (q : ℤ) (i : PairFermionMode) :
    MemLp (twistedCircle β d m q i) 2 (haarAddCircle (T:=β)) :=
  MemLp.of_bound (twisted_control d m q i).1.aestronglyMeasurable 1
    (.of_forall (twisted_control d m q i).2)

private theorem twisted_circle_coe {β : ℝ} [Fact (0<β)] (d m : ℝ) (q : ℤ)
    (i : PairFermionMode) {τ : ℝ} (hτ : τ∈Ioc 0 β) :
    twistedCircle β d m q i (τ:AddCircle β)=twistedFunction β d m q i τ := by
  unfold twistedCircle
  rw [AddCircle.liftIoc_coe_apply]
  simpa only [zero_add] using hτ

private theorem twisted_fourier {β d m : ℝ} [hβ : Fact (0<β)] (hd : 0<d) (hm : 0<m)
    (q n : ℤ) (i : PairFermionMode) :
    fourierCoeff (twistedCircle β d m q i) n =
      (β:ℂ)⁻¹ * hoppingInterval (energy d m i) (twistedCoefficient β (q-n)) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (0:ℝ),zero_add,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,one_div]
  congr 1
  have e := forward_fourier hβ.out hd hm i i (q-n)
  simp only [if_true,one_mul] at e
  dsimp only [twistedCoefficient]
  rw [←e]
  simp_rw [intervalIntegral.integral_of_le hβ.out.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro τ hτ
  dsimp only
  rw [twisted_circle_coe d m q i hτ,fourier_coe_apply,smul_eq_mul,twistedFunction,
    kernel_eq hβ.out hd hm i ⟨hτ.1.le,hτ.2⟩,←mul_assoc,←Complex.exp_add]
  congr 2
  unfold twistedCoefficient Graph.fermionFrequency
  push_cast
  ring

/-- The Fourier coefficient of the actual two charged forward kernels
at a signed bosonic frequency is the absolutely convergent product of
the two half-odd-integer Fourier sequences. -/
theorem forward_pair_fourier {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (i j : PairFermionMode) (q : ℤ) :
    let ν := 2*π/β*(q:ℝ)
    let C := fun n : ℤ =>
      conj (((β:ℂ)⁻¹)*hoppingInterval (energy d m i) (Graph.fermionFrequency (2*π/β) (-n))) *
      (((β:ℂ)⁻¹)*hoppingInterval (energy d m j) (Graph.fermionFrequency (2*π/β) (q-n)))
    Summable (fun n => ‖C n‖) ∧
      (β:ℂ)⁻¹*(∫ τ in (0:ℝ)..β, Complex.exp (Complex.I*(ν:ℂ)*(τ:ℂ))*
        (forwardTime β d m i i τ*forwardTime β d m j j τ))=∑' n,C n := by
  intro ν C
  letI : Fact (0<β) := ⟨hβ⟩
  let F := twistedCircle β d m 0 i
  let G := twistedCircle β d m q j
  let f := (twisted_memLp d m 0 i).toLp F
  let g := (twisted_memLp d m q j).toLp G
  have ef : (f : AddCircle β → ℂ)=ᵐ[haarAddCircle] F := (twisted_memLp d m 0 i).coeFn_toLp
  have eg : (g : AddCircle β → ℂ)=ᵐ[haarAddCircle] G := (twisted_memLp d m q j).coeFn_toLp
  have coef_f (n : ℤ) : fourierBasis.repr f n =
      ((β:ℂ)⁻¹)*hoppingInterval (energy d m i) (twistedCoefficient β (-n)) := by
    rw [fourierBasis_repr,fourierCoeff]
    rw [integral_congr_ae (ef.mono (fun _ e => by rw [e]))]
    change fourierCoeff F n=_
    rw [twisted_fourier hd hm,zero_sub]
  have coef_g (n : ℤ) : fourierBasis.repr g n =
      ((β:ℂ)⁻¹)*hoppingInterval (energy d m j) (twistedCoefficient β (q-n)) := by
    rw [fourierBasis_repr,fourierCoeff]
    rw [integral_congr_ae (eg.mono (fun _ e => by rw [e]))]
    exact twisted_fourier hd hm q n j
  have rows (n : ℤ) : inner ℂ (fourierBasis.repr f n) (fourierBasis.repr g n)=C n := by
    rw [coef_f,coef_g]
    simp only [RCLike.inner_apply,C,twistedCoefficient,mul_comm]
  have h := lp.summable_inner (𝕜:=ℂ) (fourierBasis.repr f) (fourierBasis.repr g)
  refine ⟨?_,?_⟩
  · simpa only [rows] using h.norm
  · have p := lp.inner_eq_tsum (𝕜:=ℂ) (fourierBasis.repr f) (fourierBasis.repr g)
    rw [LinearIsometryEquiv.inner_map_map] at p
    simp only [rows] at p
    rw [←p,MeasureTheory.L2.inner_def]
    have eq : (∫ t : AddCircle β, inner ℂ (f t) (g t) ∂haarAddCircle) =
        fourierCoeff (fun t => conj (F t)*G t) 0 := by
      unfold fourierCoeff
      apply integral_congr_ae
      filter_upwards [ef,eg] with t a b
      simp [a,b,RCLike.inner_apply,mul_comm]
    rw [eq,fourierCoeff_eq_intervalIntegral _ _ (0:ℝ),zero_add,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_one,one_div]
    congr 1
    simp_rw [intervalIntegral.integral_of_le hβ.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro τ ht
    dsimp only [F,G]
    rw [twisted_circle_coe d m 0 i ht,twisted_circle_coe d m q j ht]
    simp only [neg_zero,fourier_zero,one_smul,twistedFunction,map_mul,
      ←Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I,kernel_eq hβ hd hm i ⟨ht.1.le,ht.2⟩,
      kernel_eq hβ hd hm j ⟨ht.1.le,ht.2⟩]
    have real : conj (forwardTime β d m i i τ)=forwardTime β d m i i τ := by
      rw [←kernel_eq hβ hd hm i ⟨ht.1.le,ht.2⟩]
      exact Complex.conj_ofReal _
    rw [real]
    have phase : Complex.exp (-Complex.I*(twistedCoefficient β 0:ℂ)*(τ:ℂ))*
        Complex.exp (Complex.I*(twistedCoefficient β q:ℂ)*(τ:ℂ)) =
        Complex.exp (Complex.I*(ν:ℂ)*(τ:ℂ)) := by
      rw [←Complex.exp_add]
      congr 1
      dsimp only [twistedCoefficient,Graph.fermionFrequency,ν]
      push_cast
      ring
    rw [←phase]
    ring


/-- The positive-time two-species pair is a trace of the sharp physical
CAR current rows. Distinct mode labels force the two cross-time
contractions, with the adjoint reversing the two fermion slots. -/
theorem forward_pair_trace {β d m τ : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (hτ : 0≤τ) (ht : τ≤β) (i j : PairFermionMode) (hij : i≠j) :
    splitTrace hτ ht d m (mode false j*mode false i) (mode true i*mode true j)=
      forwardTime β d m i i τ*forwardTime β d m j j τ := by
  let w : List Timed := [((false,j),0),((false,i),⟨τ,hτ⟩),((true,i),0),((true,j),0)]
  have hz : freeHeat (s := 0) le_rfl d m=1 := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext z
    simp [boltzmann]
  have dur : (duration w:ℝ)=τ := by simp [w,duration]
  have time : (duration w:ℝ)≤β := dur.trans_le ht
  have lead : freeHeat (sub_nonneg.mpr time) d m = freeHeat (sub_nonneg.mpr ht) d m := by
    congr 1
    rw [dur]
  have A : operatorWord d m w=(mode false j*mode false i)*freeHeat hτ d m*(mode true i*mode true j) := by
    simp only [operatorWord,w,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      operator,hz,mul_one,mul_assoc]
  have wtrace := ordered_word_wick hβ hd hm w time
  rw [lead,A,←mul_assoc] at wtrace
  change splitTrace hτ ht d m (mode false j*mode false i) (mode true i*mode true j)=_ at wtrace
  rw [wtrace,←kernel_eq hβ hd hm i ⟨hτ,ht⟩,←kernel_eq hβ hd hm j ⟨hτ,ht⟩]
  simp [w,phases,heatPhase,duration,wickValue,partnerSum,delta,rotation,kernel,hij,Ne.symm hij,
    -Complex.ofReal_exp]
  ring


/-- With both endpoint heat factors on each line, the Fourier coefficient
of the sharp two-species pair trace is the convergent charged-line sum
at the same signed integer transfer. -/
theorem smeared_pair_trace_fourier {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (i j : PairFermionMode) (different : i≠j) (q : ℤ) (u : ℝ) :
    let t := 2*π/β
    let W : ℂ := (Graph.heat d u i.2:ℂ)*(Graph.heat d u j.2:ℂ)
    let F := fun τ : ℝ => if h : 0≤τ ∧ τ≤β then
      splitTrace h.1 h.2 d m (mode false j*mode false i) (mode true i*mode true j) else 0
    let C := fun n : ℤ =>
      conj (((β:ℂ)⁻¹)*Graph.chargedLine t d u m (-n,i.2)) *
        (((β:ℂ)⁻¹)*Graph.chargedLine t d u m (q-n,j.2))
    Summable (fun n => ‖C n‖) ∧
      W*((β:ℂ)⁻¹*(∫ τ in (0:ℝ)..β,
        Complex.exp (Complex.I*((t*(q:ℝ):ℝ):ℂ)*(τ:ℂ))*F τ))=∑' n,C n := by
  intro t W F C
  let R (n : ℤ) :=
    conj (((β:ℂ)⁻¹)*hoppingInterval (energy d m i) (Graph.fermionFrequency t (-n))) *
      (((β:ℂ)⁻¹)*hoppingInterval (energy d m j) (Graph.fermionFrequency t (q-n)))
  have time (τ : ℝ) : F τ=forwardTime β d m i i τ*forwardTime β d m j j τ := by
    by_cases h : 0≤τ ∧ τ≤β
    · simp only [F,dif_pos h,forward_pair_trace hβ hd hm h.1 h.2 i j different]
    · simp [F,forwardTime,h]
  have line (a : PairFermionMode) (n : ℤ) :
      Graph.chargedLine t d u m (n,a.2)=(Graph.heat d u a.2:ℂ)*
        hoppingInterval (energy d m a) (Graph.fermionFrequency t n) := rfl
  have coeff (n : ℤ) : C n=W*R n := by
    simp only [C,R,W,line,map_mul,Complex.conj_ofReal]
    ring
  have e := forward_pair_fourier hβ hd hm i j q
  change (Summable (fun n => ‖R n‖)) ∧ _=∑' n,R n at e
  simp only [coeff,norm_mul,tsum_mul_left,time]
  exact ⟨e.1.mul_left _,congrArg (W*·) e.2⟩

/-- A full charged graph line on the normalized thermal circle. The half-odd
twist implements the signed external frequency shift before periodization. -/
def chargedCircle {β : ℝ} [Fact (0<β)] (d u m : ℝ) (q : ℤ) (i : PairFermionMode)
    (z : AddCircle β) : ℂ :=
  (Graph.heat d u i.2 : ℂ) * twistedCircle β d m q i z

theorem charged_circle_control {β : ℝ} [Fact (0<β)] (d u m : ℝ) (q : ℤ) (i : PairFermionMode) :
    Measurable (chargedCircle (β:=β) d u m q i) ∧
      ∀ z, ‖chargedCircle (β:=β) d u m q i z‖ ≤ ‖Graph.heat d u i.2‖ := by
  obtain ⟨hm,h⟩ := twisted_control (β:=β) d m q i
  refine ⟨measurable_const.mul hm,fun z => ?_⟩
  rw [chargedCircle,norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (h z)

theorem charged_circle_memLp {β : ℝ} [Fact (0<β)] (d u m : ℝ) (q : ℤ) (i : PairFermionMode) :
    MemLp (chargedCircle (β := β) d u m q i) 2 haarAddCircle :=
  (twisted_memLp d m q i).const_mul _

theorem charged_circle_trace {β d m : ℝ} [hb : Fact (0<β)] (hd : 0<d) (hm : 0<m) (u : ℝ)
    (q : ℤ) (i : PairFermionMode) {τ : ℝ} (hτ : τ ∈ Ioc 0 β) :
    chargedCircle (β := β) d u m q i (τ : AddCircle β) =
      (Graph.heat d u i.2 : ℂ) *
        (Complex.exp (Complex.I * (Graph.fermionFrequency (2*π/β) q : ℂ) * (τ : ℂ)) *
          forwardTime β d m i i τ) := by
  rw [chargedCircle,twisted_circle_coe _ _ _ _ hτ,twistedFunction,kernel_eq hb.out hd hm i ⟨hτ.1.le,hτ.2⟩]
  rfl

theorem charged_circle_fourier {β d m : ℝ} [Fact (0<β)] (hd : 0<d) (hm : 0<m) (u : ℝ)
    (q n : ℤ) (i : PairFermionMode) :
    fourierCoeff (chargedCircle (β := β) d u m q i) n =
      (β : ℂ)⁻¹ * Graph.chargedLine (2*π/β) d u m (q-n,i.2) := by
  unfold chargedCircle
  rw [fourierCoeff.const_mul,twisted_fourier hd hm]
  exact mul_left_comm _ _ _

end UV.ThermalPair.CARTrace
