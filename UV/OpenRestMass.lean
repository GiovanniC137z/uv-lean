import UV.OpenRadiativeEndpoint
import UV.ContinueThinCurrentSmearing
import UV.ContinueTwoBandResolvent

/-! The neighboring virtual-photon rest-mass integral at the same charged rest
pole. The real variable t is the Euclidean component on the fixed carrier. -/

noncomputable section
open UV.SectorPlane Real Set MeasureTheory Filter
open scoped Topology
namespace UV.OpenRestMass

def virtuality (q : ℝ × Spatial) := q.1^2+‖q.2‖^2

def massKernel (m : ℝ) (f : ℝ → ℝ) (q : ℝ × Spatial) :=
  let X := virtuality q
  2*m*f X^2*(X+2*q.1^2)/(X*(X^2+4*m^2*q.1^2))

/-- The real part on the Euclidean boundary is precisely the even Dirac
rest numerator including the charged denominator. -/
theorem euclidean_even_part (m : ℝ) (f : ℝ → ℝ) (q : ℝ × Spatial) :
    let X := virtuality q
    Complex.re ((f X^2/X:ℝ) * (2*((m:ℂ)+Complex.I*q.1)/((X:ℂ)+2*Complex.I*m*q.1))) =
      massKernel m f q := by
  intro X
  rw [Complex.re_ofReal_mul,Complex.div_re]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    massKernel,X,div_eq_mul_inv]
  ring

private def majorant (m : ℝ) (q : ℝ × Spatial) :=
  ((1+‖q.2‖)^2)⁻¹*(‖q.2‖^4+(2*m*q.1)^2)⁻¹

private theorem frequencyIntegral {m r : ℝ} (hm : 0<m) (hr : 0<r) :
    let F (t : ℝ) := (r^4+(2*m*t)^2)⁻¹
    Integrable F ∧ (∫ t, F t)=π/(2*m*r^2) := by
  intro F
  let a := r^2/(2*m)
  have ha : 0<a := by dsimp [a]; positivity
  let c := ((2*m)^2)⁻¹
  have eq : F = fun t : ℝ => c*(twoBandFrequencyBound a t)^2 := by
    funext t
    rw [twoBand_frequency_bound_sq]
    dsimp [F,c,a]
    field_simp
    ring
  rw [eq,integral_const_mul,(twoBand_frequency_integral ha).2]
  refine ⟨(twoBand_frequency_integral ha).1.const_mul _, ?_⟩
  dsimp [c,a]
  field_simp

private theorem majorant_integrable {m : ℝ} (hm : 0<m) : Integrable (majorant m) := by
  have hmbl : Measurable (majorant m) := by unfold majorant; fun_prop
  have point : ∀ᵐ k : Spatial ∂volume, k≠0 := by simp [ae_iff]
  have radial : Integrable (fun k : Spatial => π/(2*m) * (((1+‖k‖)^2)⁻¹/‖k‖^2)) := by
    apply Integrable.const_mul
    apply (integrable_fun_norm_addHaar (volume : Measure Spatial) (f := fun r : ℝ => ((1+r)^2)⁻¹/r^2)).mpr
    apply (integrable_inv_one_add_sq.integrableOn).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with r hr
    change ‖r^(Module.finrank ℝ Spatial-1)*(((1+r)^2)⁻¹/r^2)‖ ≤ (1+r^2)⁻¹
    rw [finrank_euclideanSpace_fin]
    norm_num only [Nat.reduceSub]
    rw [show r^2*(((1+r)^2)⁻¹/r^2) = ((1+r)^2)⁻¹ by field_simp [show r≠0 from hr.ne']]
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by nlinarith [show 0<r from hr])
  apply (integrable_prod_iff' hmbl.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [point] with k hk
    exact (frequencyIntegral hm (norm_pos_iff.mpr hk)).1.const_mul (((1+‖k‖)^2)⁻¹)
  · apply radial.congr
    filter_upwards [point] with k hk
    have hpos (t) : 0 ≤ majorant m (t,k) := by unfold majorant; positivity
    simp_rw [Real.norm_of_nonneg (hpos _)]
    dsimp only [majorant]
    rw [integral_const_mul,(frequencyIntegral hm (norm_pos_iff.mpr hk)).2]
    ring

/-- A measurable virtual multiplier with this pointwise radial decay
controls the soft rest denominator as well as the hard loop. -/
theorem mass_kernel_integrable {m : ℝ} (hm : 0<m) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (h : ∀ q : ℝ × Spatial, |f (virtuality q)| ≤ C/(1+‖q.2‖)) :
    Integrable (massKernel m f) := by
  have meas : Measurable (massKernel m f) := by unfold massKernel virtuality; fun_prop
  apply ((majorant_integrable hm).const_mul (6*m*C^2)).mono' meas.aestronglyMeasurable
  have point : ∀ᵐ k : Spatial ∂volume, k≠0 := by simp [ae_iff]
  have hne : ∀ᵐ q : ℝ × Spatial ∂volume, q.2≠0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae point
  filter_upwards [hne] with q hk
  let X := virtuality q
  have hx : 0≤X := by dsimp [X,virtuality]; positivity
  have hq := h q
  have z2 : q.1^2 ≤ X := le_add_of_nonneg_right (sq_nonneg _)
  have k2 : ‖q.2‖^2 ≤ X := le_add_of_nonneg_left (sq_nonneg _)
  have posX : 0<X := by dsimp [X,virtuality]; positivity
  have hden : 0 < ‖q.2‖^4+(2*m*q.1)^2 := by positivity
  have hden' : 0 < X^2+4*m^2*q.1^2 := by positivity
  have f2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs] at f2
  have H : (X+2*q.1^2)/X ≤ 3 := (div_le_iff₀ posX).mpr (by linarith only [z2])
  have D : (X^2+4*m^2*q.1^2)⁻¹ ≤ (‖q.2‖^4+(2*m*q.1)^2)⁻¹ :=
    inv_anti₀ hden (by nlinarith [pow_le_pow_left₀ (sq_nonneg _) k2 2])
  have hn : 0≤massKernel m f q := by unfold massKernel; dsimp [virtuality]; positivity
  rw [Real.norm_of_nonneg hn]
  calc
    _ = (2*m) * ((f X)^2*((X+2*q.1^2)/X)) * (X^2+4*m^2*q.1^2)⁻¹ := by
      change 2*m*(f X)^2*(X+2*q.1^2)/(X*(X^2+4*m^2*q.1^2)) = _
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (2*m)*((C/(1+‖q.2‖))^2*3)*(‖q.2‖^4+(2*m*q.1)^2)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul f2 H (by positivity) (by positivity)) (by positivity))
        D (by positivity) (by positivity)
    _ = _ := by dsimp [majorant]; rw [div_pow]; ring

/-- Ball transform on the virtual ray. The direct connection uses X and the
second connection uses X(1+X/(4m²)). -/
def shellProfile {ι : Type*} [Fintype ι] (u : UnitVector (WilsonBallSpace ι)) (L : ℝ)
    (Y : ℝ → ℝ) (X : ℝ) := (normalShellCharacteristic ((L*sqrt (Y X)) • u.val)).re

theorem ball_profile_mass_integrable {ι : Type*} [Fintype ι] (hn : 3 ≤ Fintype.card ι)
    (u : UnitVector (WilsonBallSpace ι)) {L m : ℝ} (hL : 0<L) (hm : 0<m)
    (Y : ℝ → ℝ) (hY : Measurable Y) (hl : ∀ x : ℝ, 0≤x → x≤Y x) :
    Integrable (massKernel m (shellProfile u L Y)) := by
  obtain ⟨C,hC,bound⟩ := normal_shell_characteristic_decay ι hn
  let a := min 1 L
  have ha : 0<a := lt_min zero_lt_one hL
  apply mass_kernel_integrable hm (C := C/a)
  · unfold shellProfile
    apply Complex.continuous_re.measurable.comp
    apply normal_shell_characteristic_continuous.measurable.comp
    fun_prop
  · intro q
    let X := virtuality q
    have hx : 0≤X := by dsimp [X,virtuality]; positivity
    have hsp : ‖q.2‖ ≤ sqrt (Y X) := (le_sqrt (norm_nonneg _) (hx.trans (hl X hx))).2
      ((le_add_of_nonneg_left (sq_nonneg q.1)).trans (hl X hx))
    have z := (Complex.abs_re_le_norm _).trans (bound ((L*sqrt (Y X)) • u.val))
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤L*sqrt (Y X)),u.property,mul_one] at z
    have h1 : a ≤ 1 := min_le_left ..
    have haL : a ≤ L := min_le_right ..
    have hbase : a*(1+‖q.2‖) ≤ (1+L*sqrt (Y X))^2 := by
      have mono := mul_le_mul haL hsp (norm_nonneg _) hL.le
      nlinarith [sq_nonneg (L*sqrt (Y X)),mul_nonneg hL.le (sqrt_nonneg (Y X))]
    exact z.trans ((div_le_div_of_nonneg_left hC.le (mul_pos ha (by positivity)) hbase).trans_eq (by rw [div_div]))

theorem two_virtual_rest_integrals {ι : Type*} [Fintype ι] (hn : 3 ≤ Fintype.card ι)
    (u : UnitVector (WilsonBallSpace ι)) {L m : ℝ} (hL : 0<L) (hm : 0<m) :
    Integrable (massKernel m (shellProfile u L id)) ∧
    Integrable (massKernel m (shellProfile u L (fun X => X*(1+X/(4*m^2))))) := by
  refine ⟨ball_profile_mass_integrable hn u hL hm id measurable_id (fun _ _ => le_rfl), ?_⟩
  apply ball_profile_mass_integrable hn u hL hm _ (by fun_prop)
  intro x hx
  exact le_mul_of_one_le_right hx (le_add_of_nonneg_right (div_nonneg hx (by positivity)))

private def gammaTrace (A : DiracMatrix) := ∑ i : Fin 4, euclideanGamma i*A*euclideanGamma i

private theorem gamma_square (i : Fin 4) : euclideanGamma i*euclideanGamma i=1 := by
  simpa [osAxis,diracSlash_single] using diracSlash_sq (osAxis i).val

private theorem gamma_trace_slash (w : DiracMomentum) : gammaTrace (diracSlash w)=-2 • diracSlash w := by
  have id (i : Fin 4) : euclideanGamma i * diracSlash w * euclideanGamma i =
      (2*(w i:ℂ)) • euclideanGamma i - diracSlash w := by
    have h := wilson_slash_anticommutator (osAxis i).val w
    simp [osAxis,diracSlash_single,EuclideanSpace.inner_single_left] at h
    have a := congrArg (fun Z : DiracMatrix => Z*euclideanGamma i) h
    simp only [add_mul,mul_assoc (diracSlash w),gamma_square,mul_one,smul_mul_assoc,one_mul] at a
    exact eq_sub_of_add_eq a
  unfold gammaTrace
  simp_rw [id, mul_smul, Finset.sum_sub_distrib, ←Finset.smul_sum]
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin]
  change (2:ℂ) • diracSlash w - (4:ℕ) • diracSlash w = _
  module

/-- Euclidean numerator at p₄=im in the fixed positive rest block. -/
def restNumerator (m : ℝ) (q : DiracMomentum) : DiracMatrix :=
  (m:ℂ) • (1:DiracMatrix) + (m:ℂ) • diracSlash FurtherOptical.massAxis - Complex.I • diracSlash q

/-- Both contractions of the same charged numerator. Dividing the second by
X times the charged denominator leaves the pure imaginary longitudinal odd term. -/
theorem rest_dirac_contractions {m : ℝ} (hm : 0<m) (w : DiracMomentum) :
    let P := seaEnergyBand true m 0
    let Q := diracSlash w
    let t : ℂ := w 0
    let X : ℂ := ‖w‖^2
    P * (∑ i : Fin 4, euclideanGamma i * restNumerator m w * euclideanGamma i) * P =
      (2*((m:ℂ)+Complex.I*t)) • P ∧
    P*Q*restNumerator m w*Q*P=((-Complex.I*t)*(X+2*Complex.I*(m:ℂ)*t)) • P := by
  intro P Q t X
  let J := diracSlash FurtherOptical.massAxis
  have pj : P=(1/2:ℂ) • (1+J) := by
    change 1-FurtherOptical.projector (FurtherOptical.coefficients m 0 0) = _
    rw [FurtherOptical.coefficients_zero hm,FurtherOptical.projector]
    module
  have js : J*J=1 := by simp [J,diracSlash_sq,FurtherOptical.massAxis]
  have jp : J*P=P := by rw [pj,mul_smul_comm,mul_add,mul_one,js,add_comm J]
  have pJ : P*J=P := by rw [pj,smul_mul_assoc,add_mul,one_mul,js,add_comm J]
  have pp : P*P=P := by
    conv_lhs => rhs; rw [pj]
    rw [mul_smul_comm (1/2:ℂ) P (1+J),mul_add,mul_one,pJ]
    module
  have qq : Q*Q=X • 1 := by simpa [Q,X] using diracSlash_sq w
  have jq : J*Q+Q*J=(2*t) • 1 := by
    simpa [J,Q,t,FurtherOptical.massAxis,EuclideanSpace.inner_single_left] using
      wilson_slash_anticommutator FurtherOptical.massAxis w
  have pq : P*Q*P=t • P := by
    have h : P*Q*P+P*Q*P=(2*t) • P := calc
      _ = (P*J)*Q*P + (P*Q)*(J*P) := by rw [pJ,jp]
      _ = P*(J*Q+Q*J)*P := by noncomm_ring
      _ = _ := by rw [jq,mul_smul_comm (2*t) P (1:DiracMatrix),mul_one,smul_mul_assoc (2*t) P P,pp]
    linear_combination (norm := module) (1/2:ℂ) • h
  have hc : gammaTrace (restNumerator m w) = (4*(m:ℂ)) • 1 - (2*(m:ℂ)) • J + (2*Complex.I) • Q := by
    have sJ := gamma_trace_slash FurtherOptical.massAxis
    have sQ := gamma_trace_slash w
    unfold gammaTrace at sJ sQ ⊢
    simp only [restNumerator,mul_sub,mul_add,sub_mul,add_mul,smul_mul_assoc,mul_smul_comm,
      mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.smul_sum,gamma_square,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,sJ,sQ]
    dsimp only [J,Q]
    module
  constructor
  · change P*gammaTrace (restNumerator m w)*P=_
    rw [hc]
    simp only [mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,pJ,pp,pq]
    module
  · have qjq : Q*J*Q = (2*t) • Q-X • J := by
      have h := congrArg (fun Z : DiracMatrix => Z*Q) jq
      simp only [add_mul,mul_assoc J,qq,mul_smul_comm,mul_one,smul_mul_assoc,one_mul] at h
      exact eq_sub_of_add_eq' h
    have mid : Q*restNumerator m w*Q =
        ((m:ℂ)*X) • (1:DiracMatrix) + (m:ℂ) • ((2*t) • Q-X • J) - (Complex.I*X) • Q := by
      change Q*((m:ℂ) • 1 + (m:ℂ) • J - Complex.I • Q)*Q=_
      simp only [mul_sub,mul_add,sub_mul,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,qjq,qq,one_mul,smul_smul]
    have sc : (-Complex.I*t)*(X+2*Complex.I*(m:ℂ)*t) =
        2*(m:ℂ)*t^2 - Complex.I*X*t := by linear_combination -(2*(m:ℂ)*t^2)*Complex.I_sq
    rw [sc]
    rw [show P*Q*restNumerator m w*Q*P=P*(Q*restNumerator m w*Q)*P by simp only [mul_assoc],mid]
    simp only [mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,pJ,pp,pq]
    module

/-- After subtracting the longitudinal current on the same four-component
spin space, the projected integrand has a scalar coefficient with exactly
the real part in the manuscript. The transverse virtual form factor appears
twice. -/
theorem transverse_rest_integrand {m : ℝ} (hm : 0<m) (f : ℝ → ℝ) (q : ℝ × Spatial)
    (hq : 0<virtuality q) :
    let w := thinSpatialPoint q.1 q.2
    let Q := diracSlash w
    let P := seaEnergyBand true m 0
    let X : ℂ := virtuality q
    let D := X+2*Complex.I*(m:ℂ)*q.1
    let N := restNumerator m w
    ∃ z : ℂ, z.re = massKernel m f q ∧
      (((f (virtuality q)^2:ℝ):ℂ)/(X*D)) •
        (P*(∑ i : Fin 4, euclideanGamma i*N*euclideanGamma i)*P -
          X⁻¹ • (P*Q*N*Q*P)) = z • P := by
  intro w Q P X D N
  have xne : X ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have dre : D.re = virtuality q := by simp [D,X]
  have dne : D≠0 := fun hh => hq.ne' (by simpa only [hh,Complex.zero_re] using dre.symm)
  have t0 : w 0=q.1 := rfl
  have xs : ((‖w‖:ℝ):ℂ)^2 = X := by
    rw [←Complex.ofReal_pow,thinSpatialPoint_norm_sq]; rfl
  obtain ⟨hdelta,hlong⟩ := rest_dirac_contractions hm w
  rw [t0] at hdelta hlong
  rw [xs] at hlong
  let phase := ((f (virtuality q)^2/(virtuality q):ℝ):ℂ)
  let z := phase * (2*((m:ℂ)+Complex.I*q.1)/D) + phase*(Complex.I*q.1/X)
  refine ⟨z, ?_, ?_⟩
  · have odd : (phase*(Complex.I*q.1/X)).re=0 := by
      dsimp [phase,X]; simp [Complex.div_re,Complex.div_im,Complex.mul_re]
    change (phase*(2*((m:ℂ)+Complex.I*q.1)/D)+phase*(Complex.I*q.1/X)).re=_
    rw [Complex.add_re,odd,add_zero]
    exact euclidean_even_part m f q
  · change (((f (virtuality q)^2:ℝ):ℂ)/(X*D)) •
        (P*(∑ i : Fin 4, euclideanGamma i*restNumerator m w*euclideanGamma i)*P -
          X⁻¹ • (P*diracSlash w*restNumerator m w*diracSlash w*P)) = z • P
    rw [hdelta,hlong,smul_smul,←sub_smul,smul_smul]
    congr 1
    dsimp only [z,phase,D]
    push_cast
    change _ = ((f (virtuality q):ℂ)^2/X)*(2*((m:ℂ)+Complex.I*q.1)/(X+2*Complex.I*m*q.1))+
      ((f (virtuality q):ℂ)^2/X)*(Complex.I*q.1/X)
    change X+2*Complex.I*m*q.1 ≠ 0 at dne
    field_simp [xne,dne]
    ring

/-- On the null photon shell both proposed transverse multipliers are exactly one. -/
theorem real_photon_mark {ι : Type*} [Fintype ι] (u : UnitVector (WilsonBallSpace ι))
    (L : ℝ) {Y : ℝ → ℝ} (h : Y 0=0) : shellProfile u L Y 0=1 := by
  simp [shellProfile,h,normalShellCharacteristic]

end UV.OpenRestMass
