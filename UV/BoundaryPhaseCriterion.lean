import UV.BoundaryPhaseReturn
import Mathlib.Analysis.Asymptotics.Lemmas

/-! The marked magnetic response of the actual relative-phase preparation.
A single estimate at a nonzero node decides both directions of the rate test. -/
noncomputable section
open Filter MeasureTheory Real Set UV.RevisionBoundary
open UV.VerifyVisitConnectedJet UV.ContinueVisitCutoffLimit
open scoped Topology SchwartzMap Asymptotics FourierTransform
namespace UV.BoundaryPhase
open private fourier_real_of_real_even from UV.RevisionBoundaryBands

/-- The two real position bands are the half-sum and half-difference of
the unphased plus and minus waves. The second band acquires the phase. -/
def phaseWave (m p : ℝ→ℂ) (θ x : ℝ) : ℂ :=
  (p x+m x)/2-Complex.exp ((θ:ℂ)*Complex.I)*((p x-m x)/2)

private theorem real_bands (m p : ℝ→ℂ) (hm : ∀ x,(m x).im=0) (hp : ∀ x,(p x).im=0)
    (θ x : ℝ) :
    ‖phaseWave m p θ x‖^2=(1-sin (θ/2)^2)*‖m x‖^2+sin (θ/2)^2*‖p x‖^2 := by
  have pure (z : ℂ) (h : z.im=0) : (z.re:ℂ)=z := Complex.ext rfl (by simp [h])
  let a := (p x).re
  let b := (m x).re
  have P : p x=(a:ℂ) := (pure _ (hp x)).symm
  have M : m x=(b:ℂ) := (pure _ (hm x)).symm
  simp only [phaseWave,P,M,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    ←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_ofNat,←Complex.ofReal_div,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  have H := sin_sq_add_cos_sq θ
  have cosθ : cos θ=1-2*sin (θ/2)^2 := by
    calc cos θ=cos (2*(θ/2)) := by congr 1; ring
         _=cos (θ/2)^2-sin (θ/2)^2 := cos_two_mul' _
         _=_ := by linarith only [sin_sq_add_cos_sq (θ/2)]
  linear_combination (a-b)^2/4*H - (a^2-b^2)/2 * cosθ

private theorem cutoff_mix (m p : 𝓢(ℝ,ℂ)) (hm : ∀ x,(m x).im=0) (hp : ∀ x,(p x).im=0)
    {T δ : ℝ} (hd : 0<δ) (hT : δ≤T) (θ : ℝ) :
    cutoffCost δ T (fun x => ‖phaseWave m p θ x‖^2) =
      cutoffCost δ T (fun x => ‖m x‖^2) +
      sin (θ/2)^2*(cutoffCost δ T (fun x => ‖p x‖^2)-cutoffCost δ T (fun x => ‖m x‖^2)) := by
  let v := sin (θ/2)^2
  have f (x) : ‖phaseWave m p θ x‖^2*visitCutoff δ T x =
      (1-v)*(‖m x‖^2*visitCutoff δ T x)+v*(‖p x‖^2*visitCutoff δ T x) := by
    rw [real_bands _ _ hm hp]; dsimp only [v]; ring
  simp only [cutoffCost,f]
  rw [integral_add ((born_cutoff_integrable m hd hT).const_mul (1-v)) ((born_cutoff_integrable p hd hT).const_mul v),
    integral_const_mul,integral_const_mul]
  dsimp only [v]; ring

/-- Equation g5I-rate. The cutoff response tends to the uncut nodal
response if and only if the squared phase leakage is little-o of √δ. -/
theorem phase_cutoff_iff (m p : 𝓢(ℝ,ℂ)) (hm : ∀ x,(m x).im=0) (hp : ∀ x,(p x).im=0)
    (hz : m 0=0) (hn : p 0≠0) {T : ℝ} (hT : 0<T) (θ : ℝ→ℝ) :
    Tendsto (fun δ => cutoffCost δ T (fun x => ‖phaseWave m p (θ δ) x‖^2)) (𝓝[>] (0:ℝ))
      (𝓝 (densityReturn T (bornDensity m)).toReal) ↔
      (fun δ => sin (θ δ/2)^2) =o[𝓝[>] (0:ℝ)] sqrt := by
  let M := fun δ => cutoffCost δ T (fun x => ‖m x‖^2)
  let P := fun δ => cutoffCost δ T (fun x => ‖p x‖^2)
  let C := (densityReturn T (bornDensity m)).toReal
  let S := fun δ => sin (θ δ/2)^2
  let Z := fun δ => sqrt δ*(P δ-M δ)
  let c := ‖p 0‖^2/sqrt π
  have cp : 0<c := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (sqrt_pos.mpr pi_pos)
  have hmL : Tendsto M (𝓝[>] (0:ℝ)) (𝓝 C) := nodal_cutoff_limit m hz hT
  have hsq : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_sqrt.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hP := born_cutoff_leading (p.continuous.norm.pow 2) (B:=(SchwartzMap.seminorm ℝ 0 0 p)^2)
    (fun x => ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (SchwartzMap.norm_le_seminorm ℝ p x) 2⟩) hT
  have hZ : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 c) := by
    convert hP.sub (hsq.mul hmL) using 1
    · funext δ; dsimp only [Z,M,P]; ring
    · rw [zero_mul,sub_zero]
  have hmix : (fun δ => cutoffCost δ T (fun x => ‖phaseWave m p (θ δ) x‖^2)) =ᶠ[𝓝[>] (0:ℝ)]
      fun δ => M δ + S δ/sqrt δ*Z δ := by
    filter_upwards [eventually_positive_visit_cutoff hT] with δ hd
    rw [cutoff_mix m p hm hp hd.1 hd.2]
    dsimp only [M,P,S,Z]; field_simp [(sqrt_pos.mpr hd.1).ne']
  rw [tendsto_congr' hmix,Asymptotics.isLittleO_iff_tendsto' (show ∀ᶠ δ in 𝓝[>] (0:ℝ),
    sqrt δ=0 → sin (θ δ/2)^2=0 from (eventually_positive_visit_cutoff hT).mono fun δ h e => ((sqrt_pos.mpr h.1).ne' e).elim)]
  constructor
  · intro H
    have h := (H.sub hmL).div hZ cp.ne'
    rw [sub_self,zero_div] at h
    apply h.congr'
    filter_upwards [hZ.eventually_ne cp.ne'] with δ hd
    change (M δ+S δ/sqrt δ*Z δ-M δ)/Z δ=S δ/sqrt δ
    rw [add_sub_cancel_left,mul_div_cancel_right₀ _ hd]
  · intro h
    simpa only [zero_mul,add_zero] using hmL.add (h.mul hZ)

/-- A Schwartz-space version of the same phase rotation, so that Fourier
transformation and the physical cutoff response act on a single wave. -/
def phaseSchwartz (m p : 𝓢(ℝ,ℂ)) (α : ℝ) : 𝓢(ℝ,ℂ) :=
  (2:ℂ)⁻¹ • (p+m) - (Complex.exp ((α:ℂ)*Complex.I)*(2:ℂ)⁻¹) • (p-m)

private theorem phase_value (m p : 𝓢(ℝ,ℂ)) (α x : ℝ) :
    phaseSchwartz m p α x=phaseWave m p α x := by
  simp only [phaseSchwartz,phaseWave,SchwartzMap.sub_apply,SchwartzMap.add_apply,
    SchwartzMap.smul_apply,smul_eq_mul]
  ring

/-- The disjoint-band construction realizes the criterion with normalized
waves. Every value of the phase gives exactly the same Fourier modulus at
every momentum; the cutoff cost still distinguishes phase trajectories. -/
theorem isospectral_phase_test {T : ℝ} (hT : 0<T) :
    ∃ m p : 𝓢(ℝ,ℂ), (∫ x : ℝ,‖m x‖^2)=1 ∧ (∫ x : ℝ,‖p x‖^2)=1 ∧ m 0=0 ∧ p 0≠0 ∧
      (∀ (α ξ : ℝ),‖𝓕 (phaseSchwartz m p α) ξ‖=‖𝓕 m ξ‖) ∧
      ∀ θ : ℝ→ℝ, (Tendsto (fun δ => cutoffCost δ T (fun x => ‖phaseSchwartz m p (θ δ) x‖^2))
        (𝓝[>] (0:ℝ)) (𝓝 (densityReturn T (bornDensity m)).toReal) ↔
        (fun δ => sin (θ δ/2)^2) =o[𝓝[>] (0:ℝ)] sqrt) := by
  obtain ⟨m,p,nm,np,em,ep,rm,rp,_,_,zm,zp,equal⟩ := normal_phase_bands
  refine ⟨m,p,nm,np,zm,zp,?_,?_⟩
  · intro α ξ
    let L := SchwartzMap.fourierTransformCLE ℂ (V:=ℝ) (E:=ℂ)
    have phase : L (phaseSchwartz m p α)=phaseSchwartz (L m) (L p) α := by
      simp only [phaseSchwartz,map_add,map_sub,map_smul]
    change ‖L (phaseSchwartz m p α) ξ‖=‖L m ξ‖
    rw [phase,phase_value]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [real_bands (L m) (L p) (fourier_real_of_real_even em rm) (fourier_real_of_real_even ep rp)]
    rw [←show ‖L m ξ‖=‖L p ξ‖ from equal ξ]
    ring
  · intro θ
    simp only [phase_value]
    exact phase_cutoff_iff m p rm rp zm zp hT θ

end UV.BoundaryPhase
