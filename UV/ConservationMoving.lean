import UV.OperationalComplete

/-! Incoming physical packets and the allowed outgoing channels may both depend on conserved momentum. Only support and the on-channel resolution are used. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



variable {d : Plane E} {T : Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ}

theorem Plane.Conserves.packet (h : d.Conserves T)
    (hs : (d.physicalScattering T)† * d.physicalScattering T = 1) (f : Lp F 2 μ) :
    ∀ᵐ k ∂μ, 2*(inner ℂ (f k) (T d f k)).im = ‖T d f k‖^2 := by
  have hi := (L2.integrable_inner (𝕜:=ℂ) f (T d f)).im.const_mul 2
  have hj := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (T d f))).mp
    (Lp.memLp (T d f))
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi hj
  intro s hm _
  let u := restrictPacket s hm f
  have he : (T d u : K → F) =ᵐ[μ] s.indicator (T d f) := by
    rw [show T d u = restrictPacket s hm (T d f) from h s hm f]
    exact restrictPacket_ae _ _ _
  have h1 := local_forward s hm u (T d u) (restrictPacket_ae s hm f) he
  have h2 := local_interference s hm (T d u) (T d u) he he
  have e (x : F) : (inner ℂ x x).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm
  have e' : (inner ℂ (T d u) (T d u)).re = ‖T d u‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  simp only [e,e'] at h2
  exact h1.2.symm.trans ((d.physical_optical_packet T hs u).trans h2.2)

theorem Plane.Conserves.variable_channels (h : d.Conserves T)
    (hs : (d.physicalScattering T)† * d.physicalScattering T = 1) (f : Lp F 2 μ)
    {N : Type*} {X : N → Type*} [∀ n, MeasurableSpace (X n)]
    (phase : K → Plane E → (n : N) → Measure (X n))
    (J : (k : K) → Lp ℂ 2 (d.physicalIntermediateMeasure (phase k)) →L[ℂ] F)
    (hJ : ∀ k, ((J k)†).comp (J k) = 1)
    (ho : ∀ᵐ k ∂μ, ∃ a, J k a = T d f k) :
    ∀ᵐ k ∂μ, let a := ((J k)†) (T d f k)
      HasSum (fun n => ∫ x, ‖a (Sigma.mk n x)‖^2 ∂phase k d n)
        (2*(inner ℂ (f k) (T d f k)).im) := by
  filter_upwards [h.packet hs f,ho] with k hk ho
  have he := (locked_resolution (J k) (hJ k)).2.2 _ |>.mpr ho
  let a := ((J k)†) (T d f k)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)
  have hn := locked_positive (J k) (T d f k)
  rw [he,inner_self_eq_norm_sq_to_K] at hn
  have hsq : ‖T d f k‖^2=‖a‖^2 := by
    have e := congrArg Complex.re hn
    simpa only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] using e
  have eq : (∫ x, ‖a x‖^2 ∂d.physicalIntermediateMeasure (phase k))=‖a‖^2 := by
    have e := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) a a)
    rw [←integral_re (L2.integrable_inner a a)] at e
    simpa only [←norm_sq_eq_re_inner] using e.symm
  rw [hk,hsq,←eq]
  exact (Plane.channel_integral _ hi).2

end UV.SectorPlane
