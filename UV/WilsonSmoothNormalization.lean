import UV.WilsonSmoothLengths

/-! The zero-electric-coupling limit of the determinant on the curvature
chart gives exactly the normalization in the simultaneous momentum sum.
This identifies the two normalizations including the Haar volume factor. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open Finset MeasureTheory Set UV.WilsonWiener UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Matrix.Norms.L2Operator

variable {m w : ℝ} {hm : 0<m} {hw : 0≤w}
  {L : Bare.Law} {W : Bare.Weight} {S : Bare.Propagator}

theorem zero_weight (p : Bare.physical hm hw L W S) (y : PreparedSample) :
    W 0 y=wilsonZeroPhotonWeight m w (Bare.h y) := by
  obtain ⟨_,hs,_,_,_,_,eq⟩ := p 0 y
  have phase : preparedPhase 0 L.Z y=fun _ _ _ => 1 := by
    funext j b x; simp [prepared_phase_readout,phaseMark]
  have ker : preparedKernel m w 1 0 L.Z y = sampleSection id m w (Bare.h y) (fun _ _ _ => 1) := by
    funext i k
    simp only [preparedKernel,phase,chargedKernel,Complex.ofReal_one,one_mul]
    rfl
  apply Complex.ofReal_injective
  apply eq.trans
  simp only [ker,phase,Complex.ofReal_one,one_mul]
  exact zero_photon_fredholm hm hw _ (Bare.lo y) _

set_option maxHeartbeats 1200000 in
theorem zero_partition (p : Bare.physical hm hw L W S) (u : Density) (eq : L.η=u.law) :
    Bare.partition L W 0=u.mass⁻¹ * ElectricGraph.normalization m w (fun _ => u.f) := by
  letI := normalized_return_probability L.hd
  let f := fun t : Bare.Lengths => wilsonZeroPhotonWeight m w (fun j => (t j:ℝ))
  have cf : Continuous f := by
    simpa only [Function.comp_def,Complex.ofReal_re,f] using
      Complex.continuous_re.comp (zero_weight_on_length_box hm hw).1
  have vac : W 0=fun y => f y.1.2 := funext (zero_weight p)
  rw [Bare.partition,vac,Bare.Law.μ,integral_fun_fst (fun g : WilsonGeometry => f g.2),integral_fun_snd f,
    measureReal_univ_eq_one,measureReal_univ_eq_one,one_smul,one_smul,eq,
    u.average f cf.measurable,smul_eq_mul,ElectricGraph.normalization]
  apply congrArg (u.mass⁻¹ * ·)
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change u.density x * wilsonZeroPhotonWeight m w (fun j => (readLength x j:ℝ)) =
      u.density x * wilsonZeroPhotonWeight m w (cellLength x)
    by_cases hx : u.density x=0
    · rw [hx,zero_mul,zero_mul]
    rw [u.read_eq x hx]

end UV.WilsonCharge.Chart
