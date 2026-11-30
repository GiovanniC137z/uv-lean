import UV.WilsonChargeDressedDet
import UV.ContinueWilsonFreeNormalization

/-! The relative determinant divided by the exact zero-photon weight
on the common four lengths, with its required negative crossed trace. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ComplexConjugate Topology
private abbrev Slot := FourierSpinSlot
private abbrev Square (G : Slot→Slot→ℂ) := Summable (fun q : Slot×Slot => ‖G q.1 q.2‖^2)
private abbrev M := normalizedTorusVolume

private theorem free_mode_det2 {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (k : TorusMode) :
    regularizedDet (referenceHop m w h k)=(wilsonDetTwoMode m w k h:ℂ) := by
  let R := referenceHop m w h k
  have d : (((1+R).det.re:ℝ):ℂ)=(1+R).det := by
    change (((1+(wilsonPrincipal m w k:ℂ)⁻¹ • wilsonFreeHop w k h).det.re:ℝ):ℂ) = _
    unfold R referenceHop
    rw [wilson_free_relative_det hm hw]
    rfl
  have t : R.trace = ((-4*w*(∑ j,Real.cos ((k j:ℝ)*h j))/wilsonPrincipal m w k:ℝ):ℂ) := by
    simp only [R,referenceHop,trace_smul,smul_eq_mul,wilson_free_hop_trace]
    push_cast
    ring
  change (1+R).det*Complex.exp (-R.trace)=(((1+R).det.re*Real.exp (-R.trace.re):ℝ):ℂ)
  rw [Complex.ofReal_mul,d,t,Complex.ofReal_re,Complex.ofReal_exp,Complex.ofReal_neg]

private theorem free_restored_cutoff {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (s : Finset TorusMode) :
    sampleWeight s m w 1 h (fun _ _ _ => 1) =
      ((Real.exp (wilsonFirstWeight m w h (fun _ _ _ => 1)).re*∏ k∈s,wilsonDetTwoMode m w k h:ℝ):ℂ) := by
  let a := wilsonFirstWeight m w h (fun _ _ _ => 1)
  have cr : conj a=a := wilson_first_weight_real m w h _ (by simp)
  have ar : (a.re:ℂ)=a := by
    have q := congrArg Complex.im cr
    change -a.im=a.im at q
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
  let B := fun k : s => referenceHop m w h k.val
  have sub : regularizedDet (blockDiagonal B) = ∏ i, regularizedDet (B i) := by
    simp only [regularizedDet,←blockDiagonal_one,←blockDiagonal_add,det_blockDiagonal,
      trace_blockDiagonal,Finset.prod_mul_distrib,←Complex.exp_sum,Finset.sum_neg_distrib]
    rfl
  simp only [sampleWeight,Complex.ofReal_one,one_mul,one_smul,sample_free_section _ Subtype.val_injective,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_prod]
  change Complex.exp a*regularizedDet (blockDiagonal B) = Complex.exp (a.re:ℂ)*_
  rw [ar,sub]
  congr 1
  calc
    (∏ i : s, regularizedDet (B i)) = ∏ i : s,(wilsonDetTwoMode m w (i:TorusMode) h:ℂ) :=
      prod_congr rfl fun (i : s) _ => free_mode_det2 hm hw h i.val
    _ = _ := prod_coe_sort s (fun k => (wilsonDetTwoMode m w k h:ℂ))

theorem zero_photon_fredholm {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (hh : ∀ j,1≤h j) (hf : Square (sampleSection id m w h (fun _ _ _ => 1))) :
    Complex.exp (wilsonFirstWeight m w h (fun _ _ _ => 1)) *
      fredholmWeight (sampleSection id m w h (fun _ _ _ => 1)) hf = (wilsonZeroPhotonWeight m w h:ℂ) := by
  let A := sampleSection id m w h (fun _ _ _ => 1)
  have tz := (spin_section_limit A (full_fredholm_limit A hf)).const_mul
    (Complex.exp (wilsonFirstWeight m w h (fun _ _ _ => 1)))
  have free := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (wilson_zero_photon_product_limit hm hw h hh)
  apply tendsto_nhds_unique tz
  apply free.congr
  intro s
  have e := free_restored_cutoff hm hw h s
  simpa only [sampleWeight,Complex.ofReal_one,one_mul,one_smul] using e.symm

private theorem first_trace_sub (m w : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ)
    (hi : ∀ j b,Integrable (F j b) M) :
    wilsonFirstWeight m w h (fun j b x => F j b x-1) =
      wilsonFirstWeight m w h F-wilsonFirstWeight m w h (fun _ _ _ => 1) := by
  unfold wilsonFirstWeight
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [integral_sub (hi j true) (integrable_const _),integral_sub (hi j false) (integrable_const _)]
  ring

/-- The restored determinant ratio at g=1 is the exponential of the
displaced difference trace minus Tr(A₀Y), times the Fredholm det₂
of the dressed positive-photon-order insertion Y. -/
theorem physical_determinant_factor {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (hh : ∀ j,1≤h j) (F : Fin 4→Bool→Torus→ℂ) (hF : ∀ j b,Measurable (F j b))
    (unit : ∀ j b x,‖F j b x‖=1)
    (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j)))) :
    let A := sampleSection id m w h F
    let A₀ := sampleSection id m w h (fun _ _ _ => 1)
    let Y := dressedKernel m w h F
    ∃ (ha : Square A) (hy : Square Y),
      Complex.exp (wilsonFirstWeight m w h F)*fredholmWeight A ha/(wilsonZeroPhotonWeight m w h:ℂ) =
        Complex.exp (wilsonFirstWeight m w h (fun j b x => F j b x-1)-crossedTrace A₀ Y)*fredholmWeight Y hy := by
  intro A A₀ Y
  have ha : Square A := by
    simpa only [chargedKernel,Complex.ofReal_one,one_mul] using
      measured_kernel_square hm hw 1 h hh F (fun j => hF j true) (fun j => unit j true) rev
  have hf : Square A₀ := by
    simpa only [chargedKernel,Complex.ofReal_one,one_mul] using
      measured_kernel_square hm hw 1 h hh (fun _ _ _ => 1) (fun _ => measurable_const) (by simp) (by simp)
  have hy := dressed_kernel_square hm hw h hh F ha hf
  refine ⟨ha,hy,?_⟩
  have prod := dressed_fredholm_product hm hw h F ha hf hy
  have free := zero_photon_fredholm hm hw h hh hf
  have nz : (wilsonZeroPhotonWeight m w h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hi (j b) : Integrable (F j b) M := Integrable.of_bound (hF j b).aestronglyMeasurable 1
    (.of_forall fun x => (unit j b x).le)
  rw [div_eq_iff nz,←free,first_trace_sub m w h F hi]
  change fredholmWeight A₀ hf*fredholmWeight Y hy =
    fredholmWeight A ha*Complex.exp (crossedTrace A₀ Y) at prod
  let a := wilsonFirstWeight m w h F
  let a₀ := wilsonFirstWeight m w h (fun _ _ _ => 1)
  let t := crossedTrace A₀ Y
  change Complex.exp a*fredholmWeight A ha=Complex.exp (a-a₀-t)*fredholmWeight Y hy*
    (Complex.exp a₀*fredholmWeight A₀ hf)
  calc
    _ = Complex.exp (a-t)*(fredholmWeight A ha*Complex.exp t) := by
      rw [←mul_assoc,mul_right_comm _ (fredholmWeight A ha),←Complex.exp_add,sub_add_cancel]
    _ = Complex.exp (a-t)*(fredholmWeight A₀ hf*fredholmWeight Y hy) := by rw [←prod]
    _ = _ := by
      rw [show a-t=(a-a₀-t)+a₀ by ring,Complex.exp_add]
      ring

end UV.WilsonCharge
