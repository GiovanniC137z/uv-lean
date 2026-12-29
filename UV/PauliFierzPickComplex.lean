import UV.PauliFierzPickReal

/-! Complex insertion and annihilation pair without a small-coupling assumption or particle-number truncation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

theorem pick_complex {f:Place→ℂ} (m:Measurable f) (a:Integrable f (photon.prod fock)) :
    Integrable (pick f) fock ∧ (∫ x,pick f x ∂fock)=(∫ z,f z ∂photon.prod fock) := by
  have u:=pick_signed (f:=fun z=>(f z).re) (Complex.continuous_re.measurable.comp m) a.re
  have v:=pick_signed (f:=fun z=>(f z).im) (Complex.continuous_im.measurable.comp m) a.im
  have r:(fun x=>(pick f x).re)=pick (fun z=>(f z).re):=
    funext fun x=>pick_linear Complex.reCLM.toLinearMap.toAddMonoidHom f x
  have i:(fun x=>(pick f x).im)=pick (fun z=>(f z).im):=
    funext fun x=>pick_linear Complex.imCLM.toLinearMap.toAddMonoidHom f x
  rw [←r] at u
  rw [←i] at v
  have t:Integrable (pick f) fock:=by
    have w:=u.1.ofReal.add (v.1.ofReal.mul_const Complex.I)
    exact w.congr (.of_forall fun x=>Complex.re_add_im (pick f x))
  refine ⟨t,Complex.ext ?_ ?_⟩
  · exact (integral_re t).symm.trans (u.2.trans (integral_re a))
  exact (integral_im t).symm.trans (v.2.trans (integral_im a))

end UV.PauliFierz
