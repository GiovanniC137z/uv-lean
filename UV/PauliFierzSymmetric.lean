import UV.PauliFierzDomain

/-! Every vector of the completion has a measurable, pointwise Bose-symmetric representative. The same subsequence works for both real and imaginary parts. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def State (f:Wave):Prop:= Measurable f ∧ Bose f ∧ MemLp f 2 fock

theorem particles_state (z:Fock):∃ f:Wave,State f ∧ z.val=ᵐ[fock] f:=by
  obtain ⟨Z,h,hz⟩:=mem_closure_iff_seq_limit.mp
    (show z.val ∈ closure (particles:Set Ambient) from z.property)
  choose F t a using (show ∀ n,∃ f,Test f ∧ vec f=Z n from h)
  obtain ⟨s,_,q⟩:=(tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  have b:∀ᵐ x ∂fock,∀ i,Z (s i) x=F (s i) x:=by
    exact ae_all_iff.mpr fun i=>by rw [←a];exact (t _).rep
  let g:Wave:=fun x=> (↑(liminf (fun n=>(F (s n) x).re) atTop):ℂ)+
    (↑(liminf (fun n=>(F (s n) x).im) atTop):ℂ)*Complex.I
  have c:z.val=ᵐ[fock] g:=by
    filter_upwards [b,q] with x bx qx
    simp_rw [bx] at qx
    have l:=Complex.continuous_re.continuousAt.tendsto.comp qx
    have r:=Complex.continuous_im.continuousAt.tendsto.comp qx
    unfold g
    simp only [Function.comp_def] at l r
    rw [l.liminf_eq,r.liminf_eq,Complex.re_add_im]
  refine ⟨g,⟨?_,?_,(Lp.memLp z.val).ae_eq c⟩,c⟩
  · exact (Measurable.liminf (fun n=>Complex.continuous_re.measurable.comp
        (t (s n)).1)).complex_ofReal.add
      ((Measurable.liminf (fun n=>Complex.continuous_im.measurable.comp
        (t (s n)).1)).complex_ofReal.mul measurable_const)
  intro x y e
  unfold g
  simp_rw [(fun n=>(t (s n)).2.1 e)]

variable {f:Wave}
theorem State.rep (h:State f): ⇑(vec f)=ᵐ[fock] f:=by
  rw [vec,dif_pos h.2.2]
  exact h.2.2.coeFn_toLp

theorem State.sq_int (h:State f):Integrable (fun x=>‖f x‖^2) fock:=
  (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mp h.2.2

theorem ambient_norm (z:Ambient):‖z‖^2=∫ x,‖z x‖^2 ∂fock:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner z z)]
  exact integral_congr_ae (.of_forall fun y=>inner_self_eq_norm_sq (𝕜:=ℂ) (z y))

end UV.PauliFierz
