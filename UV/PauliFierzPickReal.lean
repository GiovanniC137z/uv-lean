import UV.PauliFierzMecke
import UV.PauliFierzPickAlgebra

/-! Transfer the insertion identity to integrable signed functions using their two nonnegative parts. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {f:Place→ℝ}

theorem pick_unsigned (h:∀ z,0≤f z) (x:Config) :
    0≤pick f x ∧ ENNReal.ofReal (pick f x)=pick (fun z=>ENNReal.ofReal (f z)) x := by
  induction x generalizing f with
  | nil=>simp [pick]
  | cons k x ih=>
    have j:=ih (f:=fun z=>f (z.1,k::z.2)) (fun z=>h _)
    simp only [pick,ENNReal.ofReal_add (h _) j.1,j.2]
    exact ⟨add_nonneg (h _) j.1,trivial⟩

theorem pick_positive (m:Measurable f) (a:Integrable f (photon.prod fock)) (h:∀ z,0≤f z) :
    Integrable (pick f) fock ∧ (∫ x,pick f x ∂fock)=(∫ z,f z ∂photon.prod fock) := by
  have n:∀ᵐ x ∂fock,0≤pick f x:=.of_forall fun x=>(pick_unsigned h x).1
  have e:(∫⁻ x, ENNReal.ofReal (pick f x) ∂fock)=(∫⁻ z,ENNReal.ofReal (f z) ∂photon.prod fock):=by
    simp_rw [(fun x=>(pick_unsigned h x).2)]
    exact pick_integral m.ennreal_ofReal
  have i:Integrable (pick f) fock:=by
    refine ⟨(pick_m m).aestronglyMeasurable,?_⟩
    change (∫⁻ x,‖pick f x‖ₑ ∂fock)<⊤
    simp_rw [←ofReal_norm_eq_enorm,Real.norm_of_nonneg ((pick_unsigned h _).1)]
    rw [e,←ofReal_integral_eq_lintegral_ofReal a (.of_forall h)]
    exact ENNReal.ofReal_lt_top
  refine ⟨i,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae n i.aestronglyMeasurable,e,
    integral_eq_lintegral_of_nonneg_ae (.of_forall h) a.aestronglyMeasurable]

theorem pick_signed (m:Measurable f) (a:Integrable f (photon.prod fock)) :
    Integrable (pick f) fock ∧ (∫ x,pick f x ∂fock)=(∫ z,f z ∂photon.prod fock) := by
  let g (z:Place):=max (f z) 0
  let u (z:Place):=max (-f z) 0
  have p:Integrable g (photon.prod fock):=a.pos_part
  have q:Integrable u (photon.prod fock):=a.neg.pos_part
  have l:=pick_positive (m.max measurable_const) p (fun _=>le_max_right ..)
  have r:=pick_positive (m.neg.max measurable_const) q (fun _=>le_max_right ..)
  have e:f=fun z=>g z-u z:=by
    funext z
    unfold g u
    rcases le_total 0 (f z) with c|c
    · rw [max_eq_left c,max_eq_right (neg_nonpos.mpr c),sub_zero]
    rw [max_eq_right c,max_eq_left (neg_nonneg.mpr c),zero_sub,neg_neg]
  rw [e,show pick (fun z=>g z-u z)=fun x=>pick g x-pick u x from funext (pick_sub g u)]
  exact ⟨l.1.sub r.1,by rw [integral_sub l.1 r.1,integral_sub p q,l.2,r.2]⟩

end UV.PauliFierz
