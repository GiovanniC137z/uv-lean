import UV.OpticalEndpointLightForm

/-! Coordinatewise limits of vectors in the graph retain the annihilation operator and the magnetic square. This proves closedness on the full intersection of form domains. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

abbrev fstV (x:Tri V Z):Ladder V:=x.ofLp.1
abbrev sndV (x:Tri V Z):Ladder Z:=x.ofLp.2.ofLp.1
abbrev thdV (x:Tri V Z):Ladder Z:=x.ofLp.2.ofLp.2

def linked (x:Tri V Z):Prop:=
  (∀ i,sndV x i=((√M.k:ℝ):ℂ) • dec (fun n=>M.J (fstV x n)) i) ∧
  (∀ i,thdV x i=M.field (inc (fun n=>M.J (fstV x n)) i-dec (fun n=>M.J (fstV x n)) i))

theorem accept (x:Tri V Z) (h:M.linked x):fstV x∈M.space:=by
  change Summable (fun n:ℕ=>(n:ℝ)*‖M.J (fstV x n)‖^2)
  rw [←summable_nat_add_iff 1]
  refine ((squares (sndV x)).summable.mul_left M.k⁻¹).congr fun n=>?_
  rw [h.1,dec,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,
    sq_sqrt M.pos.le,amp_size,inv_mul_cancel_left₀ M.pos.ne']

theorem range_iff (x:Tri V Z):x∈LinearMap.range M.into ↔ M.linked x:=by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  intro h
  refine ⟨⟨fstV x,M.accept x h⟩,?_⟩
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl ?_
  apply WithLp.ofLp_injective 2
  exact Prod.ext (lp.ext <| funext fun i=>(h.1 i).symm) (lp.ext <| funext fun i=>(h.2 i).symm)

theorem closed_range:IsClosed (LinearMap.range M.into:Set (Tri V Z)):=by
  have h:Continuous (fun x:Tri V Z=>fstV x):=(WithLp.prod_continuous_ofLp 2 _ _).fst
  have g:Continuous (fun x:Tri V Z=>x.ofLp.2.ofLp):=(WithLp.prod_continuous_ofLp 2 _ _).comp
    (WithLp.prod_continuous_ofLp 2 _ _).snd
  have p (i:ℕ):Continuous (fun x:Tri V Z=>M.J (fstV x i)):=M.J.continuous.comp ((seq_eval i).comp h)
  change IsClosed {x|x∈LinearMap.range M.into}
  simp_rw [M.range_iff,linked,setOf_and,setOf_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun i=>isClosed_eq ((seq_eval i).comp g.fst)
      (((p _).const_smul _).const_smul _)
  exact isClosed_iInter fun i=>isClosed_eq ((seq_eval i).comp g.snd)
    (M.field.continuous.comp (((p _).const_smul _).sub ((p _).const_smul _)))

end Mode

end UV.RadialLight
