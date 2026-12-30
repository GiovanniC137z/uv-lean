import UV.CoherentHistory

/-! An orthogonal reflection on the first two innovations proves detailed balance before the ordered Gaussian integrals are evaluated. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



def flip (w t : ℝ) (z : Space n × Space n) : Space n × Space n :=
  (stepPosition w t z.1 z.2,√(spread w t) • z.1 - drift w t • z.2)

theorem flip_inv (hw : 0<w) (ht : 0≤T) : Function.Involutive (flip (n:=n) w T) := by
  intro p
  have h : drift w T^2 + √(spread w T)^2 = 1 := by
    rw [sq_sqrt (spread_nn hw ht),spread]
    ring
  apply Prod.ext
  · ext i
    simp [flip,stepPosition]
    linear_combination (p.1 i) * h
  · ext i
    simp [flip,stepPosition]
    linear_combination (p.2 i) * h

theorem flip_adj (w t : ℝ) (u v : Space n) (p : Space n × Space n) :
    (⟪(flip w t p).1,u⟫+⟪(flip w t p).2,v⟫)=
    (⟪p.1,(flip w t (u,v)).1⟫+⟪p.2,(flip w t (u,v)).2⟫) := by
  simp only [flip,stepPosition,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem flip_char (hw : 0<w) (u v : Space n) :
    (∫ p,Complex.exp (↑(⟪p.1,u⟫+⟪p.2,v⟫)*Complex.I) ∂(stationary w n).prod (stationary w n)) =
    (exp (-(‖u‖^2+‖v‖^2)/(4*w)):ℂ) := by
  letI := stationary_probability hw n
  have e (x y : Space n) : Complex.exp (↑(⟪x,u⟫+⟪y,v⟫)*Complex.I)=phase u x*phase v y := by
    rw [phase,phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  simp_rw [e]
  rw [integral_prod_mul,characteristic hw,characteristic hw,←Complex.ofReal_mul,←exp_add]
  congr 2
  ring

theorem flip_law (hw : 0<w) (ht : 0≤T) (n : ℕ) :
    MeasurePreserving (flip w T) ((stationary w n).prod (stationary w n))
      ((stationary w n).prod (stationary w n)) := by
  letI := stationary_probability hw n
  have hm : Measurable (flip (n:=n) w T) := by unfold flip stepPosition;fun_prop
  refine ⟨hm, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  have dual (A : StrongDual ℝ (Space n)) : ∃ u,∀ x,A x=⟪x,u⟫ := by
    obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℝ (Space n)).surjective A
    exact ⟨u,fun x => by rw [real_inner_comm];rfl⟩
  obtain ⟨u,hu⟩ := dual (L.comp (ContinuousLinearMap.inl ℝ _ _))
  obtain ⟨v,hv⟩ := dual (L.comp (ContinuousLinearMap.inr ℝ _ _))
  rw [charFunDual_apply,integral_map hm.aemeasurable (by fun_prop),charFunDual_apply]
  simp_rw [←L.comp_inl_add_comp_inr,hu,hv,flip_adj]
  rw [flip_char hw,flip_char hw]
  have he := flip_adj w T u v (flip w T (u,v))
  rw [flip_inv hw ht (u,v),real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  rw [he]

end UV.CoherentVisit
