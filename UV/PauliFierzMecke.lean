import UV.PauliFierzSpace
import UV.PauliFierzSelect

/-! The insertion identity on the continuum boson measure. Integrating all choices of a slot equals inserting one free mode next to the untouched full Fock configuration. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

scoped instance config_single : MeasurableSingletonClass Config where
  measurableSet_singleton x:=by
    have c:Function.Injective code:=Function.LeftInverse.injective rebuild
    have h:=code_m (measurableSet_singleton (code x))
    simpa only [show code ⁻¹' {code x}={x} by ext; simp [c.eq_iff]] using h

variable {F:Place→ℝ≥0∞}

theorem slot_swap (m:Measurable F) (n:ℕ) :
    (∫⁻ k,∫⁻ z,F (z.1,k::z.2) ∂photon.prod (sheet n) ∂photon)=
      ∫⁻ z,F z ∂photon.prod (sheet (n+1)) := by
  let G (p:Mode × Mode × Config):=F (p.2.1,p.1::p.2.2)
  have g:Measurable G:=
    m.comp (measurable_snd.fst.prodMk (cons_m measurable_fst measurable_snd.snd))
  have t:Measurable (fun z:Mode × Mode=>∫⁻ x,F (z.2,z.1::x) ∂sheet n):=
    Measurable.lintegral_prod_right' (f:=fun p:(Mode × Mode) × Config=>F (p.1.2,p.1.1::p.2))
      (m.comp (measurable_fst.snd.prodMk (cons_m measurable_fst.fst measurable_snd)))
  rw [lintegral_prod F m.aemeasurable]
  refine Eq.trans (b:=∫⁻ k,∫⁻ t,∫⁻ x,F (t,k::x) ∂sheet n ∂photon ∂photon)
    (lintegral_congr (fun k=>lintegral_prod (fun z=>F (z.1,k::z.2))
      (g.comp measurable_prodMk_left).aemeasurable)) ?_
  rw [lintegral_lintegral_swap (f:=fun k t=>∫⁻ x,F (t,k::x) ∂sheet n) t.aemeasurable,sheet]
  refine lintegral_congr (fun y=>?_)
  rw [lintegral_map (f:=fun x=>F (y,x)) (m.comp measurable_prodMk_left) push_m,
    lintegral_prod (fun z=>F (y,push z)) ((m.comp measurable_prodMk_left).comp push_m).aemeasurable]
  rfl

theorem slot_count (n:ℕ) (m:Measurable F) :
    (∫⁻ x,pick F x ∂sheet (n+1))=(↑(n+1):ℝ≥0∞)*∫⁻ z,F z ∂photon.prod (sheet n) := by
  induction n generalizing F with
  | zero=>
    rw [show sheet (0+1)=(photon.prod (sheet 0)).map push from rfl,lintegral_map (pick_m m) push_m,sheet,lintegral_prod (fun z=>pick F (push z)) ((pick_m m).comp push_m).aemeasurable,
      lintegral_prod F m.aemeasurable]
    simp [push,pick]
  | succ n ih=>
    rw [sheet,lintegral_map (pick_m m) push_m]
    simp only [push,pick]
    rw [lintegral_add_left m,lintegral_prod _ (pick_joint (F:=fun p:Mode × Place=>F (p.2.1,p.1::p.2.2))
      (m.comp (measurable_snd.fst.prodMk (cons_m measurable_fst measurable_snd.snd)))).aemeasurable]
    have e (k:Mode):=
      ih (F:=fun p=>F (p.1,k::p.2)) (m.comp (measurable_fst.prodMk (cons_m measurable_const measurable_snd)))
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (by finiteness),slot_swap m n,Nat.cast_succ (n+1),add_mul,
      one_mul,add_comm]

theorem pick_integral (m:Measurable F) :
    (∫⁻ x,pick F x ∂fock)=(∫⁻ z,F z ∂photon.prod fock) := by
  rw [fock_lintegral,lintegral_prod_symm _ m.aemeasurable,fock_lintegral]
  rw [←Nat.succ_injective.tsum_eq (f:=fun n=>wt n*∫⁻ x,pick F x ∂sheet n) (by
    rintro (_|n) a
    · simp [Function.mem_support,sheet,pick] at a
    exact ⟨n,rfl⟩)]
  refine tsum_congr fun n=>?_
  rw [slot_count n m,←mul_assoc,wt_succ,lintegral_prod_symm F m.aemeasurable]

end UV.PauliFierz
