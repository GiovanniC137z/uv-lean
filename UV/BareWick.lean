import UV.BareProbe

/-! Exact external coefficient and expectation at any real curvature probe, including nodes, with only a finite second moment. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.BareContact
open Polynomial


variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] {μ : Measure Ω} {G : Ω → E} {N : ℕ}

def atField (f y : E) : Polynomial ℝ := form (‖f‖^2) (⟪f,y⟫) (‖y‖^2)

theorem evaluation (t : ℝ) (f y : E) :
    ((atField f y)^N).eval t=‖t • f+y‖^(2*N) := by
  rw [eval_pow,pow_mul]
  congr 1
  simp only [atField,form,eval_add,eval_mul,eval_C,eval_X,eval_pow,norm_add_sq_real,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left]
  ring

theorem external (hn : 2≤N) (f y : E) :
    ((atField f y)^N).coeff (2*N-2)=
      (N:ℝ)*‖f‖^(2*N-2)*‖y‖^2+
      2*(N:ℝ)*(N-1:ℝ)*‖f‖^(2*N-4)*⟪f,y⟫^2 := by
  rw [atField,displayed _ _ _ hn,←pow_mul,←pow_mul,
    show 2*(N-1)=2*N-2 by omega,show 2*(N-2)=2*N-4 by omega]

theorem directional (f y : E) : ⟪f,y⟫^2 ≤ ‖f‖^2*‖y‖^2 := by
  rw [←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

theorem two_legs (hn : 2≤N) (f : E) (hm : AEStronglyMeasurable G μ)
    (hi : Integrable (fun x => ‖G x‖^2) μ) :
    Integrable (fun x => ((atField f (G x))^N).coeff (2*N-2)) μ ∧
    (∫ x,((atField f (G x))^N).coeff (2*N-2) ∂μ)=
      (N:ℝ)*‖f‖^(2*N-2)*(∫ x,‖G x‖^2 ∂μ)+
      2*(N:ℝ)*(N-1:ℝ)*‖f‖^(2*N-4)*(∫ x,⟪f,G x⟫^2 ∂μ) := by
  have hj : Integrable (fun x => ⟪f,G x⟫^2) μ := by
    refine (hi.const_mul (‖f‖^2)).mono'
      ((show Continuous (fun y : E => ⟪f,y⟫^2) by fun_prop).comp_aestronglyMeasurable hm) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact directional _ _
  simp_rw [external hn]
  exact ⟨(hi.const_mul _).add (hj.const_mul _),by
    rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]⟩

theorem integrated {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (hn : 2≤N) (f : X → E) (G : X → Ω → E)
    (hm : ∀ᵐ x ∂ν,AEStronglyMeasurable (G x) μ)
    (hi : ∀ᵐ x ∂ν, Integrable (fun y => ‖G x y‖^2) μ) :
    (∫ x,∫ y,((atField (f x) (G x y))^N).coeff (2*N-2) ∂μ ∂ν)=
      ∫ x,(N:ℝ)*‖f x‖^(2*N-2)*(∫ y,‖G x y‖^2 ∂μ)+
      2*(N:ℝ)*(N-1:ℝ)*‖f x‖^(2*N-4)*(∫ y,⟪f x,G x y⟫^2 ∂μ) ∂ν := by
  apply integral_congr_ae
  filter_upwards [hm,hi] with x hm' hi'
  exact (two_legs hn _ hm' hi').2

end UV.BareContact
