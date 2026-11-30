import UV.WilsonChargeFredholm
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Uniform resolvents from cofinal Fourier compressions on a Hilbert basis. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter UV.SectorPlane
open scoped Matrix.Norms.L2Operator Topology NNReal ComplexInnerProductSpace ComplexConjugate
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq I] {l : Filter J} [NeBot l] (b : HilbertBasis I ℂ H)
  (s : J→Finset I) (exhaust : Tendsto s l atTop)

private theorem inverse_controls {K : Type*} [Fintype K] [DecidableEq K] (M : Matrix K K ℂ)
    (un : IsUnit M) (v : EuclideanSpace ℂ K) :
    ‖v‖≤‖M⁻¹‖*‖toEuclideanCLM (n:=K) (𝕜:=ℂ) M v‖ := by
  let op := toEuclideanCLM (n:=K) (𝕜:=ℂ)
  have eq : op M⁻¹ (op M v)=v := by
    rw [←ContinuousLinearMap.mul_apply,←map_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp un),map_one]
    rfl
  calc ‖v‖ = ‖op M⁻¹ (op M v)‖ := congrArg norm eq.symm
       _ ≤ _ := (op M⁻¹).le_opNorm (op M v)

include exhaust in
omit [CompleteSpace H] in
private theorem section_lower (T : H→L[ℂ]H) {C : ℝ} (hc : 0≤C)
    (un : ∀ j,IsUnit (schurSection b (s j) T)) (bound : ∀ j,‖(schurSection b (s j) T)⁻¹‖≤C)
    (x : H) : ‖x‖≤C*‖T x‖ := by
  have proj := (schur_project_tendsto b x).comp exhaust
  apply le_of_tendsto_of_tendsto' proj.norm ((T.continuous.continuousAt.tendsto.comp proj).norm.const_mul C)
  intro j
  dsimp only [Function.comp_apply]
  let v := schurRead b (s j) x
  rw [show ‖schurProject b (s j) x‖=‖v‖ from schur_write_norm b (s j) v]
  apply (inverse_controls _ (un j) v).trans
  rw [schur_section_action]
  exact mul_le_mul (bound j) (schur_read_le b (s j) _) (norm_nonneg _) hc

omit [DecidableEq I] in
private theorem cut_adjoint (t : Finset I) (T : H→L[ℂ]H) :
    schurSection b t T.adjoint=(schurSection b t T)ᴴ := by
  ext i j
  change inner ℂ (b i) (T.adjoint (b j))=conj (inner ℂ (b j) (T (b i)))
  rw [ContinuousLinearMap.adjoint_inner_right,inner_conj_symm]

include exhaust in
/-- Uniform bounds on finite inverses pass to a two-sided inverse of
the full operator, also for nonnormal mode mixing. -/
theorem inverse_of_sections (T : H→L[ℂ]H) {C : ℝ} (hc : 0≤C)
    (un : ∀ j,IsUnit (schurSection b (s j) T)) (bound : ∀ j,‖(schurSection b (s j) T)⁻¹‖≤C) :
    ∃ R : H→L[ℂ]H, R*T=1 ∧ T*R=1 ∧ ‖R‖≤C := by
  have ht := section_lower b s exhaust T hc un bound
  let c : ℝ≥0 := ⟨C,hc⟩
  have anti : AntilipschitzWith c T := T.antilipschitz_of_bound ht
  have ha := section_lower b s exhaust T.adjoint hc
    (fun j => by rw [cut_adjoint]; exact (un j).star)
    (fun j => by rw [cut_adjoint,←conjTranspose_nonsing_inv]; exact (norm_star _).le.trans (bound j))
  have anti' : AntilipschitzWith c T.adjoint := T.adjoint.antilipschitz_of_bound ha
  have unit : IsUnit T := by
    rw [ContinuousLinearMap.isUnit_iff_bijective,ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
    refine ⟨?_,c,anti⟩
    rw [Submodule.topologicalClosure_eq_top_iff,T.orthogonal_range]
    exact (LinearMapClass.ker_eq_bot _).mpr anti'.injective
  obtain ⟨u,rfl⟩ := unit
  let R : H→L[ℂ]H := ↑u⁻¹
  have left : R*(u:H→L[ℂ]H)=1 := u.inv_val
  have right : (u:H→L[ℂ]H)*R=1 := u.val_inv
  refine ⟨R,left,right,ContinuousLinearMap.opNorm_le_bound _ hc (fun y => ?_)⟩
  have lin := congrArg (fun B : H→L[ℂ]H => B y) right
  change (u:H→L[ℂ]H) (R y)=y at lin
  exact (ht (R y)).trans_eq (by rw [lin])

omit [CompleteSpace H] [DecidableEq I] in
private theorem read_sub (q : Finset I) (x y : H) : schurRead b q (x-y)=schurRead b q x-schurRead b q y := by
  ext i
  exact inner_sub_right ..

omit [CompleteSpace H] [DecidableEq I] in
private theorem write_sub (q : Finset I) (x y : EuclideanSpace ℂ q) :
    schurWrite b q (x-y)=schurWrite b q x-schurWrite b q y := by
  simp [schurWrite,sub_smul,Finset.sum_sub_distrib]

include exhaust in
omit [CompleteSpace H] [NeBot l] in
/-- The padded Galerkin inverses converge strongly on each full source.
They use the same Fourier cut on the two slots of the relative operator. -/
theorem inverse_sections_tendsto (T R : H→L[ℂ]H) (right : T*R=1) {C : ℝ} (hc : 0≤C)
    (un : ∀ j,IsUnit (schurSection b (s j) T)) (bound : ∀ j,‖(schurSection b (s j) T)⁻¹‖≤C) (y : H) :
    Tendsto (fun j => schurWrite b (s j) (toEuclideanCLM (n:=s j) (𝕜:=ℂ)
      (schurSection b (s j) T)⁻¹ (schurRead b (s j) y))) l (𝓝 (R y)) := by
  let x := R y
  have hy : T x=y := congrArg (fun B : H→L[ℂ]H => B y) right
  let P (j : J) := schurProject b (s j) x
  let Q (j : J) := schurWrite b (s j) (toEuclideanCLM (n:=s j) (𝕜:=ℂ)
    (schurSection b (s j) T)⁻¹ (schurRead b (s j) y))
  have proj : Tendsto P l (𝓝 x) := (schur_project_tendsto b x).comp exhaust
  have residual : Tendsto (fun j => C*‖y-T (P j)‖) l (𝓝 0) := by
    simpa only [hy,sub_self,norm_zero,mul_zero] using ((T.continuous.continuousAt.tendsto.comp proj).const_sub y).norm.const_mul C
  have small : Tendsto (fun j => Q j-P j) l (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall (fun j => ?_)) residual
    let q := s j
    let M := schurSection b q T
    let op := toEuclideanCLM (n:=q) (𝕜:=ℂ)
    let v := schurRead b q x
    have pair : op M⁻¹ (op M v)=v := by
      rw [←ContinuousLinearMap.mul_apply,←map_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (un j)),map_one]
      rfl
    have eq : Q j-P j=schurWrite b q (op M⁻¹ (schurRead b q (y-T (P j)))) := by
      rw [read_sub,map_sub,write_sub]
      change _=Q j-schurWrite b q (op M⁻¹ (schurRead b q (T (schurWrite b q v))))
      rw [←schur_section_action,pair]
      rfl
    rw [eq,schur_write_norm]
    exact ((op M⁻¹).le_opNorm _).trans
      (mul_le_mul (bound j) (schur_read_le b q _) (norm_nonneg _) hc)
  simpa only [sub_add_cancel,zero_add] using small.add proj

end UV.WilsonCharge
