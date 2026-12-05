import UV.RestShellEntire
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The rectangle samples the radial Hessian along the continued,
equal-mass charged line. The clock coordinate is 0 in Lean, and the
pair's spatial momentum is the third coordinate in this rest chart. -/
noncomputable section
namespace UV.PauliCut
open Complex MeasureTheory
open scoped Interval

abbrev CPoint := Fin 4 → ℂ
def quad (z : CPoint) : ℂ := ∑ i,z i^2
def step (z : CPoint) (i : Fin 4) (t : ℂ) : CPoint := z+Pi.single i t

private theorem quad_step (z : CPoint) (i : Fin 4) (t : ℂ) :
    quad (step z i t)=quad z+2*z i*t+t^2 := by
  have h (j : Fin 4) : (step z i t j)^2=(z j)^2+if j=i then 2*z i*t+t^2 else 0 := by
    by_cases e : j=i
    · subst j; simp [step,add_sq]; ring
    · simp [step,e]
  simp only [quad,h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

private theorem entire_derivative {f : ℂ→ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (deriv f) :=
  fun z => (hf.analyticAt z).deriv.differentiableAt

def radialGrad (f : ℂ → ℂ) (z : CPoint) (i : Fin 4) :=
  deriv (fun t => f (quad (step z i t))) 0

def radialHess (f : ℂ → ℂ) (z : CPoint) (i j : Fin 4) :=
  deriv (fun t => radialGrad f (step z j t) i) 0

private theorem quad_deriv (z : CPoint) (i : Fin 4) :
    HasDerivAt (fun t => quad (step z i t)) (2*z i) 0 := by
  simp_rw [quad_step]
  simpa using ((((hasDerivAt_id (0:ℂ)).const_mul (2*z i)).const_add (quad z)).add
    ((hasDerivAt_id (0:ℂ)).pow 2))

theorem radial_gradient {f : ℂ→ℂ} (hf : Differentiable ℂ f) (z : CPoint) (i : Fin 4) :
    radialGrad f z i=deriv f (quad z)*(2*z i) := by
  have h := ((hf (quad (step z i 0))).hasDerivAt.comp 0 (quad_deriv z i)).deriv
  simpa [radialGrad,Function.comp_def,step] using h

theorem radial_hessian {f : ℂ→ℂ} (hf : Differentiable ℂ f) (z : CPoint) (i j : Fin 4) :
    radialHess f z i j=(if i=j then 2*deriv f (quad z) else 0) +
      4*z i*z j*deriv (deriv f) (quad z) := by
  have D := (((entire_derivative hf) (quad (step z j 0))).hasDerivAt.comp 0 (quad_deriv z j))
  have G : HasDerivAt (fun t => step z j t i) (if i=j then (1:ℂ) else 0) 0 := by
    by_cases e : i=j
    · subst i; simpa [step] using (hasDerivAt_id (0:ℂ)).const_add (z j)
    · simpa [step,Pi.single_apply,e,Ne.symm e] using (hasDerivAt_const (0:ℂ) (z i))
  unfold radialHess
  simp_rw [radial_gradient hf]
  refine (D.mul (G.const_mul 2)).deriv.trans ?_
  by_cases e : i=j <;> simp [e,step] <;> ring

def restLine (E P : ℝ) (u : ℂ) : CPoint :=
  ![Complex.I*E*(2*u-1),0,0,(P:ℂ)]

def segmentArg (m S : ℝ) (u : ℂ) : ℂ := -(m:ℂ)^2+S*u*(1-u)

private theorem shell_line {m E P : ℝ} (h : P^2=E^2-m^2) (u : ℂ) :
    quad (restLine E P u)=segmentArg m (4*E^2) u := by
  have hp : (P:ℂ)^2=(E:ℂ)^2-(m:ℂ)^2 := by exact_mod_cast h
  simp only [quad,restLine,Fin.sum_univ_succ,segmentArg]
  norm_num
  push_cast
  ring_nf
  simp [Complex.I_sq,hp]
  ring

def rectangleMoment (f : ℂ→ℂ) (E P : ℝ) (i j : Fin 4) :=
  -(∫ u : ℝ in 0..1, radialHess f (restLine E P u) i j)

def averageSlope (f : ℂ→ℂ) (m S : ℝ) :=
  ∫ u : ℝ in 0..1, deriv f (segmentArg m S u)
def averageSecond (f : ℂ→ℂ) (m S : ℝ) :=
  ∫ u : ℝ in 0..1, deriv (deriv f) (segmentArg m S u)

/-- Integrating the clock derivative recovers endpoint gradients.
This controls the mixed entries without dividing by the pair momentum. -/
private theorem clock_column {f : ℂ→ℂ} (hf : Differentiable ℂ f) {E P : ℝ}
    (j : Fin 4) :
    (2*Complex.I*E)*rectangleMoment f E P 0 j =
      radialGrad f (restLine E P 0) j-radialGrad f (restLine E P 1) j := by
  let t := 2*Complex.I*E
  have shift (u w : ℂ) : restLine E P (u+w)=step (restLine E P u) 0 (t*w) := by
    funext i; fin_cases i <;> simp [restLine,step,t]
    ring
  have dh (u : ℝ) : HasDerivAt (fun w : ℝ => radialGrad f (restLine E P w) j)
      (t*radialHess f (restLine E P u) 0 j) u := by
    let z := restLine E P (u:ℂ)
    have g : Differentiable ℂ (fun w => radialGrad f (step z 0 w) j) := by
      simp_rw [radial_gradient hf,quad_step]
      have _ := (entire_derivative hf)
      unfold step
      by_cases e : j=0 <;> simp [e] <;> fun_prop
    have chain := (((g (t*((u:ℂ)-u))).hasDerivAt).comp (u:ℂ)
      (by simpa using (((hasDerivAt_id (u:ℂ)).sub_const (u:ℂ)).const_mul t) :
        HasDerivAt (fun w : ℂ => t*(w-u)) t (u:ℂ)))
    simp only [sub_self,mul_zero] at chain
    have comp (w : ℂ) : step z 0 (t*(w-u))=restLine E P w := by
      rw [←shift,(by ring : (u:ℂ)+(w-u)=w)]
    have symm : radialHess f z j 0=radialHess f z 0 j := by
      by_cases e : j=0
      · subst j; rfl
      · rw [radial_hessian hf,radial_hessian hf,if_neg e,if_neg (Ne.symm e)]; ring
    convert chain.comp_ofReal using 1
    · funext w; exact congrArg (fun z => radialGrad f z j) (comp w).symm
    · change t*radialHess f z 0 j=radialHess f z j 0*t
      rw [symm,mul_comm]
  have c : Continuous (fun u : ℝ => radialHess f (restLine E P u) 0 j) := by
    simp_rw [radial_hessian hf]
    have h₁ := (entire_derivative hf).continuous
    have h₂ := (entire_derivative (entire_derivative hf)).continuous
    have cl (i : Fin 4) : Continuous (fun u : ℝ => restLine E P u i) := by
      fin_cases i <;> simp [restLine] <;> fun_prop
    unfold quad
    split_ifs <;> fun_prop
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun u _ => dh u) ((continuous_const.mul c).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at integ
  unfold rectangleMoment
  change t* -_=_
  push_cast at integ
  rw [mul_neg,integ]; abel

/-- All entries of the displayed pair-rest Hessian. The same result
applies to the actual entire A4 mark for every positive massive shell. -/
theorem rectangle_rest {f : ℂ→ℂ} (hf : Differentiable ℂ f) {m E P : ℝ} (hE : 0<E)
    (hp : P^2=E^2-m^2) :
    let M := rectangleMoment f E P
    let S := 4*E^2
    M 0 0= -2*deriv f (-(m:ℂ)^2) ∧
    M 1 1= -2*averageSlope f m S ∧ M 2 2= -2*averageSlope f m S ∧
    M 3 3= -2*averageSlope f m S-4*(P:ℂ)^2*averageSecond f m S ∧
    ∀ i j, i≠j → M i j=0 := by
  dsimp only
  have tne : (2*Complex.I*E:ℂ)≠0 := by simp [hE.ne']
  have ct (j : Fin 4) := clock_column (E:=E) (P:=P) hf j
  simp_rw [radial_gradient hf,shell_line hp] at ct
  simp only [segmentArg,mul_zero,sub_zero,zero_mul,add_zero,sub_self] at ct
  have c₁ : Continuous (fun u : ℝ => deriv f (segmentArg m (4*E^2) u)) := by
    have h := (entire_derivative hf).continuous; unfold segmentArg; fun_prop
  have c₂ : Continuous (fun u : ℝ => deriv (deriv f) (segmentArg m (4*E^2) u)) := by
    have h := (entire_derivative (entire_derivative hf)).continuous; unfold segmentArg; fun_prop
  have axis (i : Fin 4) (hi : i=1 ∨ i=2) :
      rectangleMoment f E P i i= -2*averageSlope f m (4*E^2) := by
    unfold rectangleMoment averageSlope
    simp_rw [radial_hessian hf,shell_line hp]
    rcases hi with rfl|rfl <;> simp [restLine,intervalIntegral.integral_const_mul]
  refine ⟨?_,axis 1 (Or.inl rfl),axis 2 (Or.inr rfl),?_,?_⟩
  · apply mul_left_cancel₀ tne
    rw [ct]; simp [restLine]; ring
  · unfold rectangleMoment averageSlope averageSecond
    simp_rw [radial_hessian hf,shell_line hp]
    change -(∫ u : ℝ in 0..1, 2*deriv f (segmentArg m (4*E^2) u) +
      (4*(P:ℂ)*P)*deriv (deriv f) (segmentArg m (4*E^2) u)) = _
    rw [intervalIntegral.integral_add ((continuous_const.mul c₁).intervalIntegrable 0 1)
      ((continuous_const.mul c₂).intervalIntegrable 0 1),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp; ring
  · intro i j hij
    have clock (k : Fin 4) (hk : k≠0) : rectangleMoment f E P 0 k=0 := by
      apply mul_left_cancel₀ tne; rw [ct,mul_zero]
      fin_cases k <;> first | exact False.elim (hk rfl) | simp [restLine]
    by_cases hi : i=0
    · subst i; exact clock j (Ne.symm hij)
    by_cases hj : j=0
    · subst j; rw [←clock i hi]
      unfold rectangleMoment
      congr 1
      apply intervalIntegral.integral_congr
      intro u _
      change radialHess f _ i 0=radialHess f _ 0 i
      rw [radial_hessian hf,radial_hessian hf,if_neg hi,if_neg (Ne.symm hi)]; ring
    · unfold rectangleMoment
      have zero (a : Fin 4) (h₀ : a≠0) (h₃ : a≠3) (u : ℝ) :
          restLine E P u a=0 := by fin_cases a <;> simp_all [restLine]
      by_cases h₃ : i=3
      · have j₃ : j≠3 := by simpa [h₃] using hij.symm
        simp [radial_hessian hf,hij,zero j hj j₃]
      · simp [radial_hessian hf,hij,zero i hi h₃]

end UV.PauliCut
