import UV.PauliFierzEnergy

/-! Bounds on finite-particle test waves. Both the kinetic square and every marked vertex act on the same symmetric domain. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

abbrev Wave := Config→ℂ

def Bose (f:Wave):=∀ {x y:Config},x.Perm y→f x=f y

structure Major (N:ℕ) (a C:ℝ) (f:Wave) : Prop where
  nn:0≤C
  zero:∀ x,N<x.length→f x=0
  bd:∀ x,‖f x‖≤C*tailWeight a x

def Test (f:Wave):=Measurable f ∧ Bose f ∧ ∃ N a C,0<a ∧ Major N a C f

variable {N L:ℕ} {a b C D:ℝ} {f g:Wave}

theorem tail_pos (a:ℝ) (x:Config) : 0<tailWeight a x := exp_pos _

theorem tail_mono (h:b≤a) (x:Config) : tailWeight a x≤tailWeight b x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (E_nn x))

theorem tail_mul (a b:ℝ) (x:Config) : tailWeight a x*tailWeight b x=tailWeight (a+b) x := by
  simp only [tailWeight,←exp_add,neg_add,add_mul]

theorem Major.enlarge (u:Major N a C f) (n:N≤L) (t:b≤a) (c:C≤D) : Major L b D f :=
  ⟨u.nn.trans c,fun x h=>u.zero x (n.trans_lt h),fun x=>
    (u.bd x).trans (mul_le_mul c (tail_mono t x) (tail_pos ..).le (u.nn.trans c))⟩

theorem Major.add (u:Major N a C f) (v:Major N a D g) : Major N a (C+D) (f+g) := by
  refine ⟨add_nonneg u.nn v.nn,fun x h=>by simp [u.zero x h,v.zero x h],fun x=>?_⟩
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le ..).trans (add_le_add (u.bd x) (v.bd x))

theorem Major.smul (u:Major N a C f) (z:ℂ) : Major N a (‖z‖*C) (z • f) := by
  refine ⟨mul_nonneg (norm_nonneg _) u.nn,fun x h=>by simp [u.zero x h],fun x=>?_⟩
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u.bd x) (norm_nonneg z)

theorem Test.add (u:Test f) (v:Test g) : Test (f+g) := by
  obtain ⟨m,h,N,a,C,ha,l⟩:=u
  obtain ⟨t,i,L,b,D,hb,k⟩:=v
  exact ⟨m.add t,fun e=>congrArg₂ (·+·) (h e) (i e),_,_,_,lt_min ha hb,
    (l.enlarge (le_max_left N L) (min_le_left a b) le_rfl).add
      (k.enlarge (le_max_right N L) (min_le_right a b) le_rfl)⟩

theorem Test.smul (u:Test f) (z:ℂ) : Test (z • f) := by
  obtain ⟨m,h,N,a,C,ha,l⟩:=u
  exact ⟨(measurable_const (a:=z)).smul m,fun e=>congrArg (z • ·) (h e),_,_,_,ha,l.smul z⟩

theorem Test.sub (u:Test f) (v:Test g) : Test (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using u.add (v.smul (-1))

theorem test_zero : Test 0 := by
  exact ⟨measurable_const,fun _=>rfl,0,1,0,one_pos,le_rfl,fun _ _=>rfl,fun x=>by simp⟩

end UV.PauliFierz
