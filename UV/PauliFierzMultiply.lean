import UV.PauliFierzDescent

/-! Multiplication by total photon momentum, field energy and its square root on the common core. A polynomial factor consumes at most half the available exponential rate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def diag (T:Config→ℝ) (f:Wave) :Wave:=fun x=>(T x:ℂ)*f x
structure Symbol (T:Config→ℝ) : Prop where
  m:Measurable T
  perm:∀ {x y:Config},x.Perm y→T x=T y
  size:∀ x,|T x|≤1+E x

variable {T:Config→ℝ} {a C:ℝ} {N:ℕ} {f g:Wave}

theorem discount (h:0<a) (x:Config) :
    (1+E x)*tailWeight a x≤(1+(a/2)⁻¹)*tailWeight (a/2) x:=by
  have t:tailWeight (a/2) x=exp (a/2*E x)*tailWeight a x:=by
    rw [tailWeight,tailWeight,←exp_add];congr 1;ring
  rw [t,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (tail_pos ..).le
  rw [add_mul,one_mul]
  have hn:=mul_nonneg (half_pos h).le (E_nn x)
  have hp:=add_one_le_exp (a/2*E x)
  exact add_le_add (by linarith) ((le_inv_mul_iff₀ (half_pos h)).mpr (by linarith))

theorem Major.diag (w:Major N a C f) (h:0<a) (p:Symbol T) :
    Major N (a/2) ((1+(a/2)⁻¹)*C) (PauliFierz.diag T f) := by
  have b:=w.nn
  refine ⟨by positivity,fun x z=>by rw [PauliFierz.diag,w.zero x z,mul_zero],fun x=>?_⟩
  rw [PauliFierz.diag,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul (p.size x) (w.bd x) (norm_nonneg _) (by linarith [E_nn x])).trans
  rw [mul_left_comm, mul_comm _ C,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (discount h x) b

theorem Test.diag (w:Test f) (p:Symbol T):Test (PauliFierz.diag T f):=by
  obtain ⟨m,l,N,a,C,h,v⟩:=w
  refine ⟨p.m.complex_ofReal.mul m,?_,_,_,_,half_pos h,v.diag h p⟩
  intro x y e
  rw [PauliFierz.diag,PauliFierz.diag,p.perm e,l e]

theorem diag_ip (p:Symbol T) (h:Test f) (l:Test g):
    ⟪vec (diag T f),vec g⟫=⟪vec f,vec (diag T g)⟫:=by
  rw [(h.diag p).ip l,h.ip (l.diag p)]
  exact integral_congr_ae (.of_forall fun x=>by simp [diag];ring)

def Symbol.action (p:Symbol T) : DualAction (diag T) :=
  ⟨fun h=>h.diag p,fun l=>⟨(l.diag p).ket,fun h=>diag_ip p h l⟩⟩

theorem Symbol.adj (p:Symbol T) (x y:D):
    ⟪p.action.op x,y⟫=⟪x,p.action.op y⟫:=by
  obtain ⟨_,a,rfl⟩:=ket_surj x
  obtain ⟨_,b,rfl⟩:=ket_surj y
  rw [p.action.apply,p.action.apply]
  exact diag_ip p a b

theorem k_symbol (i:Fin 3):Symbol (K i) :=
  ⟨K_m _,fun e=>K_perm i e,fun x=>(K_le i x).trans (le_add_of_nonneg_left zero_le_one)⟩

theorem E_symbol:Symbol E:=
  ⟨E_m,fun e=>E_perm e,fun x=>by rw [abs_of_nonneg (E_nn x)];linarith⟩

theorem root_symbol : Symbol (fun x=>√(E x)) :=
  ⟨E_m.sqrt,fun e=>congrArg Real.sqrt (E_perm e),fun x=>by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    nlinarith [sq_sqrt (E_nn x),sq_nonneg (√(E x)-1),E_nn x]⟩

end UV.PauliFierz
