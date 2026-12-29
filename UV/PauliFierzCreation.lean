import UV.PauliFierzCore

/-! Creation symmetrizes the marked mode among all slots, each with its own momentum. The estimate contains the exact combinatorial factor in the factorial convention. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def create (u:Mode→ℝ) (f:Wave) : Wave:=
  pick (fun z=>(u z.1:ℂ)*f z.2)
def ann (u:Mode→ℝ) (f:Wave) : Wave:=
  fun x=>∫ k,(u k:ℂ)*f (k::x) ∂photon
def field (u:Mode→ℝ) (f:Wave) := ann u f+create u f

structure Smear (u:Mode→ℝ) : Prop where
  m:Measurable u
  bounds:∃ a C:ℝ,0<a ∧ 0≤C ∧ ∀ k,|u k|≤C*exp (-a*freq k)

variable {N:ℕ} {a b C D:ℝ} {f g:Wave} {u v:Mode→ℝ}

theorem Smear.bound (w:Smear u) : ∃ D:ℝ,0≤D ∧ ∀ k,|u k|≤D := by
  obtain ⟨a,C,p,c,e⟩:=w.bounds
  refine ⟨C,c,fun k=>(e k).trans (mul_le_of_le_one_right c ?_)⟩
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (freq_nn _))

theorem Smear.int (w:Smear u) : Integrable u photon := by
  obtain ⟨a,C,p,_,e⟩:=w.bounds
  exact ((photon_decay_int p).const_mul C).mono' w.m.aestronglyMeasurable (.of_forall e)

theorem pick_bound {F:Place→ℂ} (x:Config) (d:∀ z:Place,(z.1::z.2).Perm x→‖F z‖≤D) :
    ‖pick F x‖≤x.length*D := by
  induction x generalizing F with
  | nil=>simp [pick]
  | cons k x ih=>
    rw [pick,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_*D) D]
    exact (norm_add_le ..).trans (add_le_add (d (k,x) (List.Perm.refl _))
      (ih (F:=fun z=>F (z.1,k::z.2)) fun z e=>d (z.1,k::z.2)
        ((List.Perm.swap k z.1 z.2).trans (e.cons k))))

theorem Major.create (w:Major N a C f) (d:0≤D)
    (h:∀ k,|u k|≤D*exp (-a*freq k)) :
    Major (N+1) a ((N+1:ℝ)*(D*C)) (PauliFierz.create u f) := by
  have c:=w.nn
  have z (x:Config) (e:N+1<x.length) : PauliFierz.create u f x=0:=by
    apply norm_le_zero_iff.mp
    refine (pick_bound (D:=0) _ ?_).trans_eq (mul_zero _)
    rintro ⟨k,l⟩ p
    have pl:=p.length_eq
    simp only [List.length_cons] at pl
    simp [w.zero l (by omega)]
  refine ⟨by positivity,z,fun x=>?_⟩
  have a':=tail_pos a x
  by_cases e:N+1<x.length
  · rw [z _ e,norm_zero];positivity
  have m:(x.length:ℝ)≤N+1:=by exact_mod_cast le_of_not_gt e
  rw [mul_assoc]
  refine (pick_bound (D:=D*C*tailWeight a x) _ ?_).trans
    (mul_le_mul_of_nonneg_right m (by positivity))
  rintro ⟨k,y⟩ p
  change ‖(u k:ℂ)*f y‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (h k) (w.bd y) (norm_nonneg _) (by positivity)).trans_eq ?_
  have r:tailWeight a x=tailWeight a (k::y):=congrArg (fun z=>exp (-a*z)) (E_perm p).symm
  rw [r,tail_cons];ring

end UV.PauliFierz
