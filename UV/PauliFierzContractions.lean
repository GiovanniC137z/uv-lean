import UV.PauliFierzAnnihilation

/-! One contraction with its continuum Gram coefficient. Spectators pass through the free-mode integral, even when several marks share one kinetic square. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {N:ℕ} {a b C D:ℝ} {f g:Wave} {u v:Mode→ℝ}

def gram (u v:Mode→ℝ) := ∫ k,u k*v k ∂photon

theorem Smear.pair (p:Smear u) (q:Smear v) : Integrable (fun k=>u k*v k) photon := by
  obtain ⟨D,d,h⟩:=p.bound
  exact (q.int.norm.const_mul D).mono' (p.m.mul q.m).aestronglyMeasurable
    (.of_forall fun k=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))

theorem pick_mul (F:Place→ℂ) (z:ℂ) (x:Config) :
    z*pick F x=pick (fun y=>z*F y) x := by
  induction x generalizing F with
  | nil=>simp [pick]
  | cons k x ih=>simp only [pick,mul_add,ih]

theorem pick_int {F:Mode→Place→ℂ} (h:∀ z,Integrable (fun k=>F k z) photon) (x:Config) :
    Integrable (fun k=>pick (F k) x) photon ∧
    (∫ k,pick (F k) x ∂photon)=pick (fun z=>∫ k,F k z ∂photon) x := by
  induction x generalizing F with
  | nil=>simp [pick]
  | cons t x ih=>
    have w:=ih (F:=fun k z=>F k (z.1,t::z.2)) fun z=>h _
    simp only [pick]
    exact ⟨(h _).add w.1,by rw [integral_add (h _) w.1,w.2]⟩

theorem contraction (p:Smear u) (q:Smear v) (l:Test f) :
    ann u (create v f)=create v (ann u f)+(gram u v:ℂ) • f := by
  funext x
  let G (k:Mode) (z:Place):=(v z.1:ℂ)*((u k:ℂ)*f (k::z.2))
  have s:=pick_int (F:=G) (fun z=>(l.ann_int p _).const_mul _) x
  let B (k:Mode):= ((u k*v k:ℝ):ℂ)*f x
  have j:Integrable B photon:=(p.pair q).ofReal.mul_const _
  have e (k:Mode):(u k:ℂ)*create v f (k::x)=B k+pick (G k) x := by
    rw [create,pick,mul_add,pick_mul]
    simp only [B,G,Complex.ofReal_mul,mul_assoc]
    congr 2
    funext z
    ring
  rw [ann]
  simp_rw [e]
  rw [integral_add j s.1,s.2,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_comm]
  congr 1
  · apply pick_congr
    intro z _
    exact integral_const_mul _ (fun k=>(u k:ℂ)*f (k::z.2))
  unfold B gram
  rw [integral_mul_const,integral_complex_ofReal]

end UV.PauliFierz
