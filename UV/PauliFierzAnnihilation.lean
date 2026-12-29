import UV.PauliFierzCreation

/-! The marked annihilation integral is absolutely convergent pointwise on the core. Both creation and annihilation preserve the symmetric exponential test space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {N:ℕ} {a b C D:ℝ} {f g:Wave} {u v:Mode→ℝ}

def oneBudget (a:ℝ) := 2*δ*(π/(a/2)^2)
theorem one_nn (a:ℝ) : 0≤oneBudget a := by have:=δ_pos;unfold oneBudget;positivity

theorem Major.ann_bound (w:Major N a C f) (h:∀ k,|u k|≤D) (d:0≤D) (x:Config) (k:Mode) :
    ‖(u k:ℂ)*f (k::x)‖≤D*C*tailWeight a x * exp (-a*freq k) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (h k) (w.bd _) (norm_nonneg _) d).trans_eq ?_
  rw [tail_cons];ring

theorem Major.ann (w:Major N a C f) (h:∀ k,|u k|≤D) (d:0≤D) (t:0<a) :
    Major N a (D*C*oneBudget a) (PauliFierz.ann u f) := by
  refine ⟨mul_nonneg (mul_nonneg d w.nn) (one_nn _),fun x n=>?_,fun x=>?_⟩
  · have e (k:Mode):f (k::x)=0:=w.zero _ (Nat.lt_succ_of_lt n)
    simp [PauliFierz.ann,e]
  refine (norm_integral_le_of_norm_le ((photon_decay_int t).const_mul _)
    (.of_forall (w.ann_bound h d x))).trans_eq ?_
  rw [integral_const_mul,photon_decay t,oneBudget];ring

theorem Test.ann_int (q:Test f) (p:Smear u) (x:Config) :
    Integrable (fun k=>(u k:ℂ)*f (k::x)) photon := by
  obtain ⟨D,d,h⟩:=p.bound
  obtain ⟨m,_,_,_,_,t,w⟩:=q
  exact ((photon_decay_int t).const_mul _).mono' ((p.m.complex_ofReal.mul
    (m.comp (cons_m measurable_id measurable_const))).aestronglyMeasurable)
      (.of_forall (w.ann_bound h d x))

theorem Test.ann (q:Test f) (p:Smear u) : Test (PauliFierz.ann u f) := by
  obtain ⟨D,d,h⟩:=p.bound
  obtain ⟨m,r,_,_,_,t,w⟩:=q
  refine ⟨?_,fun {x y} e=>?_,_,_,_,t,w.ann h d t⟩
  · have b:Measurable (fun z:Config × Mode=>(u z.2:ℂ)*f (z.2::z.1)):=
      (p.m.comp measurable_snd).complex_ofReal.mul (m.comp (cons_m measurable_snd measurable_fst))
    exact b.stronglyMeasurable.integral_prod_right'.measurable
  exact integral_congr_ae (.of_forall fun k=>congrArg ((u k:ℂ)*·) (r (e.cons k)))

theorem Test.create (q:Test f) (p:Smear u) : Test (PauliFierz.create u f) := by
  obtain ⟨m,r,N,a,C,t,w⟩:=q
  obtain ⟨b,D,j,d,h⟩:=p.bounds
  refine ⟨pick_m ((p.m.comp measurable_fst).complex_ofReal.mul (m.comp measurable_snd)),
    fun e=>pick_perm e (fun _ _ _ z=>congrArg (_*·) (r z)),_,_,_,lt_min t j,
    (w.enlarge le_rfl (min_le_left a b) le_rfl).create d (fun k=>(h k).trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right ..)) (freq_nn _))) d

theorem Test.field (q:Test f) (p:Smear u) : Test (PauliFierz.field u f) :=
  (q.ann p).add (q.create p)

end UV.PauliFierz
