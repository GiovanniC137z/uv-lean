import UV.PauliFierzSymmetric
import UV.PauliFierzMultiply

/-! Simultaneous simple cutoffs in photon number, field energy and amplitude. These approximate states and their momentum and root-energy images in L². -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def region (f:Wave) (n:ℕ):Set Config:={x|x.length≤n ∧ E x≤n ∧ ‖f x‖≤n}
def trial (f:Wave) (n:ℕ):= (region f n).indicator f

variable {f:Wave}
theorem State.trial_test (h:State f) (n:ℕ):Test (trial f n):=by
  have m:MeasurableSet (region f n):=(measurableSet_le length_m measurable_const).inter
    ((measurableSet_le E_m measurable_const).inter (measurableSet_le h.1.norm measurable_const))
  refine ⟨h.1.indicator m,?_,n,1,n*exp n,zero_lt_one,by positivity,?_,?_⟩
  · intro x y e
    have a:x∈region f n↔y∈region f n:=by
      simp only [region,mem_setOf_eq,e.length_eq,E_perm e,h.2.1 e]
    by_cases k:x∈region f n
    · rw [trial,indicator_of_mem k,indicator_of_mem (a.mp k),h.2.1 e]
    rw [trial,indicator_of_notMem k,indicator_of_notMem (mt a.mpr k)]
  · exact fun x hx=>indicator_of_notMem (fun w:(x∈region f n)=>not_le.mpr hx w.1) _
  intro x
  by_cases b:x∈region f n
  · rw [trial,indicator_of_mem b,mul_assoc,tailWeight,←exp_add]
    exact b.2.2.trans (le_mul_of_one_le_right (by positivity)
      (one_le_exp_iff.mpr (by linarith [b.2.1])))
  rw [trial,indicator_of_notMem b,norm_zero];exact mul_nonneg (by positivity) (tail_pos ..).le

theorem trial_eventually (f:Wave) (x:Config):∀ᶠ n in atTop,x∈region f n:=
  (eventually_ge_atTop x.length).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (E x))).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖f x‖)))

theorem cutoff_limit {g:Wave} (b:State g) (h:∀ n,Test ((region f n).indicator g)):
    Tendsto (fun n=>vec ((region f n).indicator g)) atTop (𝓝 (vec g)):=by
  let W:=fun n=>(region f n).indicator g
  have p (n):‖vec (W n)-vec g‖^2=∫ y,‖W n y-g y‖^2 ∂fock:=by
    rw [ambient_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (vec (W n)) (vec g),(h n).rep,b.rep] with y hy h1 h2
    rw [hy,Pi.sub_apply,h1,h2]
  have r:Tendsto (fun n=>∫ y,‖W n y-g y‖^2 ∂fock) atTop (𝓝 (∫ _:Config,(0:ℝ) ∂fock)):=by
    refine tendsto_integral_of_dominated_convergence (fun y=>‖g y‖^2)
      (fun n=>(((h n).1.sub b.1).norm.pow_const (2:ℕ)).aestronglyMeasurable)
      b.sq_int (fun n=>.of_forall fun y=>?_) (.of_forall fun y=>?_)
    · simp only [W,indicator]
      split <;> simp
    apply tendsto_const_nhds.congr'
    filter_upwards [trial_eventually f y] with n hn
    simp [W,hn]
  rw [integral_zero] at r
  have t:=r.sqrt
  simp_rw [←p,sqrt_sq (norm_nonneg _),sqrt_zero] at t
  exact tendsto_iff_norm_sub_tendsto_zero.mpr t

theorem State.trial_limit (h:State f) :
    Tendsto (fun n=>vec (trial f n)) atTop (𝓝 (vec f)):=cutoff_limit h h.trial_test

theorem State.core (h:State f):vec f∈particles.topologicalClosure:=
  mem_closure_iff_seq_limit.mpr ⟨_,fun n=>
    (show vec (trial f n)∈particles from (h.trial_test n).ket.property),h.trial_limit⟩

theorem State.diag_limit (h:State f) {T:Config→ℝ} (p:Symbol T)
    (m:MemLp (diag T f) 2 fock):
    Tendsto (fun n=>vec (diag T (trial f n))) atTop (𝓝 (vec (diag T f))):=by
  have k:State (diag T f):=⟨p.m.complex_ofReal.mul h.1,
    fun e=>by rw [diag,diag,p.perm e,h.2.1 e],m⟩
  have a (n):diag T (trial f n)=(region f n).indicator (diag T f):=by
    funext y;simp only [trial,diag,indicator];split <;> simp
  simp_rw [a]
  exact cutoff_limit k fun n=>a n ▸ (h.trial_test n).diag p

end UV.PauliFierz
