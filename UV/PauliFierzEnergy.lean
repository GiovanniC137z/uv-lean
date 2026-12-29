import UV.PauliFierzMecke

/-! The free spatial momentum and photon energy are diagonal on each symmetric sector. Exponentials of the latter supply a common domain for all finite words. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane

def total (g:Mode→ℝ) (x:Config) := (x.map g).sum

theorem total_pick (g:Mode→ℝ) (x:Config) : total g x=pick (fun z=>g z.1) x := by
  induction x with
  | nil=>rfl
  | cons k x ih=>exact congrArg (g k+·) ih

theorem total_m {g:Mode→ℝ} (m:Measurable g) : Measurable (total g) := by
  rw [show total g=pick (fun z=>g z.1) from funext (total_pick g)]
  exact pick_m (m.comp measurable_fst)

def E := total freq
def K (i:Fin 3):=total (fun z=>z.1 i)

theorem E_m : Measurable E:=total_m freq_m
theorem K_m (i:Fin 3) : Measurable (K i):=total_m (by fun_prop)

theorem E_perm {x y:Config} (e:x.Perm y) : E x=E y := (e.map freq).sum_eq
theorem K_perm (i:Fin 3) {x y:Config} (e:x.Perm y) : K i x=K i y :=
  (e.map (fun z:Mode=>z.1 i)).sum_eq

theorem E_cons (k:Mode) (x:Config) : E (k::x)=freq k+E x:=rfl
theorem K_cons (i:Fin 3) (k:Mode) (x:Config) : K i (k::x)=k.1 i+K i x:=rfl

theorem E_nn (x:Config) : 0≤E x := by
  induction x with
  | nil=>exact le_rfl
  | cons k x ih=>exact add_nonneg (freq_nn k) ih

theorem K_le (i:Fin 3) (x:Config) : |K i x|≤E x := by
  induction x with
  | nil=>exact le_of_eq (abs_zero)
  | cons k x ih=>
    exact (abs_add_le (k.1 i) (K i x)).trans
      (add_le_add (show |k.1 i|≤freq k from PiLp.norm_apply_le k.1 i) ih)

def tailWeight (a:ℝ) (x:Config):=exp (-a*E x)
theorem tailWeight_m (a:ℝ) : Measurable (tailWeight a) := (measurable_const.mul E_m).exp
theorem tail_cons (a:ℝ) (k:Mode) (x:Config) :
    tailWeight a (k::x)=exp (-a*freq k)*tailWeight a x := by
  rw [tailWeight,E_cons,mul_add,exp_add];rfl

theorem tailWeight_int {a:ℝ} (ha:0<a) (n:ℕ) :
    Integrable (tailWeight a) (sheet n) ∧
    (∫ x,tailWeight a x ∂sheet n)=(2*δ*(π/(a/2)^2))^n := by
  induction n with
  | zero=>
    refine ⟨by rw [sheet];exact integrable_dirac (by finiteness),?_⟩
    simp [sheet,tailWeight,E,total]
  | succ n ih=>
    rw [sheet,integrable_map_measure (tailWeight_m a).aestronglyMeasurable push_m.aemeasurable,
      integral_map push_m.aemeasurable (tailWeight_m a).aestronglyMeasurable]
    simp only [Function.comp_def,push,tail_cons]
    exact ⟨(photon_decay_int ha).mul_prod ih.1,
      by rw [integral_prod_mul (fun k=>exp (-a*freq k)) (tailWeight a),photon_decay ha,ih.2,pow_succ' _ n]⟩

end UV.PauliFierz
