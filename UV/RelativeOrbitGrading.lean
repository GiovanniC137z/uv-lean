import UV.RelativeOrbitSeries
import UV.RelativeOrbitDensity

/-! Electric grading of the actual determinant quotient. A vertex with
d spatial marks consumes d powers. Temporal single marks have d = 0
and consume one power. The trace expansion supplies one per vertex. -/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} (q : ι → P) (d : ι → ℕ) (a : ι → ℂ) (F G : ι → P → B) (S : Finset P)

def grade (l : List ι) := l.length + (l.map fun i => d i - 1).sum
def weight (l : List ι) := (l.map a).prod
def vary (z : ℂ) (i : ι) (x : P) := (a i * z^(d i-1)) • F i x

def raw (m g σ : ℝ) (l : List ι) (x : P) :=
  (flatten S (path q (insert F m g σ) S x l)).trace -
  (flatten S (path q (insert G m 0 σ) S x l)).trace

theorem scaling (m g σ : ℝ) (l : List ι) (x : P) (z : ℂ) :
    walk q (insert (vary d a F z) m g σ) l x =
      (weight a l * z^(l.map fun i => d i - 1).sum) • walk q (insert F m g σ) l x := by
  induction l generalizing x with
  | nil => simp [walk,weight]
  | cons i l ih =>
    rw [walk,walk,ih]
    simp only [insert,vary,mul_smul_comm,smul_mul_assoc,smul_smul,weight,List.map_cons,
      List.prod_cons,List.sum_cons,pow_add]
    congr 1
    ring

theorem path_scaling (m g σ : ℝ) (l : List ι) (x : P) (z : ℂ) :
    (flatten S (path q (insert (vary d a F z) m g σ) S x l)).trace =
      (weight a l * z^(l.map fun i => d i - 1).sum) *
        (flatten S (path q (insert F m g σ) S x l)).trace := by
  classical
  rw [path_trace,path_trace,mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [scaling,Matrix.trace_smul]

variable [Fintype ι]
theorem graded_power {m : ℝ} (hm : 0<m) (g σ : ℝ) (n : ℕ) (x : P) (z : ℂ) :
    (-z)^n * coeff q (vary d a F z) (vary d a G z) S m g σ n x =
    ∑ v : Fin n → ι, let l := List.ofFn v
      (-1:ℂ)^n * weight a l * raw q F G S m g σ l x * z^grade d l := by
  unfold coeff
  rw [power_trace q _ S hm,power_trace q _ S hm,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [show -z = (-1:ℂ)*z by ring,mul_pow]
  simp only [path_scaling,raw,grade,List.length_ofFn,pow_add]
  ring

theorem graded_log {m : ℝ} (hm : 0<m) (g σ : ℝ) (x : P) :
    ∀ᶠ z : ℂ in 𝓝 0,
      let terms := fun n : ℕ => (∑ v : Fin (n+1) → ι, let l := List.ofFn v
        (-1:ℂ)^(n+1) * weight a l * raw q F G S m g σ l x * z^grade d l) / (n+1)
      Summable (fun n => ‖terms n‖) ∧
        quotient q (vary d a F z) (vary d a G z) S m g σ x z = Complex.exp (-(∑' n,terms n)) := by
  have h (Y : ι → P → B) (i : ι) (y : P) : Continuous (fun z => vary d a Y z i y) :=
    (continuous_const.mul (continuous_id.pow _)).smul continuous_const
  filter_upwards [relative_series q S (vary d a F) (vary d a G) (h F) (h G) hm g σ x] with z hz
  simpa only [graded_power q d a F G S hm g σ] using hz

end UV.SectorPlane.RelativeOrbit
