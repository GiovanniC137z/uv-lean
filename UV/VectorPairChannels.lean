import UV.PauliCutSpin
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Pure vector opening in the pair rest frame of a fixed sector plane.
Use the covariant normalization on each spinor. Orthogonal channel
weights are added after the spin sums. -/
noncomputable section
open Real MeasureTheory UV.PauliCut
open scoped ENNReal
namespace UV.VectorPair

def amplitude (e m E : ℝ) (c : ℂ) (i : Fin 3) : Two :=
  (2*(E:ℂ)*e*c) • PauliCut.row (large (m/E)) (small (m/E)) (alphaMatrix i)

def traceSum (e m S : ℝ) (c : ℂ) :=
  ∑ i : Fin 3, 2*intensity (amplitude e m (√S/2) c i)

theorem spin {m E : ℝ} (hm : 0 ≤ m) (hE : m ≤ E) (he : 0 < E)
    (e : ℝ) (c : ℂ) (i : Fin 3) :
    2*intensity (amplitude e m E c i) =
      if i=2 then 8*e^2*m^2*‖c‖^2 else 8*e^2*E^2*‖c‖^2 := by
  have hi (z : ℂ) : intensity (z • pauli i) = ‖z‖^2 := by
    simpa [Complex.sq_norm] using orthogonal_intensities i z 0
  have hr := (polarized_rows (show 0≤m/E by positivity) ((div_le_one he).2 hE) i).1
  rw [amplitude,hr,smul_smul,hi]
  split <;> simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.norm_ofNat,norm_one] <;> field_simp <;> ring

theorem trace {S m : ℝ} (hs : 0<S) (hm : 0≤m) (ht : 4*m^2 ≤ S) (e : ℝ) (c : ℂ) :
    traceSum e m S c = 4*(S+2*m^2)*e^2*‖c‖^2 := by
  have he : m ≤ √S/2 := by nlinarith [sq_sqrt hs.le,sqrt_nonneg S]
  simp only [traceSum,spin hm he (by positivity) e c,Fin.sum_univ_succ]
  norm_num [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  rw [div_pow,sq_sqrt hs.le]
  ring

def weight (m S : ℝ) (c : ℂ) := ‖c‖^2 * √(1-4*m^2/S) * (1+2*m^2/S)

def contribution (e m S : ℝ) (c : ℂ) :=
  traceSum e m S c * (√(1-4*m^2/S)/(8*π)) / (6*π*S)

theorem phase_space {S m : ℝ} (hs : 0<S) (hm : 0≤m) (ht : 4*m^2 ≤ S) (e : ℝ) (c : ℂ) :
    contribution e m S c = e^2/(12*π^2)*weight m S c := by
  rw [contribution,trace hs hm ht,weight]
  field_simp
  ring

/-- The extended positive sum also covers a divergent channel inventory. -/
theorem inclusive {ι : Type*} (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (c : ι → ℂ)
    {S : ℝ} (hs : 0<S) (e : ℝ) :
    (∑' i : {j // 4*(m j)^2 ≤ S}, ENNReal.ofReal (contribution e (m i) S (c i))) =
      ENNReal.ofReal (e^2/(12*π^2)) *
        ∑' i : {j // 4*(m j)^2 ≤ S}, ENNReal.ofReal (weight (m i) S (c i)) := by
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [phase_space hs (hm _) i.property,ENNReal.ofReal_mul (by positivity)]

theorem tail {ρ : Measure ℝ} {X : ℝ} (hx : 0<X)
    (h : Integrable (fun s => (X+s)⁻¹) ρ) :
    IntegrableOn (fun s => s⁻¹) (Set.Ici X) ρ := by
  apply (h.integrableOn.const_mul 2).mono' (by
    apply Measurable.aestronglyMeasurable;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hp := hx.trans_le hs
  rw [Real.norm_of_nonneg (by positivity)]
  field_simp
  linarith [show X≤s from hs]

end UV.VectorPair
