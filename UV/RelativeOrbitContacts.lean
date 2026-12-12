import UV.RelativeOrbitIntegral
import UV.ContinueTwoBandFourierLink
/-! The zero index denotes a density vertex. A positive index denotes
that many spatial Fourier marks on a single straight Wilson hop. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} (q : ι → P) (d : ι → ℕ) (u : ∀ i, Fin (d i) → UnitVector Spatial)
  (b : ι → Spatial) (p : ∀ i, Fin (d i) → Spatial) {m σ : ℝ} (g : ℝ)

def amplitude (σ : ℝ) (i : ι) (k : Spatial) : ℂ :=
  twoBandGaussianWilsonMark g σ (u i) (b i) (p i) k
def contact (σ : ℝ) (i : ι) (k : Spatial) : B :=
  if d i = 0 then 1 else amplitude d u b p g σ i k • twoBandMix
def onsite (i : ι) (_ : P) : B := if d i = 0 then 1 else 0

theorem physical_contact (hσ : 0<σ) (i : ι) (hi : d i ≠ 0) (k : Spatial) :
    contact d u b p g σ i k =
      (∫ z, twoBandFourierLinkKernel g σ (u i) (b i) (p i) k z) • twoBandMix := by
  rw [twoBand_fourier_link_eq_gaussian_wilson_mark g hσ]
  simp [contact,hi,amplitude]

structure Budget (σ C : ℝ) : Prop where
  pos : 0 ≤ C
  meas : ∀ i, Measurable (contact d u b p g σ i)
  cap : ∀ i k, ‖contact d u b p g σ i k‖ ≤ C
  marked : ∀ i, d i ≠ 0 → Integrable (fun k => ‖contact d u b p g σ i k‖) ∧
    (∫ k, ‖contact d u b p g σ i k‖) ≤ C
  single : ∀ i, Measurable (amplitude d u b p g σ i) ∧ ∀ k, ‖amplitude d u b p g σ i k‖ ≤ C

theorem budget [Fintype ι] (hσ : 0<σ) :
    ∃ C : ℝ, ∀ u b p, Budget d u b p g σ C := by
  classical
  choose A D hA hD h using fun i => twoBand_gaussian_wilson_marks g hσ (d i)
  let L := ∑ i, (A i + D i)
  have hL (i) : A i + D i ≤ L :=
    single_le_sum (f:=fun j => A j + D j) (fun j _ => add_nonneg (hA j) (hD j)) (mem_univ i)
  have hpos : 0 ≤ L := sum_nonneg fun j _ => add_nonneg (hA j) (hD j)
  refine ⟨1+L,?_⟩
  intro u b p
  have hh (i) := h i (u i) (b i) (p i)
  have hm (i) : Measurable (amplitude d u b p g σ i) :=
    Complex.continuous_ofReal.measurable.comp (hh i).1
  have ha (i k) : ‖amplitude d u b p g σ i k‖ ≤ 1+L := by
    rw [amplitude,Complex.norm_real]
    exact ((hh i).2.2.1 k).trans (by linarith [hL i,hD i])
  refine ⟨by positivity,?_,?_,?_,fun i => ⟨hm i,ha i⟩⟩
  · intro i
    change Measurable (fun k => contact d u b p g σ i k)
    by_cases hi : d i = 0
    · simp [contact,hi]
    · simpa only [contact,if_neg hi] using (hm i).smul (measurable_const (a:=twoBandMix))
  · intro i k
    by_cases hi : d i = 0
    · simp [contact,hi,hpos]
    · simpa only [contact,if_neg hi,norm_smul,twoBand_mix_norm,mul_one] using ha i k
  · intro i hi
    simp only [contact,if_neg hi,norm_smul,twoBand_mix_norm,mul_one,amplitude,Complex.norm_real]
    exact ⟨(hh i).2.1.norm,(hh i).2.2.2.trans (by linarith [hL i,hA i])⟩

def physical (m σ : ℝ) :=
  word q (liftV (contact d u b p g σ)) (onsite d) m g σ

theorem contact_word (i : ι) (hi : d i ≠ 0) (m σ : ℝ) (l : List ι) (hl : i ∈ l) :
    physical q d u b p g m σ l = fun x =>
      (walk q (insert (liftV (contact d u b p g σ)) m g σ) l x).trace := by
  funext x
  unfold physical word
  rw [kill q (insert (onsite d) m 0 σ) l hl (fun y => by simp [insert,onsite,hi]),trace_zero,sub_zero]

def wordBound (m g σ C : ℝ) (n : ℕ) :=
  let H := ∫ k, |twoBandSpatialHop g σ k|
  max (2 * (max 1 m⁻¹)^n * n * (Real.pi / m) * H)
    (max (2*C*((Real.pi/m)*H)) (2*(m⁻¹)^(n-2) * (Real.pi/m*C^n)))

theorem physical_bound (hm : 0<m) (hσ : 0<σ) {C : ℝ} (h : Budget d u b p g σ C)
    (l : List ι) :
    Integrable (physical q d u b p g m σ l) ∧
    (∫ x, ‖physical q d u b p g m σ l x‖) ≤ wordBound m g σ C l.length := by
  by_cases ht : ∀ i ∈ l, d i = 0
  · unfold physical
    rw [temporal_word q m g σ l (fun i hi x => by simp [liftV,onsite,contact,ht i hi])]
    obtain ⟨ha,hb⟩ := twoBand_relative_word_integrable hm hσ g l.length
      (fun j => (shift q (l.take j)).1) (fun j => (shift q (l.take j)).2)
    exact ⟨ha,hb.trans (le_max_left _ _)⟩
  push_neg at ht
  obtain ⟨i,hi,hne⟩ := ht
  rw [contact_word q d u b p g i hne m σ l hi]
  have hc := spatial_cost q h.pos h.cap h.meas l hi (h.marked i hne).1 (h.marked i hne).2
  cases l with
  | nil => simp at hi
  | cons j l =>
    cases l with
    | nil =>
      obtain rfl : i = j := by simpa using hi
      have hs := single_bound hm hσ g _ (h.single i).1 (h.single i).2
      simp only [walk,insert,liftV,contact,if_neg hne,mul_one,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
      exact ⟨hs.1,hs.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    | cons k l =>
      have hs := mixed_bound q hm g σ h.meas j k l hc.1 hc.2
      exact ⟨hs.1,hs.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end UV.SectorPlane.RelativeOrbit
