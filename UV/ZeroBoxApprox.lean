import UV.ZeroBoxBudget

/-! Uniform lattice corrections are stable under all finite products of charged components. The estimate is made before any soft zero is divided out. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {X : Type*} {n : ℕ} {F G : ℝ → X → ℂ} {f g : X → ℂ}

def Corrects (F : ℝ → X → ℂ) (f : X → ℂ) :=
  (∃ A : ℝ,0≤A ∧ ∀ x,‖f x‖≤A) ∧ ∀ n : ℕ,∃ C : ℝ,0≤C ∧
    ∀ d : ℝ,0<d → d≤1 → ∀ x,‖F d x-f x‖ ≤ C*d^n

theorem unchanged {A : ℝ} (ha : 0≤A) (h : ∀ x,‖f x‖≤A) :
    Corrects (fun _ => f) f :=
  ⟨⟨A,ha,h⟩,fun _ => ⟨0,le_rfl,fun _ _ _ _ => by simp⟩⟩

variable (h : Corrects F f) (k : Corrects G g)

include h in
theorem Corrects.bound :
    ∃ D : ℝ,0≤D ∧ ∀ d : ℝ,0<d → d≤1 → ∀ x,‖F d x‖≤D := by
  obtain ⟨A,hA,hb⟩ := h.1
  obtain ⟨B,hB,he⟩ := h.2 0
  refine ⟨A+B,by positivity,fun d hd hd' x => ?_⟩
  have hu := he d hd hd' x
  rw [pow_zero,mul_one] at hu
  linarith [hb x,norm_sub_norm_le (F d x) (f x)]

include h k in
theorem Corrects.mul :
    Corrects (fun d x => F d x*G d x) (fun x => f x*g x) := by
  obtain ⟨A,hA,hf⟩ := h.1
  obtain ⟨B,hB,hg⟩ := k.1
  obtain ⟨D,hD,hd⟩ := k.bound
  constructor
  · exact ⟨A*B,by positivity,fun x => by
      rw [norm_mul]
      exact mul_le_mul (hf x) (hg x) (norm_nonneg _) hA⟩
  intro n
  obtain ⟨U,hU,hu⟩ := h.2 n
  obtain ⟨W,hW,hw⟩ := k.2 n
  refine ⟨U*D+A*W,by positivity,fun d hp hs x => ?_⟩
  rw [show F d x*G d x-f x*g x = (F d x-f x)*G d x+f x*(G d x-g x) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (hu d hp hs x) (hd d hp hs x) (norm_nonneg _) (by positivity))
    (mul_le_mul (hf x) (hw d hp hs x) (norm_nonneg _) hA)).trans_eq (by ring)

include h k in
theorem Corrects.add :
    Corrects (fun d x => F d x+G d x) (fun x => f x+g x) := by
  obtain ⟨A,hA,hf⟩ := h.1
  obtain ⟨B,hB,hg⟩ := k.1
  refine ⟨⟨A+B,by positivity,fun x => (norm_add_le ..).trans (add_le_add (hf x) (hg x))⟩,?_⟩
  intro n
  obtain ⟨U,hU,hu⟩ := h.2 n
  obtain ⟨W,hW,hw⟩ := k.2 n
  refine ⟨U+W,by positivity,fun d hp hs x => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (hu d hp hs x) (hw d hp hs x))

include h in
theorem Corrects.comp {Y : Type*} (u : Y → X) :
    Corrects (fun d y => F d (u y)) (fun y => f (u y)) := by
  obtain ⟨A,hA,ha⟩ := h.1
  refine ⟨⟨A,hA,fun _ => ha _⟩,fun n => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.2 n
  exact ⟨C,hC,fun d hp hs _ => hc d hp hs _⟩

theorem finite_product {I : Type*} [Fintype I] (U : I → ℝ → X → ℂ) (u : I → X → ℂ)
    (h : ∀ i,Corrects (U i) (u i)) :
    Corrects (fun d x => ∏ i,U i d x) (fun x => ∏ i,u i x) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact unchanged (A:=1) zero_le_one (by simp)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

include h in
theorem Corrects.limit {d : ℕ → ℝ} (hd : ∀ i,0<d i) (hs : ∀ i,d i≤1)
    (ht : Tendsto d atTop (𝓝 0)) (x : ℕ → X) {z : ℂ}
    (hz : Tendsto (fun i => f (x i)) atTop (𝓝 z)) :
    Tendsto (fun i => F (d i) (x i)) atTop (𝓝 z) := by
  obtain ⟨C,_,hc⟩ := h.2 1
  have hh : Tendsto (fun i => F (d i) (x i)-f (x i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => hc (d i) (hd i) (hs i) (x i))
      (by simpa using ht.const_mul C)
  simpa only [sub_add_cancel,zero_add] using hh.add hz

end UV.BoxLimit