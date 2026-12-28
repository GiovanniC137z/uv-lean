import UV.ZeroBoxChainRule
import UV.ZeroBoxUniform
import UV.CTRootedGraph

/-! Uniform disappearance of all nonzero spatial winding corrections. The theorem applies to the unmodified rooted coefficient at every fixed finite contact order. The continuous geometric-time momentum is integrated, never rounded. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped SchwartzMap Matrix.Norms.L2Operator
variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

variable [Nonempty ι] (H : RootedHopping ι) {m : ℝ} (hm : 0<m)
  {r : Q → ℝ} (hr : ∀ s,|r s|≤1) {F : CTField Q ℂ}

include hm hr

theorem raw_control (h : CTCombination (ctLoop H m r) F) :
    ∃ A : ℝ,∀ s,Raw A (F s) := by
  induction h with
  | zero =>
    exact ⟨0,fun _ => ⟨measurable_const,by simp,by simp,fun _ _ _ _ => by simp,
      fun _ => 0,by simp,by simp,by simp⟩⟩
  | atom w =>
    obtain ⟨A,hA⟩ := word_bound H hm w
    exact ⟨A,fun s => hA _ (hr s) s⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨A,hA⟩ := h₁
    obtain ⟨B,hB⟩ := h₂
    exact ⟨A+B,fun s => (hA s).plus (hB s)⟩
  | scale u hu K hK _ ih =>
    obtain ⟨A,hA⟩ := ih
    exact ⟨K*A,fun s => (hA s).scale (hK s)⟩

theorem jet_control (h : CTCombination (ctLoop H m r) F) (n : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ s,Depth n A (freq (F s)) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨A,hA⟩ := raw_control H hm hr h
    exact ⟨max 0 A,le_max_left _ _,fun s =>
      (show Depth 0 A (freq (F s)) from (hA s).sampled).mono (le_max_right _ _)⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := raw_control H hm hr h
    choose g hg he using fun i => loop_derivative (axis i) H hm r h
    choose B hb hB using fun i => ih (hg i)
    let C := max 0 A + ∑ i,B i
    have hs := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hb i)
    have hC : A≤C := (le_max_right _ _).trans (le_add_of_nonneg_right hs)
    refine ⟨C,add_nonneg (le_max_left _ _) hs,fun s => ?_⟩
    have hy : Depth 0 A (freq (F s)) := (hA s).sampled
    refine ⟨(hy.mono hC).base,fun i => ?_⟩
    obtain ⟨_,hD⟩ := raw_control H hm hr (hg i)
    have hu : B i ≤ C := (Finset.single_le_sum (f:=B) (fun j _ => hb j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (le_max_left _ _))
    exact ⟨_,(hA s).continuous_slope (hD s) i (he i s),(hB i s).mono hu⟩

def boxIntegral (d : ℝ) (T : RootMomentum → ℂ) := sumAt d (freq T) 0

theorem winding (h : CTCombination (ctLoop H m r) F) (n : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ d : ℝ,0<d → d≤1 → ∀ s,
      boxIntegral d (F s) = d^3 • (∑' k : Mode,∫ t : ℝ,F s (t,node d k)) ∧
      ‖boxIntegral d (F s) - ∫ x,F s x‖ ≤ A*d^n := by
  obtain ⟨A,hA,hF⟩ := jet_control H hm hr h n
  obtain ⟨_,hf⟩ := raw_control H hm hr h
  refine ⟨(2*A)*3^n,by positivity,fun d hd hd' s => ?_⟩
  have he := quadrature hd hd' (hF s) 0
  constructor
  · have hi := ((hF s).base.1.grid d hd hd' 0).1
    simp only [boxIntegral,sumAt,add_zero]
    simp only [add_zero] at hi
    exact floor_sum hd _ hi
  have ht : (∫ x,F s x)=∫ p,freq (F s) p := integral_prod_symm _ (hf s).joint
  rw [ht]
  exact he.trans_eq (by rw [mul_pow,←mul_assoc])

omit hr in
theorem bare_winding {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]
    (U : CTRootedSource Q P K) (hr' : Measurable r) (hr'' : ∀ s,r s∈Icc (0:ℝ) 1)
    (us : List P) (k : K) (X : ThinCurrentPlane) (n : ℕ) :
    let T := fun s x => U.bareCoefficient H m us k X s x (r s)
    ∃ A : ℝ,0≤A ∧ ∀ d : ℝ,0<d → d≤1 → ∀ s,
      boxIntegral d (T s) = d^3 • (∑' j : Mode,∫ t : ℝ,T s (t,node d j)) ∧
      ‖boxIntegral d (T s) - ∫ x,T s x‖ ≤ A*d^n := by
  intro T
  exact winding H hm (r:=r) (fun s => by rw [abs_of_nonneg (hr'' s).1]; exact (hr'' s).2)
    (U.bare_words H hm hr' hr'' us k X) n

end UV.BoxLimit