import UV.CTFinishContacts

/-! The marked and unmarked ordered words form a differential algebra for translations of individual incident modes. Auxiliary parameters are frozen under these translations. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator
variable {Q I A B C : Type*} [MeasurableSpace Q] (τ : I → ℝ → Q → Q)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedSpace ℝ D] {n : ℕ}

def Varies (F : A → CTField Q D) : ℕ → CTField Q D → Prop
  | 0,f => CTCombination F f
  | n+1,f => CTCombination F f ∧ ∀ i,∃ g,Varies F n g ∧
      ∀ s x (t : ℝ),HasDerivAt (fun u => f (τ i u s) x) (g (τ i t s) x) t

variable {τ} {F : A → CTField Q D} {f g : CTField Q D}

theorem Varies.base (h : Varies τ F n f) : CTCombination F f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Varies.drop (h : Varies τ F (n+1) f) : Varies τ F n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    refine ⟨h.base,fun i => ?_⟩
    obtain ⟨k,hk,he⟩ := h.2 i
    exact ⟨k,ih hk,he⟩

theorem Varies.zero (τ : I → ℝ → Q → Q) (F : A → CTField Q D) (n : ℕ) :
    Varies τ F n (fun _ _ => 0) := by
  induction n with
  | zero => exact CTCombination.zero
  | succ n ih => exact ⟨.zero,fun _ => ⟨_,ih,fun _ _ t => hasDerivAt_const t _⟩⟩

theorem Varies.add (h : Varies τ F n f) (k : Varies τ F n g) :
    Varies τ F n (fun s x => f s x + g s x) := by
  induction n generalizing f g with
  | zero => exact h.base.add k.base
  | succ n ih =>
    refine ⟨h.base.add k.base,fun i => ?_⟩
    obtain ⟨l,hl,he⟩ := h.2 i
    obtain ⟨w,hw,hc⟩ := k.2 i
    exact ⟨_,ih hl hw,fun s x t => (he s x t).add (hc s x t)⟩

theorem Varies.scale [IsScalarTower ℝ ℂ D] (h : Varies τ F n f) {u : Q → ℂ} (hu : Measurable u)
    (hK : ∃ B,∀ s,‖u s‖≤B) (hs : ∀ i t s,u (τ i t s)=u s) :
    Varies τ F n (fun s x => u s • f s x) := by
  obtain ⟨B,hb⟩ := hK
  induction n generalizing f with
  | zero => exact h.base.scale u hu B hb
  | succ n ih =>
    refine ⟨h.base.scale u hu B hb,fun i => ?_⟩
    obtain ⟨l,hl,he⟩ := h.2 i
    refine ⟨_,ih hl,fun s x t => ?_⟩
    simp only [hs]
    exact (he s x t).const_smul _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem variable_product {M : A → CTField Q Mat} {N : B → CTField Q Mat}
    {L : C → CTField Q Mat} {f g : CTField Q Mat}
    (hf : Varies τ M n f) (hg : Varies τ N n g)
    (h : ∀ i j,CTCombination L (fun s x => M i s x*N j s x)) :
    Varies τ L n (fun s x => f s x*g s x) := by
  induction n generalizing f g with
  | zero => exact hf.base.mul hg.base h
  | succ n ih =>
    refine ⟨hf.base.mul hg.base h,fun i => ?_⟩
    obtain ⟨l,hl,he⟩ := hf.2 i
    obtain ⟨w,hw,hc⟩ := hg.2 i
    exact ⟨_,(ih hl hg.drop).add (ih hf.drop hw),fun s x t => (he s x t).mul (hc s x t)⟩

theorem variable_map {M : A → CTField Q Mat} {L : B → CTField Q Mat} {f : CTField Q Mat}
    (hf : Varies τ M n f) (j : A → B) (hj : ∀ a,M a=L (j a)) :
    Varies τ L n f := by
  induction n generalizing f with
  | zero => exact hf.base.map j hj
  | succ n ih =>
    refine ⟨hf.base.map j hj,fun i => ?_⟩
    obtain ⟨l,hl,he⟩ := hf.2 i
    exact ⟨l,ih hl,he⟩

end UV.BoxLimit