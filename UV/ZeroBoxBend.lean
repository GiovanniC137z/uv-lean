import UV.ZeroBoxFamily
import UV.ZeroBoxWilsonLine

/-! Freeze the fraction variables of each chord. Each routed spatial coordinate and each translated carrier is then affine in every independent incident coordinate. The coefficients can vary over the full fraction cube. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped SchwartzMap Matrix.Norms.L2Operator
variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable {I : Type*} {τ : I → ℝ → Q → Q} (H : RootedHopping ι)
  {m : ℝ} (hm : 0<m) {r : Q → ℝ} (hr : ∀ i t s,r (τ i t s)=r s)

def Routed {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (τ : I → ℝ → Q → Q) (b : Q → D) (U : D → Prop) :=
  ∀ i,∃ (v : D) (c : Q → ℝ),U v ∧ Measurable c ∧ (∃ B,∀ s,‖c s‖≤B) ∧
    (∀ j t s,c (τ j t s)=c s) ∧ ∀ t s,b (τ i t s)=b s+(t*c s) • v

def HopAffine (τ : I → ℝ → Q → Q) (w : RootWilsonRoute Q) :=
  Routed τ w.base (fun v => ‖v‖=1) ∧
    ∀ k i t s,w.photon k (τ i t s)=w.photon k s

def CarrierAffine (τ : I → ℝ → Q → Q) (j : RootCarrierRoute Q) :=
  Routed τ j.shift (fun _ => True)

theorem more_affine {w : RootWilsonRoute Q} (h : HopAffine τ w) (v : UnitVector Spatial) :
    HopAffine τ (more w v) := by
  refine ⟨h.1,?_⟩
  intro k i t s
  cases k using Fin.cases with
  | zero => rfl
  | succ j => simpa only [more,Fin.cons_succ] using h.2 j i t s

theorem root_varies (n : ℕ) {w : RootWilsonRoute Q} (h : HopAffine τ w) :
    Varies τ (ctRoot H) n (ctRoot H w) := by
  induction n generalizing w with
  | zero => exact CTCombination.atom w
  | succ n ih =>
    refine ⟨.atom w,fun i => ?_⟩
    obtain ⟨v,c,hv,hc,hb,hs,he⟩ := h.1 i
    let u : UnitVector Spatial := ⟨v,hv⟩
    let g : Q → ℂ := fun s => c s
    have hbg : ∃ B,∀ s,‖g s‖≤B := by
      simpa only [g,Complex.norm_real] using hb
    have hg := (ih (more_affine h u)).scale
      (u:=g) (Complex.continuous_ofReal.measurable.comp hc) hbg
      (fun j t s => congrArg Complex.ofReal (hs j t s))
    refine ⟨_,hg,?_⟩
    intro s x t
    have ht (W : RootWilsonRoute Q) (hw : ∀ k b,W.photon k (τ i b s)=W.photon k s)
        (he' : W.base=w.base) (b : ℝ) :
        ctRoot H W (τ i b s) x = W.value H.symbol s (x.2+(b*c s) • u.val) := by
      simp only [ctRoot,RootWilsonRoute.value,gradedWilsonMark,he',he,hw]
      apply integral_congr_ae
      filter_upwards with z
      congr 2
      change x.2+(w.base s+(b*c s) • v+_)=x.2+(b*c s) • v+(w.base s+_)
      abel
    have hu := (along_wilson w H.symbol s u x.2 (t*c s)).scomp t
      ((hasDerivAt_id t).mul_const (c s))
    simp only [ht w (fun _ _ => h.2 _ _ _ _) rfl,
      ht (more w u) (fun _ _ => (more_affine h u).2 _ _ _ _) rfl,g,hs,Complex.coe_smul]
    simpa only [Function.comp_def,id_eq,one_mul] using hu

include hm hr in
theorem carrier_varies (n : ℕ) {w : RootCarrierRoute Q} (h : CarrierAffine τ w) :
    Varies τ (ctCarrier H m r) n (ctCarrier H m r w) := by
  induction n generalizing w with
  | zero => exact CTCombination.atom w
  | succ n ih =>
    refine ⟨.atom w,fun i => ?_⟩
    obtain ⟨v,c,_,hc,hb,hs,he⟩ := h i
    let J : RootCarrierRoute Q := {w with directions:=v::w.directions}
    let g : Q → ℂ := fun s => c s
    have hbg : ∃ B,∀ s,‖g s‖≤B := by
      simpa only [g,Complex.norm_real] using hb
    have hg := (ih (w:=J) h).scale
      (u:=g) (Complex.continuous_ofReal.measurable.comp hc) hbg
      (fun j t s => congrArg Complex.ofReal (hs j t s))
    refine ⟨_,hg,?_⟩
    intro s x t
    have hd := ((RootedInverseWord.jet H w.directions).derivative H hm (r s)
      (x+w.shift s) v (t*c s)).scomp t ((hasDerivAt_id t).mul_const (c s))
    simpa only [ctCarrier,RootCarrierRoute.value,J,hr,he,g,hs,Complex.coe_smul,
      H.actual_jet hm,RootedInverseWord.jet,Function.comp_def,id_eq,one_mul,add_assoc] using hd

end UV.BoxLimit