import UV.ZeroShiftReindex

/-! Ordinary spin traces on the two neighbouring reciprocal
grids. The twist and the reference shift are moved together. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

def comparison (m : ℝ) (k : TorusMode) :=
  (block D hs a e ha k k * freeDiracPropagator m (D.mom k)).trace

def TraceBudget (f : TorusMode → ℂ) (C : ℝ) : Prop :=
  Summable f ∧ ‖∑' k, f k‖ ≤ C

theorem trace_sub {f g : TorusMode → ℂ} {C B : ℝ}
    (hf : TraceBudget f C) (hg : TraceBudget g B) :
    TraceBudget (fun k => f k-g k) (C+B) :=
  ⟨hf.1.sub hg.1,by rw [hf.1.tsum_sub hg.1]; exact (norm_sub_le _ _).trans (add_le_add hf.2 hg.2)⟩

theorem trace_add {f g : TorusMode → ℂ} {C B : ℝ}
    (hf : TraceBudget f C) (hg : TraceBudget g B) :
    TraceBudget (fun k => f k+g k) (C+B) :=
  ⟨hf.1.add hg.1,by rw [hf.1.tsum_add hg.1]; exact (norm_add_le _ _).trans (add_le_add hf.2 hg.2)⟩

theorem comparison_bound {m : ℝ} (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ (h : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
      {A : V → V} (ha : ContDiff ℝ ∞ A), LatticePeriodic D.basis A →
      TraceBudget (comparison D h a e ha.continuous m) (B/σ^4) := by
  obtain ⟨T,hT,bd⟩ := relative_chord_trace_sum D hm
  refine ⟨T+T,by positivity,?_⟩
  intro σ h a e A hA hp
  let f := fun r k => ∑ i : Fin 4,
    relativeSpinMatrix D h 1 m (phaseField_cont a r hA.continuous) (i,k) (i,k)
  have H (r : ℝ) : TraceBudget (f r) (T/σ^4) := by
    have hu : ContDiff ℝ ∞ (phaseField a r A) := contDiff_const.add (contDiff_const.smul hA)
    have s := relative_chord_smooth_diagonal D hm h hu (phaseField_periodic D a r hp) 1
    exact ⟨s,bd σ h 1 hu.continuous s⟩
  have eq : comparison D h a e hA.continuous m = fun k => f e k - f 0 k := by
    funext k
    rw [comparison,block,sub_mul,Matrix.trace_sub]
    rfl
  rw [eq,add_div]
  exact trace_sub (H e) (H 0)

def neighbor (m : ℝ) (k : TorusMode) :=
  (block D hs a e ha k k * freeDiracPropagator m (D.mom k+a+a)).trace

theorem neighbor_bound {m T : ℝ} (l : TorusMode) (hl : D.mom l = a+a)
    (H : TraceBudget (comparison D hs (a-D.mom l) e ha m) T) :
    TraceBudget (neighbor D hs a e ha m) T := by
  let f := comparison D hs (a-D.mom l) e ha m
  have eq : neighbor D hs a e ha m = f ∘ Equiv.addRight l := by
    funext k
    change _ = comparison D hs (a-D.mom l) e ha m (k+l)
    rw [neighbor,comparison,diagonal_reindex,FlatPhoton.momentum_add,hl,add_assoc]
  rw [eq]
  exact ⟨(Equiv.addRight l).summable_iff.mpr H.1,by simp only [Function.comp_apply]; rw [(Equiv.addRight l).tsum_eq f]; exact H.2⟩

end UV.RelativeSpectrum.Twist