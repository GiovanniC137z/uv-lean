import UV.OpticalEndpointFormPerturb
import UV.NeutralTipCoulombForm

/-! Compact radial tests with finite-dimensional range in the diagonal core. No photon, occupation or spatial cutoff is fixed on the space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}


abbrev interval : Set ℝ := Ioo 0 1
abbrev dr : Measure ℝ:=volume.restrict interval
instance dr_finite : IsFiniteMeasure dr:=by
  constructor
  rw [Measure.restrict_apply_univ,Real.volume_Ioo];exact ENNReal.ofReal_lt_top

def scalarTest (f:ℝ→ℂ) := ContDiff ℝ ∞ f ∧ tsupport f⊆interval
def radialCore (V:Type) [AddCommGroup V] [Module ℂ V]:Submodule ℂ (ℝ→V):=
  Submodule.span ℂ {x|∃ (f:ℝ→ℂ) (v:V),scalarTest f ∧ x=fun r=>f r • v}
abbrev C (V:Type) [AddCommGroup V] [Module ℂ V]:=↥(radialCore V)

def tensor {f:ℝ→ℂ} (h:scalarTest f) (v:V):C V:=⟨fun r=>f r • v,Submodule.subset_span ⟨_,_,h,rfl⟩⟩

def wave (π₀:V→ₗ[ℂ] S) (x:C V) (r:ℝ):=π₀ (x.val r)

theorem wave_smooth (π₀:V→ₗ[ℂ] S) (x:C V) : ContDiff ℝ ∞ (wave π₀ x):=by
  unfold wave
  rcases x with ⟨x,hx⟩
  dsimp only
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨f,v,a,rfl⟩:=h
    simp only [map_smul]
    let L:ℂ→L[ℝ] S:=((ContinuousLinearMap.id ℂ ℂ).smulRight (π₀ v)).restrictScalars ℝ
    exact L.contDiff.comp a.1
  | zero=>simp only [Pi.zero_apply,map_zero];exact contDiff_const
  | add _ _ _ _ hx hy=>simp only [Pi.add_apply,map_add];exact hx.add hy
  | smul c _ _ h=>simp only [Pi.smul_apply,map_smul];exact h.const_smul c

theorem core_support (x:C V) : tsupport x.val⊆interval:=by
  rcases x with ⟨x,hx⟩
  dsimp only
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨f,v,a,rfl⟩:=h
    exact ((tsupport_smul_subset_left f (fun _=>v)).trans a.2)
  | zero=>simp [tsupport,Function.support]
  | add _ _ _ _ hx hy=>exact tsupport_add.trans (union_subset hx hy)
  | smul c x _ h=>exact (tsupport_smul_subset_right (fun _=>c) x).trans h

theorem core_compact (x:C V) : IsCompact (tsupport x.val):=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((core_support x).trans Ioo_subset_Icc_self)

theorem wave_support (π₀:V→ₗ[ℂ] S) (x:C V) : tsupport (wave π₀ x)⊆interval:=by
  refine Subset.trans (closure_mono ?_) (core_support x)
  exact fun r h a=>h (by rw [wave,a,map_zero])

theorem wave_deriv (π₀:V→ₗ[ℂ] S) (x:C V) (r:ℝ) :
    HasDerivAt (wave π₀ x) (deriv (wave π₀ x) r) r :=
  ((wave_smooth π₀ x).differentiable (by simp) r).hasDerivAt

end UV.WilsonForm
