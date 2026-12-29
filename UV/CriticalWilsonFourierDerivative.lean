import UV.CriticalWilsonPeriodTest

/-! A period cell translation differentiates the coefficient without boundary terms. Each derivative in a unit direction supplies its actual geometric Fourier component. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.HeatLinkMaxwell UV.ContinueCurvatureModes UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace Classical
local notation "V" => OSFourSpace
variable (D:ChordFrame)
namespace Modes
local notation "λD" => HeatLinkMarks.cellVolume D.basis
variable {D} {f:V→ℂ} (h:Smooth D f)

theorem character_change (q u:V):
    HasDerivAt (fun t:ℝ=>phase q (-(t • u))) (-(⟪u,q⟫:ℂ)*Complex.I) 0:=by
  have d:=((((hasDerivAt_id' (0:ℝ)).mul_const ⟪u,q⟫).neg.ofReal_comp).mul_const Complex.I).cexp
  simpa [phase,inner_neg_left,real_inner_smul_left] using d

include h

theorem Smooth.shifted (u:V) (k:TorusMode):
    HasDerivAt (fun t:ℝ=>∫ x,phase (D.mom k) x*f (x+t • u) ∂λD)
      (coeff D (direction f u) k) 0:=by
  let R (t:ℝ) (x:V):=phase (D.mom k) x*direction f u (x+t • u)
  obtain ⟨M,_,b⟩:=(h.dir u).sup
  have d (x:V) (t:ℝ):HasDerivAt (fun s:ℝ=>phase (D.mom k) x*f (x+s • u)) (R t x) t:=
    (((h.cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (Chord.velocity x u t))).const_mul _
  have hd (x:V) (t:ℝ):‖R t x‖≤M:=by
    rw [show R t x=phase (D.mom k) x*direction f u (x+t • u) from rfl,norm_mul,phase_norm,one_mul]
    exact b _
  have w:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun (t:ℝ) (x:V)=>phase (D.mom k) x*f (x+t • u)) (F':=R)
    (x₀:=0) (bound:=fun _=>M) zero_lt_one
    (.of_forall fun t=>(h.finite (t • u) k).aestronglyMeasurable) (h.finite ((0:ℝ) • u) k)
    ((h.dir u).finite ((0:ℝ) • u) k).aestronglyMeasurable
    (.of_forall fun x t _=>hd x t) (integrable_const _) (.of_forall fun x t _=>d x t)).2
  simpa only [R,zero_smul,add_zero,coeff] using w

theorem Smooth.multiply (u:V) (k:TorusMode):
    |⟪u,D.mom k⟫| * ‖coeff D f k‖=‖coeff D (direction f u) k‖:=by
  have d:=h.shifted u k
  simp_rw [fun t:ℝ=>h.moved (t • u) k] at d
  rw [d.unique ((character_change (D.mom k) u).mul_const (coeff D f k))]
  simp

theorem Smooth.uniform (u:V) (n:ℕ):
    ∃ C:ℝ,0≤C ∧ ∀ k:TorusMode,|⟪u,D.mom k⟫|^n*‖coeff D f k‖≤C:=by
  induction n generalizing f with
  | zero=>
    obtain ⟨M,m,b⟩:=h.sup
    refine ⟨M*(λD).real univ,by positivity,fun k=>?_⟩
    rw [pow_zero,one_mul,coeff]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x=>by
      rw [norm_mul,phase_norm,one_mul]
      exact b _)
  | succ n ih=>
    obtain ⟨C,c,b⟩:=ih (h.dir u)
    exact ⟨C,c,fun k=>by rw [pow_succ,mul_assoc,h.multiply];exact b k⟩

end Modes
end UV.CriticalWilson
