import UV.OpticalEndpointFormStanding

/-! The Wilson chord is a square-summable Maxwell current. All radii and pairs of lifted points use one jointly measurable process. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
namespace Band
variable {cal:Bool} (M:Model cal)

def unitBasis:HilbertBasis MaxwellMode ℝ PhotonSpace:=⟨LinearIsometryEquiv.refl ℝ _⟩

theorem unit_coord (j:MaxwellMode) (v:PhotonSpace):coord unitBasis v j=v j:=by
  have a:unitBasis j=lp.single 2 j (1:ℝ):=by rw [←unitBasis.repr_symm_single];rfl
  rw [coord,a,lp.inner_single_left]
  simp

theorem line_m (n:LiftIndex) (j:MaxwellMode) :
    Measurable (fun z:ℝ × Address=>line M z.1 z.2 n j):=by
  have a:Measurable (fun r=>amplitude M r j.2):=by
    simp only [amplitude,UV.NeutralTipMaxwell.weight,if_neg j.2.property]
    have q:=radius_m M
    fun_prop
  have k:Measurable (fun z:ℝ × Address=>M.cord z.2.2.1 z.2.2.2 n):=
    (measurable_snd.snd.snd.sub measurable_snd.snd.fst).add measurable_const
  have b:= (M.flatMean_c j.2.val).measurable.comp (measurable_snd.snd.fst.prodMk k)
  exact (a.comp measurable_fst).mul ((((continuous_const (y:=(polarization M j).val)).inner (𝕜:=ℝ) continuous_id).measurable.comp k).mul
    ((Complex.continuous_re.measurable.comp b).add (Complex.continuous_im.measurable.comp b)))

theorem process (n:LiftIndex):
    ∃ G:(ℝ × Address) × Waves→ℝ,Measurable G ∧ ∀ z:ℝ × Address,
      (fieldVar unitBasis (lineVector M z.1 z.2 n):Waves→ℝ) =ᵐ[white MaxwellMode] fun x=>G (z,x):=by
  refine measure_process unitBasis (fun z:ℝ × Address=>lineVector M z.1 z.2 n) ?_
  intro i
  simp_rw [unit_coord]
  exact line_m M n i

end Band

end UV.WilsonForm
