import UV.OperationalComplete

/-! Distinguish a native line expressed in routed coordinates from a freshly assigned running unit at the cut arrow. The distinction is real even though the replacement removes both factors. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


theorem arrow_twice (ε : Evolution) (q : MassiveMomentum) :
    cutArrow ε (cutArrow ε q) = q := by
  rcases cut_arrow_is_identity_or_negation ε with he | he <;> simp [he]

theorem arrow_regular (ε : Evolution) {q : MassiveMomentum} (hq : q.1 ≠ 0) :
    (cutArrow ε q).1 ≠ 0 := by
  cases ε <;> simp [cutArrow,evolutionSign,hq]

theorem arrow_axialSign (ε : Evolution) {q : MassiveMomentum} (hq : q.1 ≠ 0) :
    axialSign (cutArrow ε q).1 = evolutionSign ε * axialSign q.1 := by
  cases ε <;> simp [cutArrow,evolutionSign,axialSign_neg hq]

theorem arrow_square (ε : Evolution) (q : MassiveMomentum) :
    shellSquare (cutArrow ε q).1 (cutArrow ε q).2 = shellSquare q.1 q.2 := by
  cases ε <;> simp [cutArrow,evolutionSign,shellSquare]

theorem Plane.running_pullback [NormedSpace ℝ E] (d : Plane E) (ε : Evolution)
    {k : MassiveMomentum} (hk : k.1 ≠ 0) :
    (d.runningUnit _ (arrow_regular ε hk) : E) =
      evolutionSign ε • (d.runningUnit _ hk : E) := by
  simp only [runningUnit,arrow_axialSign ε hk,smul_smul]

theorem Plane.pulled_tag (d : Plane E) (ε : Evolution) {k : MassiveMomentum} (hk : k.1 ≠ 0) :
    d.eta ε * axialSign (cutArrow ε k).1 = sectorSign d.s * axialSign k.1 := by
  rw [Plane.eta,arrow_axialSign ε hk]
  cases ε <;> simp [evolutionSign]

theorem Plane.pulled_line (d : Plane E) (ε : Evolution) (h : Height) (φ : ℂ → ℂ)
    (a m : ℝ) {k : MassiveMomentum} (hk : k.1 ≠ 0) :
    d.scalarLine ε h φ a m (cutArrow ε k).1 (cutArrow ε k).2 (arrow_regular ε hk) =
      directed (Complex.I * ((sectorSign d.s * axialSign k.1 : ℝ) : ℂ) *
        d.rawWeight ε φ a m h k) := by
  rw [scalarLine,d.pulled_tag ε hk,arrow_square,d.pole_inverse_complex]
  simp only [←directed_mul,rawWeight,d.pole_coefficient_eq_inv,scalarKernelReadout,
    shiftedShellCoefficient,massiveD,mul_assoc]

theorem Plane.native_tags (d : Plane E) (ε : Evolution) (m : ℝ) (p : Spatial)
    (hp : 0 < shellFrequency m p) :
    let k := cutArrow ε (d.physicalShellPoint m p)
    d.eta ε * axialSign (cutArrow ε k).1 = evolutionSign ε ∧
    sectorSign d.s * (d.eta ε * axialSign (cutArrow ε k).1) = d.eta ε ∧
    d.eta ε * axialSign k.1 = 1 := by
  let k := cutArrow ε (d.physicalShellPoint m p)
  have hk : k.1 ≠ 0 := by
    have e : d.eta ε * k.1 = shellFrequency m p := (d.routed_shell_invariants ε m p hp).2.1
    exact right_ne_zero_of_mul (e.trans_ne hp.ne')
  dsimp only
  rw [d.pulled_tag ε hk,(d.routed_shell_invariants ε m p hp).2.2]
  simp [Plane.eta,←mul_assoc,←pow_two]
  cases d.s <;> cases ε <;> norm_num [sectorSign,evolutionSign]

theorem Plane.native_integral (d : Plane E) (ε : Evolution) (φ : ℂ → ℂ)
    (a m : ℝ) (f : RawProbe) (h : Height)
    (hi : Integrable (fun q => runningAxialTest (f ∘ cutArrow ε) q * d.rawWeight ε φ a m h q)) :
    d.scalarLinePairing ε h φ a m f =
      directed (Complex.I * (sectorSign d.s : ℂ) *
        d.extractedResolventPair ε h φ a m (runningAxialTest (f ∘ cutArrow ε))) := by
  change (∫ q, d.testLine ε φ a m f h q) = _
  let c := Complex.I * (sectorSign d.s : ℂ)
  have ht : (fun q => d.testLine ε φ a m f h (cutArrow ε q)) =ᵐ[volume]
      fun q => directed (c * (runningAxialTest (f ∘ cutArrow ε) q * d.rawWeight ε φ a m h q)) := by
    filter_upwards [real_axial_nonzero_ae] with q hq
    simp only [Plane.testLine,dif_pos (arrow_regular ε hq),d.pulled_line ε h φ a m hq,
      ←directed_mul,runningAxialTest,Complex.ofReal_mul,Function.comp_apply,c]
    congr 1
    ring
  rw [← (cut_arrow_preserves_volume ε).integral_comp (cut_arrow_measurableEmbedding ε)
    (d.testLine ε φ a m f h),integral_congr_ae ht,directed_integral (hi.const_mul c),integral_const_mul]
  rfl

end UV.SectorPlane
