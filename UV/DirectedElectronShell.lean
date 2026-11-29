import UV.SectorPlaneStablePinch

/-! The numerator of the auxiliary O-QED line on a fixed sector plane.
The two characters use the same positive height and opposite imaginary
directions. The spin and photon prefactors of the line are external to
this numerator. -/

noncomputable section
open Filter Set UV.Carrier
open scoped Topology
namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E]

def oqedTimelikeNumerator (a M : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((a : ℂ)*((M : ℂ)-principalSqrt (((M^2 : ℝ) : ℂ)-z)))

def Plane.oqedDirectedNumerator (P : Plane E) (ε : Evolution) (h : Height) (a M w : ℝ) :
    QuotientCarrier := directed (oqedTimelikeNumerator a M (P.shiftedShellCoefficient ε h w))

theorem oqed_shell_analytic (a M : ℝ) {w : ℝ} (h : w < M^2) :
    AnalyticAt ℂ (oqedTimelikeNumerator a M) (w : ℂ) ∧
    oqedTimelikeNumerator a M w ≠ 0 := by
  have hpos : 0 < (((M^2 : ℝ) : ℂ)-(w:ℂ)).re := by
    rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]; exact sub_pos.mpr h
  have hs := principalSqrt_analyticOnNhd_rightHalfPlane _ hpos
  have hc : AnalyticAt ℂ (fun z : ℂ => ((M^2:ℝ):ℂ)-z) (w:ℂ) := analyticAt_const.sub analyticAt_id
  exact ⟨(analyticAt_cexp.comp (analyticAt_const.mul (analyticAt_const.sub (hs.comp hc)))),
    Complex.exp_ne_zero _⟩

/-- Both characters of the literal directed regulator. The root in the
positive character is taken on the side prescribed by the plane. -/
theorem Plane.oqed_numerator_characters (P : Plane E) (ε : Evolution) (h : Height) (a M w : ℝ) :
    quotientCharacterEquiv (P.oqedDirectedNumerator ε h a M w) =
      let z := Complex.exp ((a : ℂ)*((M : ℂ)-P.stableShellRoot ε h (w-M^2)))
      (z, star z) := by
  have he : ((M^2:ℝ):ℂ)-P.shiftedShellCoefficient ε h w =
      -(P.shiftedShellCoefficient ε h (w-M^2)) := by
    simp only [Plane.shiftedShellCoefficient,Complex.ofReal_sub]
    ring
  simp only [Plane.oqedDirectedNumerator,directed,AlgEquiv.apply_symm_apply,oqedTimelikeNumerator,he,Plane.stableShellRoot]

theorem Plane.oqed_numerator_boundary (P : Plane E) (ε : Evolution) (a M w : ℝ) :
    let z := Complex.exp ((a : ℂ)*((M : ℂ)-stableShellBoundaryRoot (P.eta ε) (w-M^2)))
    Tendsto (fun h : Height => quotientCharacterEquiv (P.oqedDirectedNumerator ε h a M w))
      poleBoundaryHeights (𝓝 (z,star z)) := by
  dsimp only
  have h := (P.stable_shell_root_tendsto ε (w-M^2)).const_sub (M : ℂ)
  have hlim := (Complex.continuous_exp.tendsto _).comp (h.const_mul (a : ℂ))
  exact (hlim.prodMk_nhds (continuous_star.continuousAt.tendsto.comp hlim)).congr
    (fun e => (P.oqed_numerator_characters ε e a M w).symm)

theorem Plane.oqed_shell_below_threshold (P : Plane E) (ε : Evolution) (a M w : ℝ)
    (hw : w ≤ M^2) :
    let f := (Real.exp (a*(M-Real.sqrt (M^2-w))) : ℂ)
    Tendsto (fun h : Height => quotientCharacterEquiv (P.oqedDirectedNumerator ε h a M w))
      poleBoundaryHeights (𝓝 (f,f)) := by
  have hroot : stableShellBoundaryRoot (P.eta ε) (w-M^2) = (Real.sqrt (M^2-w):ℂ) := by
    simp [stableShellBoundaryRoot,neg_sub,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hw)]
  simpa [hroot,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_sub,Complex.star_def,←Complex.exp_conj] using
    P.oqed_numerator_boundary ε a M w

theorem oqed_electron_weight_gt_one {a M w : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hw : 0 < w) : 1 < Real.exp (a*(M-Real.sqrt (M^2-w))) := by
  exact Real.one_lt_exp_iff.mpr (mul_pos ha (sub_pos.mpr ((Real.sqrt_lt' hM).mpr (by linarith))))

theorem Plane.oqed_photon_weight (P : Plane E) (ε : Evolution) (a M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun h : Height => quotientCharacterEquiv (P.oqedDirectedNumerator ε h a M 0))
      poleBoundaryHeights (𝓝 (1,1)) := by
  simpa [Real.sqrt_sq hM] using P.oqed_shell_below_threshold ε a M 0 (sq_nonneg _)

/-- Off the real analytic region the boundary carries the two conjugate
phases of the actual directed numerator. -/
theorem Plane.oqed_shell_above_threshold (P : Plane E) (ε : Evolution) (a M w : ℝ)
    (hw : M^2 < w) :
    let phase := Complex.I * ((a * P.eta ε * Real.sqrt (w-M^2) : ℝ) : ℂ)
    let C := (Real.exp (a*M) : ℂ)
    Tendsto (fun h : Height => quotientCharacterEquiv (P.oqedDirectedNumerator ε h a M w))
      poleBoundaryHeights (𝓝 (C*Complex.exp phase, C*Complex.exp (-phase))) := by
  have hroot : stableShellBoundaryRoot (P.eta ε) (w-M^2) =
      -Complex.I*(P.eta ε : ℂ)*(Real.sqrt (w-M^2) : ℂ) := by
    simp [stableShellBoundaryRoot,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hw.le)]
  have hsum : (a:ℂ)*((M:ℂ)-stableShellBoundaryRoot (P.eta ε) (w-M^2)) =
      ((a*M:ℝ):ℂ) + Complex.I*((a*P.eta ε*Real.sqrt (w-M^2):ℝ):ℂ) := by
    rw [hroot]
    push_cast
    ring
  simpa [hsum,Complex.exp_add,Complex.star_def,←Complex.exp_conj,Complex.ofReal_exp] using
    P.oqed_numerator_boundary ε a M w

end UV.SectorPlane
