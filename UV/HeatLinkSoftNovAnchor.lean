import UV.HeatLinkSoftNovClosed
import UV.ContinueWilsonPolygonCurrent

/-! An anchored continuum straight link with a unit plane polarization.
The low-momentum insertion subtracts the constant value of the probe at
the diagonal anchor. No periodic gauge transformation is used. -/
noncomputable section
namespace UV.HeatLinkMarks
open MeasureTheory Set Real UV.SectorPlane
open scoped RealInnerProductSpace

/-- Uniform phase increment estimate at any anchor in the common chart. -/
theorem anchored_wave_increment (p x y : OSFourSpace) :
    ‖thinPlaneWave p y-thinPlaneWave p x‖ ≤ ‖p‖*‖y-x‖ := by
  have he : thinPlaneWave p y = thinPlaneWave p x * thinPlaneWave p (y-x) := by
    calc
      thinPlaneWave p y = thinPlaneWave p (x+(y-x)) := by congr 1; abel
      _ = _ := by simp only [thinPlaneWave,inner_add_right,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [he,show thinPlaneWave p x * thinPlaneWave p (y-x)-thinPlaneWave p x =
    thinPlaneWave p x*(thinPlaneWave p (y-x)-1) by ring,norm_mul,wilson_wave_norm,one_mul]
  exact wilson_plane_wave_soft p (y-x)

private theorem segment_distance (x y z : OSFourSpace) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(y+t • (z-y))-x‖ ≤ ‖y-x‖ + ‖z-x‖ := by
  have hv : y+t • (z-y)-x = (1-t) • (y-x)+t • (z-x) := by module
  rw [hv]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1]))
    (mul_le_of_le_one_left (norm_nonneg _) ht.2)

/-- Scalar straight-link insertion with the anchor subtraction chosen
only for soft momenta. The readout and the charge multiply each mark. -/
def anchoredLink (a e : ℝ) (u : UnitVector OSFourSpace) (p x y z : OSFourSpace) : ℂ :=
  (Complex.I*((e*exp (-(a*‖p‖))*⟪u.val,z-y⟫:ℝ):ℂ)) *
    ∫ t in (0:ℝ)..1, if ‖p‖≤1 then thinPlaneWave p (y+t • (z-y))-thinPlaneWave p x
                         else thinPlaneWave p (y+t • (z-y))

theorem anchored_link_bound (a e : ℝ) (u : UnitVector OSFourSpace) (p x y z : OSFourSpace) :
    ‖anchoredLink a e u p x y z‖ ≤
      |e| * softLeg a p * (‖z-y‖*(1+‖y-x‖+‖z-x‖)) := by
  let D := 1+‖y-x‖+‖z-x‖
  let f := fun t : ℝ => if ‖p‖≤1 then thinPlaneWave p (y+t • (z-y))-thinPlaneWave p x
                             else thinPlaneWave p (y+t • (z-y))
  have ht (t) (h : t ∈ uIoc (0:ℝ) 1) : ‖f t‖≤ min 1 ‖p‖*D := by
    have hh : t ∈ Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using h
    by_cases hp : ‖p‖≤1
    · simp only [f,if_pos hp,min_eq_right hp]
      apply (anchored_wave_increment ..).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (segment_distance x y z ⟨hh.1.le,hh.2⟩).trans (by dsimp [D]; linarith)
    · simp only [f,if_neg hp,min_eq_left (le_of_not_ge hp),one_mul,wilson_wave_norm]
      dsimp [D]
      linarith [norm_nonneg (y-x),norm_nonneg (z-x)]
  have hint : ‖∫ t in (0:ℝ)..1, f t‖ ≤ min 1 ‖p‖*D := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const ht
  have hu : |⟪u.val,z-y⟫|≤‖z-y‖ := (abs_real_inner_le_norm ..).trans_eq (by rw [u.property,one_mul])
  have he : |e*exp (-(a*‖p‖))*⟪u.val,z-y⟫|≤ |e| * exp (-(a*‖p‖)) * ‖z-y‖ := by
    simp only [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left hu (mul_nonneg (abs_nonneg _) (exp_pos _).le)
  rw [anchoredLink,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul he hint (norm_nonneg _) (by positivity)).trans_eq (by unfold softLeg; dsimp [D]; ring)

/-- Coincident marks on the same link and distinct links obey the same
product estimate. Each soft factor is attached to its own momentum. -/
theorem anchored_contact_bound {ι : Type*} [Fintype ι] (a e : ℝ) (u : ι → UnitVector OSFourSpace)
    (p y z : ι → OSFourSpace) (x : OSFourSpace) :
    ‖∏ j,anchoredLink a e (u j) (p j) x (y j) (z j)‖ ≤
      |e|^Fintype.card ι * (∏ j,softLeg a (p j)) *
        ∏ j,‖z j-y j‖*(1+‖y j-x‖+‖z j-x‖) := by
  rw [norm_prod]
  apply (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun j _ => anchored_link_bound a e (u j) (p j) x (y j) (z j))).trans_eq
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

end UV.HeatLinkMarks
