import UV.ParityFinishBoundary
import UV.PauliCutDensity

/-! The external overlaps in the signed atom need not be orthogonal in
flavor space. A left inverse removes them on the particle space. The
actual first divided difference of the covariance has the simultaneous
pole coefficient of one residue, not its square. -/
noncomputable section
open Set Matrix MeasureTheory Filter Real
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish
variable {n r : ℕ} {G : Covariance n} {m S : ℝ}

def rim (a y : ℝ) : ℂ := (a:ℂ)+(y:ℂ)*Complex.I

def poleTest (G : Covariance n) (a y : ℝ) :=
  ((y:ℂ)*Complex.I) • G.G (rim a y)

/-- Rank r, orthogonal external particle coordinates, signed mass. -/
structure Atom (G : Covariance n) (m : ℝ) (r : ℕ) where
  a : ℝ
  magnitude : |a| = m
  overlap : Matrix (Fin n) (Fin r) ℂ
  independent : Function.Injective overlap.mulVec
  residue : Tendsto (poleTest G a) (𝓝[>] 0) (𝓝 (overlap*overlapᴴ))

namespace Atom
variable (A : Atom G m r)

theorem dual_exists : ∃ B : Matrix (Fin r) (Fin n) ℂ, B * A.overlap = 1 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective A.overlap.toLin'
    (LinearMap.ker_eq_bot.mpr A.independent)
  refine ⟨g.toMatrix',Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',hg,Matrix.toLin'_one]

def dual := A.dual_exists.choose

theorem normalized : A.dual * (A.overlap*A.overlapᴴ) * A.dualᴴ = 1 := by
  have he : A.dual * A.overlap = 1 := A.dual_exists.choose_spec
  rw [← Matrix.mul_assoc,he,Matrix.one_mul,← Matrix.conjTranspose_mul,he,conjTranspose_one]

theorem rank : (A.overlap * A.overlapᴴ).rank = r := by
  apply le_antisymm ((Matrix.rank_mul_le_left ..).trans
    (A.overlap.rank_le_card_width.trans_eq (Fintype.card_fin _)))
  have he := (Matrix.rank_mul_le_left (A.dual * (A.overlap * A.overlapᴴ)) A.dualᴴ).trans
    (Matrix.rank_mul_le_right ..)
  rwa [A.normalized,Matrix.rank_one,Fintype.card_fin] at he

/-- Apply the two external inverse pole factors to the minimally
gauged divided difference at distinct heights y and 2y. -/
def twoPoles (y : ℝ) :=
  let z := rim A.a y
  let w := rim A.a (2*y)
  ((z-A.a)*(w-A.a)) • ((w-z)⁻¹ • (G.G z - G.G w))

theorem twoPoles_eq {y : ℝ} (hy : 0 < y) :
    A.twoPoles y = (2:ℂ) • poleTest G A.a y - poleTest G A.a (2*y) := by
  let z := rim A.a y
  let w := rim A.a (2*y)
  have h : w-z = (y:ℂ)*Complex.I := by unfold w z rim; push_cast; ring
  have he : (z-A.a)*(w-A.a)*(w-z)⁻¹ = (2*y:ℝ)*Complex.I := by
    rw [h]
    have hn : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    unfold z w rim
    push_cast
    field_simp
    ring
  change ((z-A.a)*(w-A.a)) • ((w-z)⁻¹ • (G.G z - G.G w)) = _
  rw [smul_smul,he,smul_sub,poleTest,poleTest,smul_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc]

theorem twoPoles_limit :
    Tendsto A.twoPoles (𝓝[>] 0) (𝓝 (A.overlap*A.overlapᴴ)) := by
  have ht : Tendsto (fun y : ℝ => 2*y) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with y hy using mul_pos (by norm_num : 0 < (2:ℝ)) (show 0 < y from hy)
  have hs := (A.residue.const_smul (2:ℂ)).sub (A.residue.comp ht)
  rw [two_smul,add_sub_cancel_right] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy using (A.twoPoles_eq hy).symm

def normalizedVertex := A.dual * limUnder (𝓝[>] 0) A.twoPoles * A.dualᴴ

theorem vertex : A.normalizedVertex = 1 := by
  rw [normalizedVertex,A.twoPoles_limit.limUnder_eq,A.normalized]

/-- Sum over the two external particle labels. The spin rows and
the phase-space normalization are the ones used on the physical
sector plane, with zero Pauli and axial coefficients. -/
def crossed (S : ℝ) (f : ℂ) :=
  ∑ i, ∑ j, PauliCut.density (√(4*A.a^2/S)) (f * A.normalizedVertex i j) 0 0 0

theorem single (hm : 0 < m) (hS : 4*m^2 ≤ S) (f : ℂ) :
    PauliCut.density (√(4*m^2/S)) f 0 0 0 =
      ‖f‖^2 * (openingWeight (4*m^2/S)/(12*π^2)) := by
  have hs : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hp : 0 ≤ 4*m^2/S := by positivity
  have hle : √(4*m^2/S) ≤ 1 := sqrt_le_one.mpr ((div_le_one hs).mpr hS)
  rw [PauliCut.density,PauliCut.spin_sum_formula (sqrt_nonneg _) hle,PauliCut.speed,
    sq_sqrt hp,openingWeight_eq_of_nonneg hp]
  simp [Complex.normSq_eq_norm_sq,sq_abs,sq_sqrt hp,mul_pow]
  ring

theorem crossed_eq (hm : 0 < m) (hS : 4*m^2 ≤ S) (f : ℂ) :
    A.crossed S f = ‖f‖^2 * ((r:ℝ)*openingWeight (4*m^2/S)/(12*π^2)) := by
  have hm' : A.a^2=m^2 := (sq_abs A.a).symm.trans (congrArg (fun x : ℝ => x^2) A.magnitude)
  unfold crossed
  rw [hm',A.vertex]
  simp_rw [single hm hS,Matrix.one_apply]
  have he (i : Fin r) : (∑ j : Fin r, ‖f * (if i = j then (1:ℂ) else 0)‖^2 *
      (openingWeight (4*m^2/S)/(12*π^2))) = ‖f‖^2 * (openingWeight (4*m^2/S)/(12*π^2)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Atom
end UV.ParityFinish
