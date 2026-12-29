import UV.PhotonLimitReverse
import UV.ZeroKuboVacParseval

/-! Two different unoriented lattice lines have distinct cosine characters. The proof uses the actual torus Haar normalization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell


theorem separate_pair {R:ℝ} (hr:0<R) {k l:Mode} (u:l≠k) (v:l≠rev k):
    ∃ x:Spatial,(Vacuum.harmonic R k x).re≠(Vacuum.harmonic R l x).re:=by
  by_contra! h
  have e (x:Spatial):
      Vacuum.harmonic R k x*conj (Vacuum.harmonic R k x)+
        Vacuum.harmonic R (rev k) x*conj (Vacuum.harmonic R k x)=
      Vacuum.harmonic R l x*conj (Vacuum.harmonic R k x)+
        Vacuum.harmonic R (rev l) x*conj (Vacuum.harmonic R k x):=by
    rw [←add_mul,←add_mul,phase_rev,phase_rev]
    simp [Complex.ext_iff,h]
  have w (i:Mode):Integrable (fun x=>Vacuum.harmonic R i x*conj (Vacuum.harmonic R k x))
      (box R):=box_int _ ((harmonic_cont ..).mul (harmonic_cont ..).star)
  have z:=congrArg (fun f:Spatial→ℂ=>∫ x,f x ∂box R) (funext e)
  have q:rev l≠k:=fun t=>v (by rw [←t,rev_rev])
  simp only [integral_add (w _) (w _),pair_integral hr,if_true,if_neg (distinct k),if_neg u,
    if_neg q,add_zero,Complex.ofReal_eq_zero] at z
  exact (vol_pos hr).ne' z


end Cell
end UV.PhotonLimit
