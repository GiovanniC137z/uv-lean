import UV.TrialContour
import UV.TrialContact

/-! The two analytic variations on the same spectral circle. The
neighborhood of regularity is obtained from the unperturbed circle. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace UV.SectorPlane.Trial
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def first (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (L H : A) :=
  contour c r fun z => f z • (res L z * H * res L z)

def second (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (L H K B : A) :=
  contour c r fun z =>
    let S := res L z
    f z • (S*B*S + S*H*S*K*S + S*K*S*H*S)

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ} {t z : ℂ} {X H : ℂ → A}

theorem res_cont (hx : ContinuousAt X t) (hu : IsUnit (z • (1:A) - X t)) :
    ContinuousAt (fun p : ℂ × ℂ => res (X p.1) p.2) (t,z) :=
  (differentiableAt_inverse (𝕜 := ℂ) hu).continuousAt.comp
    (f := fun p : ℂ × ℂ => p.2 • (1:A) - X p.1)
    ((continuousAt_snd.smul continuousAt_const).sub (hx.comp continuousAt_fst))

theorem fixed_res_cont {L : A} (hu : IsUnit (z • (1:A) - L)) :
    ContinuousAt (res L) z :=
  (differentiableAt_inverse (𝕜 := ℂ) hu).continuousAt.comp
    (f := fun w : ℂ => w • (1:A) - L)
    ((continuousAt_id.smul continuousAt_const).sub continuousAt_const)

variable (hr : 0 ≤ r) (hf : ∀ z ∈ sphere c r, ContinuousAt f z)
  (D P Q : Slots A) (hu : regular c r (lap D))
include hr hf hu

theorem profile_first :
    HasDerivAt (fun s => calcF c r f (lap (vary D P s))) (first c r f (lap D) (mixed P D)) 0 := by
  let L := fun s => lap (vary D P s)
  let H := fun s => mixed P (vary D P s)
  have hl : ∀ s, HasDerivAt L (H s) s := lap_deriv D P
  have hu₀ : regular c r (L 0) := by simpa only [L,vary_zero]
  have he := regular_near (hl 0).continuousAt hu₀
  have ht : HasDerivAt (fun s => calcF c r f (L s)) (first c r f (L 0) (H 0)) 0 := by
    apply contour_deriv (F := fun s z => f z • res (L s) z)
      (G := fun s z => f z • (res (L s) z * H s * res (L s) z)) hr
    · filter_upwards [he] with s hs
      intro z hz
      exact ((hf z hz).smul (fixed_res_cont (hs z hz))).continuousWithinAt
    · intro z hz
      have h := res_cont (hl 0).continuousAt (hu₀ z hz)
      have hh : ContinuousAt H 0 := (mixed_deriv D P P 0).continuousAt
      exact ((hf z hz).comp continuousAt_snd).smul
        ((h.mul (hh.comp (f := fun p : ℂ × ℂ => p.1) (x := ((0:ℂ),z)) continuousAt_fst)).mul h)
    · filter_upwards [he] with s hs
      intro z hz
      exact (res_deriv (hl s) (hs z hz)).const_smul (f z)
  simpa only [L,H,vary_zero] using ht

theorem profile_second :
    HasDerivAt (fun t => first c r f (lap (vary D Q t)) (mixed P (vary D Q t)))
      (second c r f (lap D) (mixed P D) (mixed Q D) (mixed P Q)) 0 := by
  let L := fun s => lap (vary D Q s)
  let H := fun s => mixed P (vary D Q s)
  let K := fun s => mixed Q (vary D Q s)
  have hl : ∀ s, HasDerivAt L (K s) s := lap_deriv D Q
  have hh : ∀ s, HasDerivAt H (mixed P Q) s := mixed_deriv D P Q
  have hu₀ : regular c r (L 0) := by simpa only [L,vary_zero]
  have he := regular_near (hl 0).continuousAt hu₀
  have ht : HasDerivAt (fun s => first c r f (L s) (H s))
      (second c r f (L 0) (H 0) (K 0) (mixed P Q)) 0 := by
    apply contour_deriv (F := fun s z => f z • (res (L s) z * H s * res (L s) z))
      (G := fun s z =>
        let S := res (L s) z
        f z • (S*mixed P Q*S + S*H s*S*K s*S + S*K s*S*H s*S)) hr
    · filter_upwards [he] with s hs
      intro z hz
      have h := fixed_res_cont (hs z hz)
      exact ((hf z hz).smul ((h.mul continuousAt_const).mul h)).continuousWithinAt
    · intro z hz
      have h := res_cont (hl 0).continuousAt (hu₀ z hz)
      have hk : ContinuousAt K 0 := (mixed_deriv D Q Q 0).continuousAt
      have a : ContinuousAt (fun p : ℂ × ℂ => H p.1) (0,z) := (hh 0).continuousAt.comp (f := fun p : ℂ × ℂ => p.1) (x := ((0:ℂ),z)) continuousAt_fst
      have b : ContinuousAt (fun p : ℂ × ℂ => K p.1) (0,z) := hk.comp (f := fun p : ℂ × ℂ => p.1) (x := ((0:ℂ),z)) continuousAt_fst
      exact ((hf z hz).comp continuousAt_snd).smul
        ((((h.mul continuousAt_const).mul h).add ((((h.mul a).mul h).mul b).mul h)).add
          ((((h.mul b).mul h).mul a).mul h))
    · filter_upwards [he] with s hs
      intro z hz
      exact (res_insertion_deriv (hl s) (hh s) (hs z hz)).const_smul (f z)
  simpa only [L,H,K,vary_zero] using ht

theorem mixed_profile :
    HasDerivAt (fun t => deriv (fun s => calcF c r f (lap (vary (vary D Q t) P s))) 0)
      (second c r f (lap D) (mixed P D) (mixed Q D) (mixed P Q)) 0 := by
  apply (profile_second hr hf D P Q hu).congr_of_eventuallyEq
  filter_upwards [regular_near (lap_deriv D Q 0).continuousAt
    (show regular c r (lap (vary D Q 0)) by simpa only [vary_zero])] with t ht
  exact (profile_first hr hf _ P ht).deriv

theorem mixed_contact (γ : Slots A) (m : ℝ) :
    HasDerivAt (fun t => deriv (fun s => dressed c r f γ m (vary (vary D Q t) P s)) 0)
      (half (second c r f (lap D) (mixed P D) (mixed Q D) (mixed P Q)) (bare γ m D) +
       half (first c r f (lap D) (mixed P D)) (slash γ Q) +
       half (first c r f (lap D) (mixed Q D)) (slash γ P)) 0 := by
  have hp := regular_near (lap_deriv D Q 0).continuousAt
    (show regular c r (lap (vary D Q 0)) by simpa only [vary_zero])
  have h := contact_rule (c := c) (r := r) (f := f) γ D P Q m
    (fun t => first c r f (lap (vary D Q t)) (mixed P (vary D Q t))) _ _
    (hp.mono fun t ht => profile_first hr hf _ P ht)
    (profile_first hr hf D Q hu) (profile_second hr hf D P Q hu)
  simpa only [vary_zero] using h

end UV.SectorPlane.Trial
