import UV.MagneticConversionCone

/-! Define the joint spectral set by nonvanishing on all open rectangles. Momentum localization is the usual free Fock momentum projection and time evolution is the interacting one. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {F:Free μ}
namespace Interaction
variable (B:Interaction F Y)
local notation "W" => WithLp 2 (X × WithLp 2 (X × Y))
open ContinuousLinearMap UV.PauliFierz.Spectral


def joint:Set (ℝ×S):={q|∀ (I:Set ℝ) (U:Set S),IsOpen I→IsOpen U→q.1∈I→q.2∈U→
  ∃ v:X,F.Away v Uᶜ ∧ 0<B.energy v I}

theorem lower {v:X} {t:ℝ} (h:0≤t) (k:F.Outside v t):B.energy v (Iio t)=0:=by
  have b:=B.cone h k
  rw [ae_iff] at b
  simpa only [not_le] using b

theorem joint_cone {q:ℝ×S} (h:q∈B.joint):‖q.2‖≤q.1:=by
  by_contra! n
  by_cases d:0<‖q.2‖
  · obtain ⟨t,a,b⟩:=exists_between (show max q.1 0<‖q.2‖ from max_lt n d)
    obtain ⟨v,e,p⟩:=h (Iio t) {x| t<‖x‖} isOpen_Iio
      (isOpen_lt continuous_const continuous_norm) (max_lt_iff.mp a).1 b
    have k:F.Outside v t:=by
      filter_upwards [e] with x u z
      exact u (not_lt.mpr (le_of_lt z))
    exact p.ne' (B.lower (max_lt_iff.mp a).2.le k)
  obtain ⟨v,_,p⟩:=h (Iio 0) univ isOpen_Iio isOpen_univ (lt_of_lt_of_le n (not_lt.mp d)) (mem_univ _)
  have e:F.Outside v 0:=.of_forall fun _ h=>False.elim ((not_lt.mpr (norm_nonneg _)) h)
  exact p.ne' (B.lower le_rfl e)

theorem energy_strict {v:X} (h:v≠0):0<(B.energy v).real univ:=by
  rw [B.energy_mass]
  exact pow_pos (norm_pos_iff.mpr h) _

theorem total (v:X):B.energy v (Iio 0)=0:=
  B.lower le_rfl (.of_forall fun _ h=>False.elim ((not_lt.mpr (norm_nonneg _)) h))


end Interaction
end UV.Conversion
