import UV.MagneticConversionTruncate

/-! Finite ordinary count and simultaneous normal cutoffs separate the full space. There is no lower bound on either measurement in this result. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η
namespace Chart
variable (B:Chart μ η)


theorem separate (u t:Ratio Λ) (w:X)
    (h:∀ n v,B.cut n v=v→B.Fast u v→B.Fast t v→⟪v,w⟫=0):w=0:=by
  have a (n:ℕ):B.act (B.trunc u t n) w=0:=by
    have q:=h n _ (B.trunc_cut u t n w) (B.trunc_fast u t u (.inl rfl) n w)
      (B.trunc_fast u t t (.inr rfl) n w)
    apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
    rw [B.swap,B.trunc_id]
    exact q
  have e:∀ᵐ x ∂η,∀ n,((B.trunc u t n).val x:ℂ)*B.J w x=0:=by
    apply ae_all_iff.mpr;intro n
    filter_upwards [B.val (B.trunc u t n) w,Lp.coeFn_zero ℂ 2 η] with x b p
    rw [←b,a,map_zero,p];rfl
  apply B.J.injective
  rw [map_zero];apply Lp.ext
  filter_upwards [e,Lp.coeFn_zero ℂ 2 η] with x b p
  obtain ⟨n,d⟩:=exists_nat_gt (max (B.count x:ℝ) (max (u.val x)⁻¹ (t.val x)⁻¹))
  obtain ⟨q,s,r⟩:=(show (B.count x:ℝ)<n ∧ (u.val x)⁻¹<n ∧ (t.val x)⁻¹<n by
    simpa only [max_lt_iff] using d)
  have v:B.count x≤n:=by exact_mod_cast q.le
  rw [p,Pi.zero_apply]
  simpa [trunc,v,s.le,r.le] using b n


end Chart
end UV.Conversion
