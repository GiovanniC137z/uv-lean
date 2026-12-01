import UV.ClosedReturnFourier
import UV.ClosedReturnProbeResponse

/-! Transfer of the separated two-hop obstruction to a positive path
representation. Only the selected marginal and the observables on that
part of the law enter the lower bound. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set Filter MeasureTheory ENNReal UV.SeamResummed UV.NeutralTipCharge UV.NeutralTipMaxwell UV.SectorPlane
open scoped Topology ENNReal

/-- Data entering the ground-transformed two-endpoint density, with heat
scale twice the square root of the time remaining after boundary exit. -/
structure ReturnSample (S : Type*) [MeasurableSpace S] where
  duration : ℝ
  start : FiveSpace
  stop : FiveSpace
  exit : Measure S
  remainingScale : S → ℝ
  location : S → FiveSpace

def ReturnSample.weight {S : Type*} [MeasurableSpace S] (p : ReturnSample S)
    (κ m E r : ℝ) (y : Spatial) :=
  endpointWeight κ m E p.duration r ‖p.stop‖
    (huntDensity p.exit p.remainingScale p.location (2*sqrt p.duration) p.start p.stop) y

def ReturnSample.Admitted {S : Type*} [MeasurableSpace S] (p : ReturnSample S) (a δ T r : ℝ) : Prop :=
  p.duration ∈ Icc 0 T ∧ 2*sqrt p.duration ∈ Icc a (2*a) ∧
  ‖p.start‖=r ∧ ‖p.stop‖∈Icc (δ/2) δ ∧ p.exit univ≤1 ∧
  Measurable p.remainingScale ∧ Measurable p.location ∧
  ∀ᵐ ω ∂p.exit, 0<p.remainingScale ω ∧ ‖p.location ω‖=1

/-- Shrinking the separated-time windows puts the comparison inside
every positive finite slab. The early and late time windows have positive lengths. -/
theorem time_windows {T : ℝ} (hT : 0<T) :
    ∃ a > 0, a≤1/16 ∧ ∃ s₀ s₁ t₀ t₁ : ℝ,
      0<s₀ ∧ s₀<s₁ ∧ s₁<t₀ ∧ t₀<t₁ ∧ t₁<T ∧
      ∀ s ∈ Icc s₀ s₁, ∀ t ∈ Icc t₀ t₁, 2*sqrt (t-s) ∈ Icc a (2*a) := by
  let a := min (sqrt T/2) (1/16)
  have ha : 0<a := lt_min (half_pos (sqrt_pos.mpr hT)) (by norm_num)
  have a2 := pow_le_pow_left₀ ha.le (min_le_left (sqrt T/2) (1/16)) 2
  rw [div_pow,sq_sqrt hT.le] at a2
  have ap := sq_pos_of_pos ha
  refine ⟨a,ha,min_le_right ..,T/4,T/4+a^2/16,T/4+a^2/2,T/4+3*a^2/4,by linarith,
    by linarith,by linarith,by linarith,by linarith,?_⟩
  intro s hs t ht
  have dt : 0≤t-s := by linarith [hs.2,ht.1]
  have id := sq_sqrt dt
  constructor
  · nlinarith [hs.2,ht.1,sqrt_nonneg (t-s),sq_nonneg (sqrt (t-s)-a/2)]
  · nlinarith [hs.1,ht.2,sqrt_nonneg (t-s),sq_nonneg (sqrt (t-s)-a)]

/-- Bounded visible windows exist for every transverse mode and any positive
base-point radius, so base points can be confined to a single torus chart. -/
theorem bounded_probe_window {d : ℝ} (b : TransverseMode d) {R : ℝ} (hR : 0<R) :
    ∃ W : Set (Spatial × Spatial), IsOpen W ∧ 0<volume W ∧
      W ⊆ probeRegion b ∧ ∀ q ∈ W, ‖q.1‖<R ∧ ‖q.2‖<2 := by
  let W := probeRegion b ∩ {q : Spatial × Spatial | ‖q.1‖<R ∧ ‖q.2‖<2}
  have vis : IsOpen (probeRegion b) := isOpen_ne_fun (by fun_prop) continuous_const
  have op : IsOpen W := vis.inter ((isOpen_lt (continuous_fst.norm : Continuous (fun q : Spatial × Spatial => ‖q.1‖)) continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
  refine ⟨W,op,op.measure_pos volume ⟨(0,b.polarization),?_⟩,inter_subset_left,fun _ h => h.2⟩
  simp [W,probeRegion,real_inner_self_eq_norm_sq,b.polarization.property,hR]

/-- Both bare moments diverge for any full history law containing the
specified two-hop sector with its ground-transformed Hunt endpoint density.
The unrestricted histories may have different lifts, depths and Gauss costs. -/
theorem two_hop_history_obstruction {Z Ω S : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace S]
    {κ d a : ℝ} (hk : 0<κ) (hd : 0<d) (ha : 0<a) (cap : a≤1/16)
    (M m E T : ℝ) (b : TransverseMode d) :
    ∃ δ > 0, δ≤a/2 ∧ ∀ (ξ : Measure Z) [SFinite ξ], ξ univ≠0 →
    ∀ (xy : Z→Spatial×Spatial), Measurable xy →
    (∀ᵐ z ∂ξ, xy z ∈ probeRegion b ∧ ‖(xy z).2‖≤M) →
    ∀ (p : Z×ℝ → ReturnSample S),
    (∀ᵐ z ∂ξ.prod (volume.restrict (Ioo 0 δ)), (p z).Admitted a δ T z.2) →
    ∀ (μ ν : Measure Ω), ν≤μ → ∀ (read : Ω → Z×ℝ), Measurable read →
    (ξ.prod (volume.restrict (Ioo 0 δ))).withDensity
      (fun z => ENNReal.ofReal ((p z).weight κ m E z.2 (xy z.1).2)) ≤ ν.map read →
    ∀ (Y L : Ω → ℝ),
    (∀ᵐ ω ∂ν, let z := read ω; let r := z.2; let u := ‖(p z).stop‖; let q := xy z.1
      r∈Ioo 0 δ ∧ u∈Icc (δ/2) δ ∧ 0≤(p z).duration ∧
      returnHalfVariance d r u (p z).duration (sqrt r • q.2) ≤ Y ω ∧ L ω = measuredChord b q.1 q.2 r) →
    ¬ Integrable (fun ω => Y ω^10) μ ∧ ¬ Integrable (fun ω => L ω^2*Y ω^12) μ := by
  obtain ⟨δ,hδ,small,c,hc,lower⟩ := endpoint_window_lower (Ω:=S) hk ha cap M m E T
  refine ⟨δ,hδ,small,?_⟩
  intro ξ _ nonempty xy mxy window p good μ ν sub read mr marginal Y L cost
  let base := ξ.prod (volume.restrict (Ioo 0 δ))
  have spatial : ∀ᵐ z ∂base, ‖(xy z.1).2‖≤M := Measure.quasiMeasurePreserving_fst.ae (window.mono fun _ h => h.2)
  have radius : ∀ᵐ z ∂base, z.2∈Ioo 0 δ := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have dom : base.withDensity (fun z => ENNReal.ofReal (c*(z.2^4*neutralChargeDensity z.2))) ≤ ν.map read := by
    apply le_trans (withDensity_mono _) marginal
    filter_upwards [spatial,radius,good] with z hz hr hg
    obtain ⟨tau,time,start,stop,mass,ms,ml,exit⟩ := hg
    exact ENNReal.ofReal_le_ofReal (lower _ hr _ stop _ hz _ tau time _ _ start rfl _ mass _ _ ms ml exit)
  have floorBd : ∀ᵐ ω ∂ν, endpointFloor d (δ/2) (read ω).2 (xy (read ω).1).2 ≤ Y ω := by
    filter_upwards [cost] with ω h
    obtain ⟨hr,hu,hτ,hY,_⟩ := h
    let z := read ω
    let y := (xy z.1).2
    let r := z.2
    let u := ‖(p z).stop‖
    have δ₁ : δ≤1 := by linarith
    have hu' : u ∈ Icc (δ/2) 1 := ⟨hu.1,hu.2.trans δ₁⟩
    have bd := fourier_variance_bounds hd hr.1 ((half_pos hδ).trans_le hu.1) hτ (sqrt r • y)
    have late := reverse_chord_estimate hd (half_pos hδ) y r hr.1.le u hu'
    apply (max_le bd.1 _).trans hY
    apply le_trans _ bd.2
    change (heatChord d ((2*π/d)^3) r y - reverseCoefficient d (δ/2) y*r)/2 ≤ _
    rw [heatChord,if_pos (show r∈Ioc (0:ℝ) 1 from ⟨hr.1,hr.2.le.trans δ₁⟩)]
    linarith only [late]
  have result := history_moments_of_floor ξ nonempty ν read mr hd hδ hc b xy mxy (window.mono fun _ h => h.1) dom Y floorBd
  refine ⟨fun ok => result.1 (ok.mono_measure sub),fun ok => result.2 ((ok.mono_measure sub).congr ?_)⟩
  filter_upwards [cost] with ω h
  rw [h.2.2.2.2]
end UV.ClosedReturn
