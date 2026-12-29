import UV.PauliFierzIteration

/-! An amplitude estimate covers every measurable family, with extra time coordinates available for the next insertion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {x:Ω→Slot} {F G:Ω→Wave}

structure Controlled (x:Ω→Slot) (g:Ω→ℝ):Prop where
  m:Measurable g
  bd:∃ C:Slot→ℝ,Paid C ∧ ∀ i,|g i|≤C (x i)

def Regular (A:Slot→Amplitude):Prop:=
  ∀ ⦃S:Type⦄ [MeasurableSpace S] {y:S→Slot} {U:S→Wave} {s:S→ℝ} {T:ℝ},
    Family y U→Measurable s→0≤T→(∀ i,s i∈Icc 0 T)→
    Controlled y (fun i=>A (y i) (s i) (U i))

namespace Regular

variable {A G':Slot→Amplitude} {t:Ω→ℝ} {T:ℝ}

theorem zero:Regular (fun _ _ _=>0):=by
  intro S _ y U s T _ _ _ _
  exact ⟨measurable_const,fun _=>0,.fixed le_rfl,fun _=>(abs_zero).le⟩

theorem add (a:Regular A) (b:Regular G'):Regular (fun y s u=>A y s u+G' y s u):=by
  intro S _ y U s T h m k t
  obtain ⟨l,C,p,j⟩:=a h m k t
  obtain ⟨r,D,q,v⟩:=b h m k t
  exact ⟨l.add r,_,p.add q,fun i=>(abs_add_le ..).trans (add_le_add (j i) (v i))⟩

theorem bare (B:Charge):Regular (fun _=>B.bare):=by
  intro S _ y U s T h m _ _
  obtain ⟨C,k,g⟩:=(h.free B m).norm_bound
  refine ⟨h.bare B m,C,k,fun i=>?_⟩
  dsimp only
  rw [Charge.bare,(B.free_test (s i) (h.test i)).lift_eq]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (by rw [embed_norm,v_norm,one_mul,embed_norm];exact g i))

theorem step (a:Regular A) (B:Charge) (b:Bool)
    (h:Family x F) (m:Measurable t) (k:0≤T) (r:∀ i,t i∈Icc 0 T):
    Controlled (fun z:Ω × ℝ=>x z.1) (fun z:Ω × ℝ=>
      B.part (x z.1) b (A (x z.1)) (t z.1) (F z.1) z.2):=
  a (h.step B b m) (left_m (m.comp measurable_fst) measurable_snd) k
    (fun z=>left_range (r z.1) z.2)

theorem insert (a:Regular A) (B:Charge) (b:Bool):Regular (fun y=>B.insert y b (A y)):=by
  intro S _ y U s T h m k r
  obtain ⟨l,C,p,g⟩:=a.step B b h m k r
  refine ⟨m.mul l.stronglyMeasurable.integral_prod_right'.measurable,_,
    (Paid.fixed k).mul p,fun i=>?_⟩
  dsimp only
  rw [Charge.insert,abs_mul,abs_of_nonneg (r i).1]
  exact mul_le_mul (r i).2 (abs_integral fun z=>g (i,z)) (abs_nonneg _) k

theorem part_int (a:Regular A) (B:Charge) (b:Bool) (y:Slot) {f:Wave} (h:Test f)
    {u:ℝ} (hu:0≤u): Integrable (B.part y b (A y) u f) unit:=by
  obtain ⟨m,C,_,g⟩:=a (single_family h B b y u)
    (left_m (measurable_const (a:=u)) measurable_id) hu
    (fun s=>left_range (show u∈Icc 0 u from ⟨hu,le_rfl⟩) s)
  exact absolute (c:=C y) m g
end Regular

end UV.PauliFierz
