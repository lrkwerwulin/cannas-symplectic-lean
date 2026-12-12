import CannasHarness.Chapter06NativeTimeFieldUniqueness
import Mathlib.Geometry.Manifold.BumpFunction
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
open Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,E×ℝ)
private theorem smooth_time_bump_finite_product (b : (p : M)→SmoothBumpFunction IE p)
    (T : Finset M) : ContMDiff IE IR ∞ (fun x : M => ∏ p ∈ T, (1-b p x)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      (contMDiff_const : ContMDiff IE IR ∞ (fun _ : M => (1:ℝ)))
  | insert p T hpt ih =>
    simp only [Finset.prod_insert hpt]
    have hf : ContMDiff IE IR ∞ (fun x : M => (1:ℝ)-b p x) := contMDiff_const.sub (b p).contMDiff
    change ContMDiff IE IR ∞ (fun x : M => (1-b p x) • (∏ i ∈ T, (1-b i x)))
    exact hf.smul ih
theorem timeField_compact_plateau (K : Set M) (hK : IsCompact K) :
    ∃ (c : M→ℝ), ContMDiff IE IR ∞ c ∧ HasCompactSupport c ∧ ∀ x∈K, c x=1 := by
  classical
  let b (x : M) : SmoothBumpFunction IE x := Classical.choice inferInstance
  let U (x : M) : Set M := interior {y | b x y=1}
  have hU (x : M) : IsOpen (U x) := isOpen_interior
  have hxU (x : M) : x∈U x := mem_interior_iff_mem_nhds.mpr (b x).eventuallyEq_one
  obtain ⟨T,hTu⟩ := hK.elim_finite_subcover U hU (fun x _ => mem_iUnion.mpr ⟨x,hxU x⟩)
  let D : Set M := ⋃ i∈T, tsupport (b i)
  have hD : IsCompact D := T.isCompact_biUnion (fun i _ => (b i).hasCompactSupport)
  let c : M→ℝ := fun x => 1 - ∏ i ∈ T, (1-b i x)
  have hc : ContMDiff IE IR ∞ c := contMDiff_const.sub (smooth_time_bump_finite_product b T)
  have hz (x : M) (hx : x∉D) : c x=0 := by
    have hx' (i : M) (hi : i∈T) : b i x=0 :=
      notMem_support.mp (fun h => hx (mem_iUnion₂.mpr ⟨i,hi,subset_closure h⟩))
    have h : (∏ i ∈ T, (1-b i x))=1 := Finset.prod_eq_one (fun i hi => by rw [hx' i hi,sub_zero])
    change 1-(∏ i ∈ T, (1-b i x))=0
    rw [h,sub_self]
  have hS : HasCompactSupport c := hD.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => by by_contra h; exact (mem_support.mp hx) (hz x h)) hD.isClosed)
  refine ⟨c,hc,hS,?_⟩
  intro x hx
  obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (hTu hx)
  have hi1 : b i x=1 :=
    (show x∈{y : M | b i y=1} from interior_subset (s:={y : M | b i y=1}) hix)
  have hp : (∏ p ∈ T, (1-b p x))=0 := Finset.prod_eq_zero hi (sub_eq_zero.mpr hi1.symm)
  simp [c,hp]
def stripTimeBump {a : ℝ} (ha : 0<a) : ContDiffBump (0:ℝ) := ⟨a,2*a,ha,by linarith⟩
theorem stripTimeBump_one {a : ℝ} (ha : 0<a) {t : ℝ} (ht : t∈Ioo (-a) a) :
    stripTimeBump ha t=1 := by
  apply (stripTimeBump ha).one_of_mem_closedBall
  change dist t 0 ≤ a
  rw [Real.dist_eq,sub_zero,abs_le]
  exact ⟨ht.1.le,ht.2.le⟩
theorem stripTimeBump_zero {a : ℝ} (ha : 0<a) {t : ℝ} (ht : t∉Icc (-(2*a)) (2*a)) :
    stripTimeBump ha t=0 := by
  apply notMem_support.mp
  rw [(stripTimeBump ha).support_eq]
  intro h
  change dist t 0 < 2*a at h
  rw [Real.dist_eq,sub_zero,abs_lt] at h
  exact ht ⟨h.1.le,h.2.le⟩
omit [FiniteDimensional ℝ E] [T2Space M] in
def cutTimeSuspension (V : ActualTimeField E M) (hV : SmoothTimeField V)
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c) {a : ℝ} (ha : 0<a) :
    SmoothVectorField (E×ℝ) (M×ℝ) := by
  let Y := timeSuspension V hV c hc
  have hβ : ContMDiff IF IR ∞ (fun q : M×ℝ => stripTimeBump ha q.2) := by
    rw [modelWithCornersSelf_prod]
    exact (stripTimeBump ha).contDiff.contMDiff.comp contMDiff_snd
  exact ⟨fun q => stripTimeBump ha q.2 • Y.atPoint q,hβ.smul_section Y.smooth⟩
omit [FiniteDimensional ℝ E] [T2Space M] in
theorem cutTimeSuspension_eval (V : ActualTimeField E M) (hV : SmoothTimeField V)
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c) {a : ℝ} (ha : 0<a) (q : M×ℝ) :
    (show E×ℝ from (cutTimeSuspension V hV c hc ha).atPoint q)
      =stripTimeBump ha q.2 • (V q.2 q.1,c q.1) := rfl
theorem cut_time_suspension_complete (V : ActualTimeField E M) (hV : SmoothTimeField V)
    {a : ℝ} (ha : 0<a) {K : Set M} (hK : IsCompact K)
    (hSpace : ∀ t∈Icc (-(2*a)) (2*a), ∀ p∉K, V t p=0)
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c) (hcs : HasCompactSupport c) :
    ∃ P : ActualNativeCompleteFlow (cutTimeSuspension V hV c hc ha),
      ContMDiff ((IF).prod IR) IF ∞ P.eval := by
  apply actual_native_smooth_compactly_supported_complete_flow
  let G : Set (M×ℝ) := (K∪tsupport c)×ˢIcc (-(2*a)) (2*a)
  have hG : IsCompact G := (hK.union hcs).prod isCompact_Icc
  apply hG.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hG.isClosed
  intro q hq
  by_contra h
  apply hq
  change (stripTimeBump ha q.2 • (V q.2 q.1,c q.1) : E×ℝ)=0
  by_cases ht : q.2∈Icc (-(2*a)) (2*a)
  · have hX : q.1∉K∪tsupport c := fun hx => h ⟨hx,ht⟩
    have hc0 : c q.1=0 := notMem_support.mp (fun hz => hX (Or.inr (subset_closure hz)))
    rw [hSpace q.2 ht q.1 (fun hx => hX (Or.inl hx)),hc0]
    exact smul_zero _
  · rw [stripTimeBump_zero ha ht,zero_smul]
#print axioms timeField_compact_plateau
#print axioms cut_time_suspension_complete
end CannasHarness.Smooth.Ch06ActualTimeFlow
