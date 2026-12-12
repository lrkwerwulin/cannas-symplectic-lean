import CannasHarness.Chapter07ActualOriginalMoserFlowClock
import CannasHarness.Chapter07ActualNativeExactTimeExtension

/-! An actual jointly smooth all-real-time isotopy on the original
compact manifold, obtained by following the complete suspension from
the true time-zero slice and projecting. At all original times the
suspension records the true full ODE and exact clock. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualOriginalMoserIsotopy
open Ch07ActualRelativeMoserField Ch07ActualFamilyNondegenerateCollar
open Ch07ActualOriginalMoserSuspension Ch07ActualOriginalMoserFlowClock
open Ch07ActualNativeExactTimeExtension Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IF" => 𝓘(ℝ,E×ℝ)
local notation "IU" => ModelWithCorners.prod IF IR
local notation "N" => (M×ℝ)
local instance (priority:=10) isotopyProductChart : ChartedSpace (E×ℝ) N :=
  prodChartedSpace E M ℝ ℝ
local instance isotopyProductManifoldProd : IsManifold IP ∞ N := inferInstance
local instance isotopyProductManifold : IsManifold IF ∞ N := by
  have h : IsManifold IP ∞ N := isotopyProductManifoldProd
  rw [modelWithCornersSelf_prod]
  exact h

variable [T2Space M]

/-- Actual inverse by backward flow from the true synchronized slice,
with smoothness on each genuine diffeomorphism. -/
def actualSharedClockFlowDiffeomorph (V : SmoothVectorField (E×ℝ) N)
    (Φ : ActualNativeCompleteFlow V) (hΦ : ContMDiff IU IF ∞ Φ.eval)
    (hClock : ∀ p q : N,p.2=q.2→∀ s : ℝ,(Φ.eval (p,s)).2=(Φ.eval (q,s)).2)
    (s : ℝ) : Diffeomorph IE IE M M ∞ := by
  let K : M→ℝ := fun p=>(Φ.eval ((p,0),s)).2
  let f : M→M := fun p=>(Φ.eval ((p,0),s)).1
  let g : M→M := fun p=>(Φ.eval ((p,K p),-s)).1
  have hK (p q : M) : K p=K q := hClock (p,0) (q,0) rfl s
  have hLeft (p : M) : g (f p)=p := by
    change (Φ.eval ((f p,K (f p)),-s)).1=p
    rw [hK (f p) p]
    change (Φ.eval (Φ.eval ((p,0),s),-s)).1=p
    rw [← Φ.time_add,neg_add_cancel,Φ.zero]
  have hRight (p : M) : f (g p)=p := by
    have hT : (Φ.eval ((p,K p),-s)).2=0 := by
      calc
        _=(Φ.eval (Φ.eval ((p,0),s),-s)).2 :=
          hClock (p,K p) (Φ.eval ((p,0),s)) rfl (-s)
        _=0 := by rw [← Φ.time_add,neg_add_cancel,Φ.zero]
    have hq : Φ.eval ((p,K p),-s)=(g p,0) := Prod.ext rfl hT
    change (Φ.eval ((g p,0),s)).1=p
    rw [← hq,← Φ.time_add,add_neg_cancel,Φ.zero]
  have hFst : ContMDiff IF IE ∞ (Prod.fst : N→M) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hSnd : ContMDiff IF IR ∞ (Prod.snd : N→ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hJ : ContMDiff IE IF ∞ (fun p : M=>(p,(0:ℝ))) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hQ₀ : ContMDiff IE IF ∞ (fun p : M=>Φ.eval ((p,0),s)) :=
    hΦ.comp (hJ.prodMk contMDiff_const)
  have hKs : ContMDiff IE IR ∞ K := hSnd.comp hQ₀
  have hJ' : ContMDiff IE IF ∞ (fun p : M=>(p,K p)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk hKs
  have hQ₁ : ContMDiff IE IF ∞ (fun p : M=>Φ.eval ((p,K p),-s)) :=
    hΦ.comp (hJ'.prodMk contMDiff_const)
  exact ⟨⟨f,g,hLeft,hRight⟩,hFst.comp hQ₀,hFst.comp hQ₁⟩

/-- The actual family of native diffeomorphisms is jointly smooth over
the original real parameter and starts from the literal identity. -/
def actualSharedClockFlowIsotopy (V : SmoothVectorField (E×ℝ) N)
    (Φ : ActualNativeCompleteFlow V) (hΦ : ContMDiff IU IF ∞ Φ.eval)
    (hClock : ∀ p q : N,p.2=q.2→∀ s : ℝ,(Φ.eval (p,s)).2=(Φ.eval (q,s)).2) :
    Isotopy E M := by
  refine ⟨actualSharedClockFlowDiffeomorph V Φ hΦ hClock,?_,?_⟩
  · intro p
    change (Φ.eval ((p,0),0)).1=p
    rw [Φ.zero]
  · change ContMDiff IP IE ∞ (fun q : N=>(Φ.eval ((q.1,0),q.2)).1)
    have hFst : ContMDiff IF IE ∞ (Prod.fst : N→M) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst
    have hJ : ContMDiff IP IF ∞ (fun q : N=>(q.1,(0:ℝ))) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst.prodMk contMDiff_const
    exact hFst.comp (hΦ.comp (hJ.prodMk contMDiff_snd))

structure ActualOriginalMoserFlowData (A : ℝ→Form E M 2) (B : ℝ→Form E M 1) where
  field : SmoothVectorField (E×ℝ) N
  flow : ActualNativeCompleteFlow field
  flow_smooth : ContMDiff IU IF ∞ flow.eval
  shared_clock : ∀ p q : N,p.2=q.2→∀ s : ℝ,(flow.eval (p,s)).2=(flow.eval (q,s)).2
  original_field : ∀ q : N,q.2∈timeInterval→
    (show E×ℝ from field.atPoint q)=(relativeMoserField A B q.2 q.1,1)
  original_clock : ∀ p : M,∀ t∈timeInterval,(flow.eval ((p,0),t)).2=t

def ActualOriginalMoserFlowData.isotopy {A : ℝ→Form E M 2} {B : ℝ→Form E M 1}
    (C : ActualOriginalMoserFlowData A B) : Isotopy E M :=
  actualSharedClockFlowIsotopy C.field C.flow C.flow_smooth C.shared_clock

theorem ActualOriginalMoserFlowData.original_slice {A : ℝ→Form E M 2} {B : ℝ→Form E M 1}
    (C : ActualOriginalMoserFlowData A B) (p : M) {t : ℝ} (ht : t∈timeInterval) :
    C.flow.eval ((p,0),t)=(C.isotopy.atTime t p,t) :=
  Prod.ext rfl (C.original_clock p t ht)

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- Actual all-time isotopy/flow built from a family and the intrinsic
right-hand side smooth on the ORIGINAL closed time interval.
No ambient time extension, integrability/flow or isotopy is supplied. -/
theorem exists_actual_original_moser_complete_flow_data
    (A : ℝ→Form E M 2) (B : ℝ→Form E M 1)
    (hA : Form.IsSmoothFamily A timeInterval) (hB : Form.IsSmoothFamily B timeInterval)
    (hN : ∀t∈timeInterval,(A t).IsNondegenerate) :
    Nonempty (ActualOriginalMoserFlowData A B) := by
  obtain ⟨A',hA',hEA⟩ := exists_actual_native_exact_time_extension A hA
  obtain ⟨B',hB',hEB⟩ := exists_actual_native_exact_time_extension B hB
  have hN' (t : ℝ) (ht : t∈timeInterval) : (A' t).IsNondegenerate := by
    rw [hEA ht]
    exact hN t ht
  obtain ⟨d,hd,hD⟩ := family_nondegenerate_compact_time_collar A' hA' hN'
  let V := actualOriginalMoserSuspension A' B' hd hA' hB' hD
  have hK := actual_original_moser_suspension_compact A' B' hd hA' hB' hD
  obtain ⟨Φ,hΦ⟩ := actual_native_smooth_compactly_supported_complete_flow V hK
  have hV (q : N) : (show E×ℝ from V.atPoint q).2=actualOriginalSuspensionClockBump hd q.2 := by
    change actualOriginalSuspensionClockBump hd q.2*1=actualOriginalSuspensionClockBump hd q.2
    exact mul_one _
  have hClock (p q : N) (h : p.2=q.2) (s : ℝ) : (Φ.eval (p,s)).2=(Φ.eval (q,s)).2 :=
    actual_native_suspension_shared_clock V Φ _ (actualOriginalSuspensionClockBump hd).contDiff hV p q h s
  have hOrig (p : M) (s : ℝ) (hs : s∈timeInterval) : (Φ.eval ((p,0),s)).2=s :=
    actual_native_suspension_original_clock V Φ hd hV p s hs
  refine ⟨⟨V,Φ,hΦ,hClock,?_,hOrig⟩⟩
  intro q hq
  have hb : actualOriginalSuspensionClockBump hd q.2=1 :=
    actual_original_suspension_bump_one hd (by
      exact ⟨by linarith [hq.1],by linarith [hq.2]⟩)
  change actualOriginalSuspensionClockBump hd q.2 • ((relativeMoserField A' B' q.2 q.1,1):E×ℝ)=_
  rw [hb,one_smul]
  simp only [relativeMoserField,hEA hq,hEB hq]

#print axioms actualSharedClockFlowDiffeomorph
#print axioms actualSharedClockFlowIsotopy
#print axioms ActualOriginalMoserFlowData.original_slice
#print axioms exists_actual_original_moser_complete_flow_data
end CannasHarness.Smooth.Ch07ActualOriginalMoserIsotopy

