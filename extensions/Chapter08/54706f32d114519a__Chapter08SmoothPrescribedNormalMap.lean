import CannasHarness.Chapter09NativeGlobalLocalAddition
import CannasHarness.Chapter09GeneralNormalAdditionGerm
import CannasHarness.CodexAIGCFlow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08SmoothPrescribedNormalMap
open Ch09NativeNormalFiber Ch09GeneralNormalAtlas Ch09GeneralNormalNative Ch09NormalChartMetric Ch09NormalChartData
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
variable (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
variable (L : N → (E ≃L[ℝ] E))
local notation "X" => OrthogonalNormalBundle S g
local instance : ChartedSpace E X := nativeAtlas S g
local instance : IsManifold IE ∞ X := native_manifold S g

/-- Apply the prescribed original ambient first jet to the ACTUAL normal
vector. The native total-space base is the original inclusion. -/
def prescribed (n : X) : TangentBundle IE M :=
  ⟨S.inclusion n.1.1,L n.1.1 (show E from n.1.2.snd)⟩

/-- The original SmoothAlong coefficients in an actual ambient chart. -/
def coefficients (p : M) (q : N) : E→L[ℝ]E :=
  (show E→L[ℝ]E from mfderiv IE IE (chartAt E p) (S.inclusion q)).comp
    ((show E→L[ℝ]E from (L q).toContinuousLinearMap).comp
      (show E→L[ℝ]E from mfderiv IE IE (chartAt E p).symm ((chartAt E p) (S.inclusion q))))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem trivialization_coefficient (p q : M) (hq : q∈(chartAt E p).source) (v : E) :
    ((trivializationAt E (TangentSpace IE) p) (⟨q,v⟩ : TangentBundle IE M)).2 =
      (show E→L[ℝ]E from mfderiv IE IE (chartAt E p) q) v := by
  let t := trivializationAt E (TangentSpace IE) p
  have hb : q∈t.baseSet := by simpa [t,TangentBundle.trivializationAt_baseSet] using hq
  exact ((Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ t hb v).symm).trans
    (congrArg (fun A : E→L[ℝ]E=>A v) (chartFrame_forward p q hq))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem prescribed_coefficients (p : M) (n : X)
    (hbase : S.inclusion n.1.1∈(chartAt E p).source) :
    ((trivializationAt E (TangentSpace IE) p) (prescribed S g L n)).2 =
      coefficients S L p n.1.1
        (((trivializationAt E (TangentSpace IE) p) n.1.2).2) := by
  rcases n with ⟨⟨q,⟨r,v⟩⟩,hr,hv⟩
  change r=S.inclusion q at hr
  subst r
  rw [show prescribed S g L ⟨⟨q,⟨S.inclusion q,v⟩⟩,rfl,hv⟩=
    (⟨S.inclusion q,L q v⟩ : TangentBundle IE M) from rfl]
  rw [trivialization_coefficient _ _ hbase,trivialization_coefficient _ _ hbase]
  change (mfderiv IE IE (chartAt E p) (S.inclusion q)) (L q v)=
    (mfderiv IE IE (chartAt E p) (S.inclusion q))
      (L q ((mfderiv IE IE (chartAt E p).symm ((chartAt E p) (S.inclusion q)))
        ((mfderiv IE IE (chartAt E p) (S.inclusion q)) v)))
  have hinv : (mfderiv IE IE (chartAt E p).symm ((chartAt E p) (S.inclusion q)))
      ((mfderiv IE IE (chartAt E p) (S.inclusion q)) v)=v := by
    exact (chartFrame p (S.inclusion q) hbase).apply_symm_apply v
  rw [hinv]

/-- Smoothness is derived from the ORIGINAL SmoothAlong hypothesis in
genuine charts and the proved native normal inclusion, not supplied as
a fabricated product smoothness assumption on the original TM. -/
theorem prescribed_smooth (hL : SmoothAlongSubmanifold S L) :
    ContMDiff IE (IE).tangent ∞ (prescribed S g L) := by
  intro n₀
  rcases n₀ with ⟨⟨q₀,⟨p₀,v₀⟩⟩,hp₀,hv₀⟩
  change p₀=S.inclusion q₀ at hp₀
  subst p₀
  let n₀ : X := ⟨⟨q₀,⟨S.inclusion q₀,v₀⟩⟩,rfl,hv₀⟩
  let p₀ := S.inclusion q₀
  have hP : ContMDiffAt IE IF ∞ (fun n : X=>n.1.1) n₀ :=
    (native_projection_smooth S g).contMDiffAt
  have hBase : ContMDiffAt IE IE ∞ (fun n : X=>S.inclusion n.1.1) n₀ :=
    S.closedEmbedding.1.1.contMDiffAt.comp n₀ hP
  have hIn : ContMDiffAt IE (IE).tangent ∞ (fun n : X=>n.1.2) n₀ :=
    (native_inclusion_smooth S g).snd.contMDiffAt
  have hInput : ContMDiffAt IE 𝓘(ℝ,E) ∞
      (fun n : X=>((trivializationAt E (TangentSpace IE) p₀) n.1.2).2) n₀ := by
    exact ((contMDiffAt_totalSpace (IB := IE) (IM := IE) (n := ∞)).mp hIn).2
  have hK : ContMDiffAt IF 𝓘(ℝ,E→L[ℝ]E) ∞ (coefficients S L p₀) q₀ := by
    apply (hL p₀).contMDiffAt
    exact ((chartAt E p₀).open_source.preimage S.closedEmbedding.1.1.continuous).mem_nhds
      (mem_chart_source E p₀)
  apply (contMDiffAt_totalSpace (IB := IE) (IM := IE) (n := ∞)).mpr
  refine ⟨hBase,?_⟩
  have hCoef := (hK.comp n₀ hP).clm_apply hInput
  apply hCoef.congr_of_eventuallyEq
  have hnear : ∀ᶠ n : X in 𝓝 n₀,S.inclusion n.1.1∈(chartAt E p₀).source :=
    hBase.continuousAt.preimage_mem_nhds
      ((chartAt E p₀).open_source.mem_nhds (mem_chart_source E p₀))
  filter_upwards [hnear] with n hn
  exact prescribed_coefficients S g L p₀ n hn

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem prescribed_zero (p : N) :
    prescribed S g L (orthogonalNormalPoint p 0)=(⟨S.inclusion p,0⟩ : TangentBundle IE M) := by
  change (⟨S.inclusion p,L p 0⟩ : TangentBundle IE M)=_
  rw [map_zero]

theorem prescribed_fiber (p : N) (v : Ch09GeneralNormalFrames.fixedNormal S g p) :
    prescribed S g L ((nativeTriv S g p).symm (p,v))=
      (⟨S.inclusion p,L p (Ch09GeneralNormalAdditionGerm.fiberLift S g p v)⟩ :
        TangentBundle IE M) := by
  change prescribed S g L (Ch09GeneralNormalTrivialization.inverse S g p
    (Ch09GeneralNormalFrames.data S g p) (p,v))=_
  rw [Ch09GeneralNormalTrivialization.inverse,dif_pos (Ch09GeneralNormalFrames.data S g p).center]
  rfl

#print axioms trivialization_coefficient
#print axioms prescribed_coefficients
#print axioms prescribed_smooth
#print axioms prescribed_zero
#print axioms prescribed_fiber
end CannasHarness.Smooth.Ch08SmoothPrescribedNormalMap
