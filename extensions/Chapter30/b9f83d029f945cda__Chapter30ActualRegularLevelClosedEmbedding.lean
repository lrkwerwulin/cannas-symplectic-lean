import CannasHarness.Chapter30ActualRegularLevelSmoothAtlas
import CannasHarness.CodexAIGCSelectedStatements

/-! Construct a genuine closed embedded regular preimage with the
literal subtype inclusion and EXACT native tangent kernel. No
closed-submanifold, level atlas, or proper source map premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "Kmod" => ActualNativeRegularLevelModel E F
local notation "IK" => 𝓘(ℝ,Kmod)
variable (f : M→F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) (∞ : ℕ∞ω) f) (a : F)
variable (hr : ∀ p : ActualNativeRegularLevel f a, Surjective (nativeRegularLevelDerivative (E:=E) f p))
local notation "Z" => ActualNativeRegularLevel f a

theorem actualNativeRegularLevel_inclusion_contMDiff :
    letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
    ContMDiff IK IE ∞ (Subtype.val : Z→M) := by
  letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
  letI := actualNativeRegularLevel_isManifold (E:=E) f hf a hr
  intro p
  let c := actualNativeRegularLevelChart (E:=E) f hf a hr p
  let A := levelAmbient (E:=E) f hf a hr p
  let J := actualLevelCoordinateInsert (E:=E) f a hr p
  have hp : p∈c.source := actualNativeRegularLevelChart_mem (E:=E) f hf a hr p
  have hc : ContMDiffAt IK IK ∞ c p :=
    (contMDiffOn_chart (I:=IK) p hp).contMDiffAt (c.open_source.mem_nhds hp)
  have ht : J (c p)∈A.ambient.target := by
    have ht' := c.map_source hp
    change c p∈(actualNativeRegularLevelChart (E:=E) f hf a hr p).target at ht'
    rw [actualNativeRegularLevelChart_target] at ht'
    exact ht'
  have hA := (A.smoothInverse _ ht).contMDiffAt (A.ambient.open_target.mem_nhds ht)
  have hJ : ContMDiff IK 𝓘(ℝ,F×nativeRegularLevelKernel (E:=E) f p) ∞ J := J.contDiff.contMDiff
  have h : ContMDiffAt IK IE ∞ (fun q => A.ambient.symm (J (c q))) p :=
    hA.comp p (hJ.contMDiffAt.comp p hc)
  apply h.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  have hI := actualNativeRegularLevelChart_inverse (E:=E) f hf a hr p (c q) (c.map_source hq)
  change ((c.symm (c q)):M)=A.ambient.symm (J (c q)) at hI
  rwa [c.left_inv hq] at hI

/-- Native injectivity follows from the actual local chart projection
composed with the literal subtype inclusion, not a rank assumption. -/
theorem actualNativeRegularLevel_inclusion_mfderiv_injective :
    letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
    ∀ p : Z, Injective (mfderiv IK IE (Subtype.val : Z→M) p) := by
  letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
  letI := actualNativeRegularLevel_isManifold (E:=E) f hf a hr
  intro p
  let c := actualNativeRegularLevelChart (E:=E) f hf a hr p
  let A := levelAmbient (E:=E) f hf a hr p
  let P : F×nativeRegularLevelKernel (E:=E) f p→L[ℝ]Kmod :=
    (actualRegularLevelModelEquiv (E:=E) f p (hr p)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ F (nativeRegularLevelKernel (E:=E) f p))
  let g : M→Kmod := P ∘ A.ambient
  have hp : p∈c.source := actualNativeRegularLevelChart_mem (E:=E) f hf a hr p
  have hA := (A.smooth _ A.memSource).contMDiffAt (A.ambient.open_source.mem_nhds A.memSource)
  have hP : ContMDiff 𝓘(ℝ,F×nativeRegularLevelKernel (E:=E) f p) IK ∞ P := P.contDiff.contMDiff
  have hg : ContMDiffAt IE IK ∞ g p.1 := hP.contMDiffAt.comp _ hA
  have hi := (actualNativeRegularLevel_inclusion_contMDiff (E:=E) f hf a hr).mdifferentiableAt (x:=p) (by simp)
  have heq : g ∘ (Subtype.val : Z→M)=ᶠ[𝓝 p] c := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact (actualNativeRegularLevelChart_forward (E:=E) f hf a hr p q hq).symm
  let T : Kmod→L[ℝ]E := mfderiv IK IE (Subtype.val : Z→M) p
  let U : E→L[ℝ]Kmod := mfderiv IE IK g p.1
  let V : Kmod→L[ℝ]Kmod := mfderiv IK IK c p
  have hComp : V=U.comp T :=
    heq.mfderiv_eq.symm.trans (mfderiv_comp p (hg.mdifferentiableAt (by simp)) hi)
  have hI := (mdifferentiable_chart (I:=IK) p).mfderiv_injective hp
  intro x y hxy
  apply hI
  change V x=V y
  rw [hComp]
  exact congrArg U hxy

theorem actualNativeRegularLevel_inclusion_range_eq_kernel :
    letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
    ∀ p : Z, LinearMap.range (mfderiv IK IE (Subtype.val : Z→M) p).toLinearMap =
      nativeRegularLevelKernel (E:=E) f p := by
  letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
  letI := actualNativeRegularLevel_isManifold (E:=E) f hf a hr
  intro p
  let T : Kmod→L[ℝ]E := mfderiv IK IE (Subtype.val : Z→M) p
  let D : E→L[ℝ]F := nativeRegularLevelDerivative (E:=E) f p
  have he : f ∘ (Subtype.val : Z→M) = fun _ => a := funext fun q => q.2
  have hZero : (show Kmod→L[ℝ]F from mfderiv IK IF (f ∘ (Subtype.val : Z→M)) p)=0 := by
    rw [he,mfderiv_const]
  have hChain : D.comp T=0 :=
    (mfderiv_comp p (hf.mdifferentiableAt (by simp))
      ((actualNativeRegularLevel_inclusion_contMDiff (E:=E) f hf a hr).mdifferentiableAt (by simp))).symm.trans hZero
  have hle : LinearMap.range T.toLinearMap≤LinearMap.ker D.toLinearMap := by
    rintro _ ⟨u,rfl⟩
    exact congrArg (fun A : Kmod→L[ℝ]F => A u) hChain
  have hInj : Injective T.toLinearMap := actualNativeRegularLevel_inclusion_mfderiv_injective (E:=E) f hf a hr p
  change LinearMap.range T.toLinearMap=LinearMap.ker D.toLinearMap
  letI : FiniteDimensional ℝ (LinearMap.ker D.toLinearMap) :=
    FiniteDimensional.finiteDimensional_submodule _
  let L : Kmod ≃L[ℝ] (LinearMap.ker D.toLinearMap) := actualRegularLevelModelEquiv (E:=E) f p (hr p)
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((LinearMap.finrank_range_of_inj hInj).trans L.toLinearEquiv.finrank_eq)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem actualNativeRegularLevel_inclusion_isClosedEmbedding (hfc : Continuous f) :
    Topology.IsClosedEmbedding (Subtype.val : Z→M) :=
  (isClosed_eq hfc continuous_const).isClosedEmbedding_subtypeVal

/-- Actual original regular level as a closed smooth submanifold. Its
carrier is the literal subtype and the inclusion is literally val. -/
def actualNativeRegularLevelClosedSubmanifold :
    letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
    letI := actualNativeRegularLevel_isManifold (E:=E) f hf a hr
    ClosedSubmanifold Kmod Z E M := by
  letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
  letI := actualNativeRegularLevel_isManifold (E:=E) f hf a hr
  exact {
    inclusion := Subtype.val
    closedEmbedding := ⟨⟨actualNativeRegularLevel_inclusion_contMDiff (E:=E) f hf a hr,
      actualNativeRegularLevel_inclusion_mfderiv_injective (E:=E) f hf a hr⟩, Subtype.val_injective,
      fun _ hK => (actualNativeRegularLevel_inclusion_isClosedEmbedding f a hf.continuous).isCompact_preimage hK⟩ }

theorem actualNativeRegularLevelClosedSubmanifold_exactRange :
    letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
    letI := actualNativeRegularLevel_isManifold (E:=E) f hf a hr
    range (actualNativeRegularLevelClosedSubmanifold (E:=E) f hf a hr).inclusion=f ⁻¹' {a} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact q.2
  · intro hp
    exact ⟨⟨p,hp⟩,rfl⟩

#print axioms actualNativeRegularLevel_inclusion_contMDiff
#print axioms actualNativeRegularLevel_inclusion_mfderiv_injective
#print axioms actualNativeRegularLevel_inclusion_range_eq_kernel
#print axioms actualNativeRegularLevelClosedSubmanifold
#print axioms actualNativeRegularLevelClosedSubmanifold_exactRange
end CannasHarness.Smooth.Ch30BookCircle
