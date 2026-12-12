import CannasHarness.Chapter28ActualFiniteActiveFaceDirection
import CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension
import CannasHarness.Chapter27NativeMomentCriticalComponents

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

variable {I J N E M F:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "V" => (N→ℝ)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The literal original moment covector in the period-one coordinates
of the same stock compact group. -/
def actualOriginalActiveFaceMoment (μ:M→Dɢ→L[ℝ]ℝ) (q:M) : V→L[ℝ]ℝ :=
  (μ q).comp (actualStockPeriodExponentialJet (K:=N))

/-- Every real supporting normal, not only an integral primitive
normal, belongs to the actual original stabilizer's full line space.
Fermat and the true Hamiltonian equation kill the original velocity;
the proven native kernel comparison turns that into a full line. -/
theorem actualOriginalRealSupport_mem_stabilizerFullLine
    (ψ:SmoothAction Dɢ G E M) (p:M)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ)
    (v:V) (hmax:∀q:M,actualOriginalActiveFaceMoment μ q v≤actualOriginalActiveFaceMoment μ p v) :
    v∈fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p)) := by
  have he : ψ.fundamental (actualStockPeriodExponentialJet (K:=N) v) p=0 :=
    moment_component_local_max_zero ψ Ω μ hμ _ p (Eventually.of_forall hmax)
  rw [actualOriginalStockStabilizer_fullLine_eq_comap_ker]
  exact he

/-- No exact local moment chart is required for the one-sided
inclusion of the literal active normal span in the actual full H.
The finite halfspace presentation refers to the original moment
image in the explicit same period-one coordinates. -/
theorem actualOriginalFiniteActiveNormalSpan_le_fullStabilizer
    (ψ:SmoothAction Dɢ G E M) (p:M)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ)
    (ν:F→V) (b:F→ℝ) (rows:Finset F)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν b rows) :
    actualFiniteActiveNormalSpan ν b rows (actualOriginalActiveFaceMoment μ p)≤
      fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p)) := by
  have hp (q:M) : actualOriginalActiveFaceMoment μ q∈finiteHalfspacePolytope ν b rows :=
    hImage ▸ mem_range_self q
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,he,rfl⟩
  refine actualOriginalRealSupport_mem_stabilizerFullLine ψ p Ω μ hμ _ (fun q↦?_ )
  rw [he]
  exact hp q a ha

/-- The codimension of the actual active equality face is at most
the dimension of the original stabilizer line space. The equality
with the rank of the active normal span is literal for this face,
including redundant rows. The opposite stabilizer bound would need
additional actual geometric information and is not proved here. -/
theorem actualOriginalFiniteActiveFace_codimension_le_fullStabilizer
    (ψ:SmoothAction Dɢ G E M) (p:M)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ)
    (ν:F→V) (b:F→ℝ) (rows:Finset F)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν b rows) :
    let x := actualOriginalActiveFaceMoment μ p
    let r := finrank ℝ (actualFiniteActiveNormalSpan ν b rows x)
    let d := finrank ℝ (actualFiniteActiveFaceDirection ν b rows x)
    Fintype.card N-d=r ∧ r≤finrank ℝ (fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) := by
  let x := actualOriginalActiveFaceMoment μ p
  have hx : x∈finiteHalfspacePolytope ν b rows := hImage ▸ mem_range_self p
  have ha := actualFiniteActiveFace_finrank_add_normalSpan ν b rows x hx
  rw [Module.finrank_pi ℝ] at ha
  have h := Submodule.finrank_mono (actualOriginalFiniteActiveNormalSpan_le_fullStabilizer ψ p Ω μ hμ ν b rows hImage)
  have he : Fintype.card N-finrank ℝ (actualFiniteActiveFaceDirection ν b rows x)=
      finrank ℝ (actualFiniteActiveNormalSpan ν b rows x) := by omega
  exact ⟨he,h⟩

variable [DecidableEq I] [T2Space M] [PreconnectedSpace M]

/-- The same actual original integer character slice bounds the
codimension of its actual active equality face. This is not an
equality with the book's active normals or an integral match. -/
theorem exists_actualOriginalNativeSlice_activeFaceCodimension_le
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (ν:F→V) (bounds:F→ℝ) (rows:Finset F)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bounds rows) :
    let x := actualOriginalActiveFaceMoment μ p
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(_b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        (∀(k:K)(h:ψ.stabilizer p),φ k h=∏ i:I,(χ h i)^(A k i)) ∧
        Fintype.card N-finrank ℝ (actualFiniteActiveFaceDirection ν bounds rows x)≤finrank ℂ W := by
  obtain ⟨W,_Q,P,K,e,φ,A,_hUW,_hD,_hB,_hFin,_hQ,_hφ,hA,_hInj,_hR,hC,_hMarkDim,_hCard⟩ :=
    exists_actualOriginalNativeIntegerFrame_sameStabilizerDimension ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  obtain ⟨hf,hg⟩ := actualOriginalFiniteActiveFace_codimension_le_fullStabilizer ψ p Ω μ hμ ν bounds rows hImage
  refine ⟨W,P,K,e,φ,A,hA,?_⟩
  rw [hf,hC]
  exact hg

#print axioms actualOriginalRealSupport_mem_stabilizerFullLine
#print axioms actualOriginalFiniteActiveNormalSpan_le_fullStabilizer
#print axioms actualOriginalFiniteActiveFace_codimension_le_fullStabilizer
#print axioms exists_actualOriginalNativeSlice_activeFaceCodimension_le
end CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
