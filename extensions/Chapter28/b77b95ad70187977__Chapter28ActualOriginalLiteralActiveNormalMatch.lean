import CannasHarness.Chapter28ActualOriginalPrimitiveAxisDrops
import CannasHarness.Chapter28ActualOriginalActiveSupportReadout
import CannasHarness.Chapter28ActualOriginalIntegralClockSupport
import CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit
import CannasHarness.Chapter28ActualNativeBookActiveFactors

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalLiteralActiveNormalMatch
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalActiveSupportReadout
open CannasHarness.Chapter28ActualOriginalIntegralClockSupport
open CannasHarness.Chapter28ActualOriginalPrimitiveAxisDrops
open CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
open CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit
open CannasHarness.Chapter28ActualNativeBookActiveFactors
open CannasHarness.Chapter28ActualStockActiveLineFromNativeMax

variable {I J N E M F:Type} [Fintype I] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [PreconnectedSpace M] [CompactSpace M]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "D★" => (Dɢ→L[ℝ]ℝ)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- Raw original effective marked toric action, arbitrary original
finite halfspace presentation. Under explicit global convexity and
preconnectedness of the attained original vector fiber, the reverse
active-normal containment holds without choosing a basis of rows. -/
theorem actualOriginalLiteralActiveSpan_eq_fullStabilizer
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*(I→Circle)) (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★)))
    (ν:F→(N→ℝ)) (bound:F→ℝ) (rows:Finset F)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows) :
    actualFiniteActiveNormalSpan ν bound rows (actualOriginalActiveFaceMoment μ p)=
      fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p)) := by
  obtain ⟨W,P,K,hK,_b,_φ,_A,L,_hRank,hGlobal⟩ :=
    exists_actualOriginalPrimitiveGlobalSupports_of_convexPreconnected ψ p C χ hMark Ω μ hψ hμ
      hEff hToric hCv hConn
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  exact actualOriginalPrimitiveActiveSpan_eq_fullStabilizer ψ p Ω μ hμ C χ hMark L ν bound rows hImage hGlobal

variable {I' J':Type} [Fintype I'] [Fintype J']

/-- Compare the actual original primitive weight columns with the
literal marked finite halfspace presentation. The book inputs are
the genuinely exhaustive active rows and their supplied actual
ambient complete integral basis, not a modeled moment cone.
The exact permutation, not merely positive rays, and the actual
embedded full stabilizer phase equality follow. -/
theorem exists_actualOriginalLiteralActiveNormalMatch
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*(I→Circle)) (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★)))
    (ν:F→(N→ℝ)) (bound:F→ℝ) (rows:Finset F) (idx:I'→F)
    (B:Basis (I'⊕J') ℤ (N→ℤ)) (R:Basis (I'⊕J') ℝ (N→ℝ))
    (hR:∀i,realIntegerLatticePoint (B i)=R i)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows)
    (hIdx:∀i:I',idx i∈rows) (hRow:∀i:I',R (Sum.inl i)=ν (idx i))
    (hAct:∀i:I',actualOriginalActiveFaceMoment μ p (ν (idx i))=bound (idx i))
    (hCover:∀f∈rows,actualOriginalActiveFaceMoment μ p (ν f)=bound f→f∈range idx) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(hK:Finite K)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        letI : Finite K := hK
        letI : Fintype K := Fintype.ofFinite K
        ∃(L:ActualIntegralSliceCharacterBasis χ φ A)(e:I'≃K),
          finrank ℂ W=Fintype.card I ∧
          (∀i:I',B (Sum.inl i)=actualMarkedAmbientCocharacter C (L.primitive (e i))) ∧
          (∀a:I'→Circle,(L.fullPhase.symm (fun k↦a (e.symm k))).val=actualMarkedActiveDiskMonomial B a) ∧
          range (actualMarkedActiveDiskMonomial B)=(ψ.stabilizer p:Set G) ∧
          IsClosedEmbedding (actualMarkedActiveDiskMonomial B) ∧
          (∀ (a:I'→Circle)(i:I'),(mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial B a)) p:E→L[ℝ]E)
            (b (e i)).val=((a i:ℂ) • b (e i)).val) := by
  classical
  obtain ⟨W,Q,P,K,hK,b,φ,A,L,hUW,_hD,hB,hRank,hQ,hPhase,_hAmbient⟩ :=
    exists_actualOriginalNativeSliceIntegralCharacterBasis ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨hMax,hAxis⟩ :=
    actualOriginalPrimitiveAxisDrops_andLocalMax ψ p C χ hMark Ω μ hψ hμ W Q P L hUW hB hQ b hPhase
  obtain ⟨_e,V,hV,hpV,_hVs,_he,_hi,_hJet,hPatch⟩ :=
    exists_actualOriginalCentralFiber_localOrbit ψ p C χ hMark Ω μ hψ hμ hEff hToric
  have hFiber := actualNativeStockMoment_centerFiber_eq_orbit_of_local ψ Ω μ hμ p hConn V hV hpV
    (fun q hq hF↦(hPatch q hq).mp hF)
  have hGlobal (k:K) : ∀ q:M,μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))≤
      μ p (actualMarkedAmbientCircleVelocity C (L.primitive k)) :=
    actualNativeStockMoment_globalSupport_of_centerFiberOrbit ψ Ω μ hμ p
      (actualMarkedAmbientCircleVelocity C (L.primitive k)) hCv hFiber (hMax k)
  let U := actualOriginalPrimitiveAmbientReal C L.realEquiv
  let Uℤ := actualOriginalPrimitiveAmbientIntegral C L.lattice
  have hCal := actualOriginalPrimitiveAmbientReal_calibration C L hMark
  have hInt := actualOriginalPrimitiveAmbientReal_integral C L
  have hRates (u:K→ℤ) :=
    actualOriginalPrimitiveIntegralClockSupport_iff_nonnegative C L μ p u hGlobal hAxis
  obtain ⟨e,hE,hF,hRange,hClosed⟩ :=
    actualNativeHamiltonian_bookActiveMark ψ Ω μ hμ p L.fullPhase.toMulEquiv U Uℤ
      hCal hInt B R hR ν bound rows idx hImage hIdx hAct hRow hCover hRates
  refine ⟨W,P,K,hK,b,φ,A,L,e,hRank,fun i↦(hE i).trans (actualOriginalPrimitiveAmbientIntegral_unit C L (e i)),
    hF,hRange,hClosed,?_⟩
  intro a i
  let g : ψ.stabilizer p := L.fullPhase.symm (fun k↦a (e.symm k))
  have hg : g.val=actualMarkedActiveDiskMonomial B a := hF a
  have ha : L.fullPhase g (e i)=a i := by simp [g]
  calc
    (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial B a)) p:E→L[ℝ]E) (b (e i)).val =
        (Q g (b (e i))).val := hg ▸ (hQ g (b (e i))).symm
    _=((a i:ℂ) • b (e i)).val := by rw [hPhase,ha]

#print axioms actualOriginalLiteralActiveSpan_eq_fullStabilizer
#print axioms exists_actualOriginalLiteralActiveNormalMatch
end CannasHarness.Chapter28ActualOriginalLiteralActiveNormalMatch
