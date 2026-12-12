import CannasHarness.Chapter28ActualOriginalBookTransverseLinearFrame
import CannasHarness.Chapter28ActualLiteralFreeComplementNativeJet
import CannasHarness.Chapter28ActualStockLinearFrameDisk
import CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
import CannasHarness.Chapter28ActualOriginalLiteralActiveNormalMatch
import CannasHarness.Chapter28ActualOriginalStockFullProductJetTube

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalBookWholeOrbitFullJet
open CannasHarness.Chapter28ActualOriginalStockFullProductJetTube
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalPrimitiveAxisDrops
open CannasHarness.Chapter28ActualOriginalIntegralClockSupport
open CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
open CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit
open CannasHarness.Chapter28ActualNativeBookActiveFactors
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
open CannasHarness.Chapter28ActualStockLinearFrameDisk
open CannasHarness.Chapter28ActualLiteralFreeComplementNativeJet
open CannasHarness.Chapter28ActualOriginalBookTransverseLinearFrame

variable {I J N E M:Type} [Fintype I] [Fintype J] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N→Circle)
local notation "C" => (I→Circle)
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "Dɢ" => CircleProductModel N
local notation "D★" => (Dɢ→L[ℝ]ℝ)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance activeAtlas : ChartedSpace (CircleProductModel I) C := standardCircleProductChartedSpace I
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas (Y:Submodule ℝ E) :
    ChartedSpace (D×(Y×(I→ℂ))) (L×(Y×(I→ℂ))) :=
  prodChartedSpace D L (Y×(I→ℂ)) (Y×(I→ℂ))

omit [DecidableEq I] in
/-- In the ordinary original book chart, the entire native
derivative is the coprod of the genuine free orbit derivative and
the chosen literal transverse frame. This is the very chart whose
values are the actual translated disk; no product jet is supplied. -/
theorem exists_actualOriginalBookOrbitChart_with_nativeFullJet
    (ψ:SmoothAction Dɢ G E M) (p:M)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (hR:∀j,realIntegerLatticePoint (B j)=R j)
    (χ:ψ.stabilizer p≃*C) (hMark:∀a:C,(χ.symm a).val=actualMarkedActiveDiskMonomial B a)
    (Y:Submodule ℝ E) (T:(Y×(I→ℂ))→L[ℝ]E) (hT:Injective T)
    (hTr:∀a:C,∀x:Y×(I→ℂ),T (actualStockTransverseRotation Y a x)=
      (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial B a)) p:E→L[ℝ]E) (T x))
    (hComp:IsCompl
      (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range T.toLinearMap.range) :
    let F := Y×(I→ℂ)
    let X := L×F
    ∃(r:ℝ)(hr:0<r)(s:actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r→M)
      (δ:ℝ)(e:PartialDiffeomorph 𝓘(ℝ,D×F) Iₘ X M ∞),
      HasMFDerivAt 𝓘(ℝ,F) Iₘ s (actualOriginalStockOpenTransverseDisk_center r hr) T ∧
      (mfderiv 𝓘(ℝ,D×F) Iₘ (e:X→M) (1,0):(D×F)→L[ℝ]E)=
        (mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (actualBookStockFreeMonomial B l) p) 1:D→L[ℝ]E).coprod T ∧
      0<δ ∧ e.source=univ×ˢMetric.ball (0:F) δ ∧
      (∀l:L,(l,0)∈e.source ∧ e (l,0)=ψ.action (actualBookStockFreeMonomial B l) p) ∧
      (∀(l:L)(a:C)(x:X),x∈e.source→
        (l*x.1,actualStockTransverseRotation Y a x.2)∈e.source ∧
        e (l*x.1,actualStockTransverseRotation Y a x.2)=
          ψ.action (actualBookStockFreeMonomial B l*actualMarkedActiveDiskMonomial B a) (e x)) ∧
      range (fun l:L↦e (l,0))=ψ.orbit p ∧
      ∀g:G,∀x∈e.target,ψ.action g x∈e.target := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let F := Y×(I→ℂ)
  let X := L×F
  let ψ₀ := actualOriginalMarkedActiveDiskAction ψ B
  let h₀ := actualOriginalMarkedActiveDiskAction_fixes ψ p B χ hMark
  have hF (a:C) (x:F) :
      T (actualStockTransverseRotation Y a x)=actualStockOriginalTangentEquiv ψ₀ p h₀ a (T x) := by
    rw [actualStockOriginalTangentEquiv_apply]
    exact hTr a x
  obtain ⟨r,hr,s,hS,_hsInj,hBase,hJet,hSEq⟩ :=
    exists_actualOriginalStockDisk_from_linearFrame ψ₀ p h₀ (actualStockTransverseRotation Y)
      (actualStockTransverseRotation_norm (Y:=Y)) T hT hF
  have hSEq' (a:C) (x:actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r) :
      s (actualOriginalStockOpenTransverseDisk_rotate r a x)=
        ψ.action (actualMarkedActiveDiskMonomial B a) (s x) := by
    have h := hSEq a x
    exact h
  have hJ : (mfderiv 𝓘(ℝ,F) Iₘ s (actualOriginalStockOpenTransverseDisk_center r hr):F→L[ℝ]E)=T := hJet.mfderiv
  obtain ⟨hFree,hRange⟩ := actualLiteralFreeComplement_native_injective_range ψ p B R χ hMark
  have hTrueComp : IsCompl
      (mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (actualBookStockFreeMonomial B l) p) 1:D→L[ℝ]E).toLinearMap.range
      (mfderiv 𝓘(ℝ,F) Iₘ s (actualOriginalStockOpenTransverseDisk_center r hr):F→L[ℝ]E).toLinearMap.range := by
    rw [hRange,hJ]
    exact hComp
  obtain ⟨δ,e,hδ,hSrc,hAxis,hEq,_hValues,hRaw⟩ :=
    exists_actualOriginalStockFullProductJetTube ψ p B χ hMark r hr s hS hBase hSEq'
      hFree (hJ.symm ▸ hT) hTrueComp
  rw [hJ] at hRaw
  have hPair (g:G) : ∃(l:L)(a:C),actualBookStockFreeMonomial B l*actualMarkedActiveDiskMonomial B a=g := by
    have hMk (a:C) : (χ.symm (fun i↦a ((Equiv.refl I).symm i))).val=actualMarkedActiveDiskMonomial B a := hMark a
    obtain ⟨l,h,hg⟩ := actualBookFullAmbientFactorization B R hR (ψ.stabilizer p) χ (Equiv.refl I) hMk g
    have ha : actualMarkedActiveDiskMonomial B (χ h)=h.val := by rw [←hMark,χ.symm_apply_apply]
    exact ⟨l,χ h,(congrArg (fun z:G↦actualBookStockFreeMonomial B l*z) ha).trans hg⟩
  refine ⟨r,hr,s,δ,e,hJet,hRaw,hδ,hSrc,hAxis,hEq,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨l,rfl⟩
      exact ⟨actualBookStockFreeMonomial B l,(hAxis l).2.symm⟩
    · rintro _ ⟨g,rfl⟩
      obtain ⟨l,h,hg⟩ := actualBookFullAmbientFactorization B R hR (ψ.stabilizer p) χ (Equiv.refl I) hMark g
      refine ⟨l,?_⟩
      change e (l,0)=ψ.action g p
      exact (hAxis l).2.trans (by rw [←hg,ψ.mul,h.property])
  · intro g y hy
    let x := e.symm y
    have hx : x∈e.source := e.map_target hy
    have hxy : e x=y := e.right_inv hy
    obtain ⟨l,a,hg⟩ := hPair g
    obtain ⟨hW,hV⟩ := hEq l a x hx
    have hy' := e.map_source hW
    rw [hV] at hy'
    change ψ.action (actualBookStockFreeMonomial B l*actualMarkedActiveDiskMonomial B a) (e x)∈e.target at hy'
    rw [hg,hxy] at hy'
    exact hy'

variable {I₀ J₀ F₀:Type} [Fintype I₀] [DecidableEq I₀] [PreconnectedSpace M] [CompactSpace M]

/-- The actual native chart, in the very same literal book mark,
has positive original symplectic area on each actual complex
coordinate plane in its ambient first jet. Neither chart, jet,
orientation nor section disk is supplied. The finite active
mark and original convexity/connected center fiber remain explicit;
no local comparison or global classification is asserted here. -/
theorem exists_actualOriginalLiteralBookWholeOrbitChart_with_positiveNativeJet
    (ψ:SmoothAction Dɢ G E M) (p:M) (C₀:Basis (I₀⊕J₀) ℤ (N→ℤ))
    (χ₀:ψ.stabilizer p≃*(I₀→Circle))
    (hMark₀:∀a:I₀→Circle,(χ₀.symm a).val=actualMarkedActiveDiskMonomial C₀ a)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀x:M,ψ.action g x=x)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★)))
    (ν:F₀→(N→ℝ)) (bound:F₀→ℝ) (rows:Finset F₀) (idx:I→F₀)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (hR:∀i,realIntegerLatticePoint (B i)=R i)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows)
    (hIdx:∀i:I,idx i∈rows) (hRow:∀i:I,R (Sum.inl i)=ν (idx i))
    (hAct:∀i:I,actualOriginalActiveFaceMoment μ p (ν (idx i))=bound (idx i))
    (hCover:∀f∈rows,actualOriginalActiveFaceMoment μ p (ν f)=bound f→f∈range idx) :
    ∃ (Y:Submodule ℝ E),
      let F := Y×(I→ℂ)
      let X := L×F
      ∃(T:F→L[ℝ]E)(χ:ψ.stabilizer p≃*C)
        (r:ℝ)(hr:0<r)(s:actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r→M)
        (δ:ℝ)(e:PartialDiffeomorph 𝓘(ℝ,D×F) Iₘ X M ∞),
        (∀a:C,(χ.symm a).val=actualMarkedActiveDiskMonomial B a) ∧
        (let d : (D×F)→L[ℝ]E := mfderiv 𝓘(ℝ,D×F) Iₘ (e:X→M) (1,0)
          ∀i:I,0<Form.eval₂ Ω.form (e (1,0))
            (d (0,actualStockMomentAxisInclude (Y:=Y) i 1))
            (d (0,actualStockMomentAxisInclude (Y:=Y) i Complex.I))) ∧
        (mfderiv 𝓘(ℝ,D×F) Iₘ (e:X→M) (1,0):(D×F)→L[ℝ]E)=
          (mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (actualBookStockFreeMonomial B l) p) 1:D→L[ℝ]E).coprod T ∧
        HasMFDerivAt 𝓘(ℝ,F) Iₘ s (actualOriginalStockOpenTransverseDisk_center r hr) T ∧
        0<δ ∧ e.source=univ×ˢMetric.ball (0:F) δ ∧ e (1,0)=p ∧
        (∀(l:L)(a:C)(x:X),x∈e.source→
          (l*x.1,actualStockTransverseRotation Y a x.2)∈e.source ∧
          e (l*x.1,actualStockTransverseRotation Y a x.2)=
            ψ.action (actualBookStockFreeMonomial B l*actualMarkedActiveDiskMonomial B a) (e x)) ∧
        range (fun l:L↦e (l,0))=ψ.orbit p ∧
        ∀g:G,∀x∈e.target,ψ.action g x∈e.target := by
  classical
  obtain ⟨W,Q,P,K,hK,b,φ,A,L₀,hUW,_hD,hP,_hRank,hQ,hPhase,_hAmbient⟩ :=
    exists_actualOriginalNativeSliceIntegralCharacterBasis ψ p C₀ χ₀ hMark₀ Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨hMax,hAxis⟩ :=
    actualOriginalPrimitiveAxisDrops_andLocalMax ψ p C₀ χ₀ hMark₀ Ω μ hψ hμ W Q P L₀ hUW hP hQ b hPhase
  obtain ⟨_e,V,hV,hpV,_hVs,_he,_hi,_hJet,hPatch⟩ :=
    exists_actualOriginalCentralFiber_localOrbit ψ p C₀ χ₀ hMark₀ Ω μ hψ hμ hEff hToric
  have hFiber := actualNativeStockMoment_centerFiber_eq_orbit_of_local ψ Ω μ hμ p hConn V hV hpV
    (fun q hq hF↦(hPatch q hq).mp hF)
  have hGlobal (k:K) : ∀ q:M,μ q (actualMarkedAmbientCircleVelocity C₀ (L₀.primitive k))≤
      μ p (actualMarkedAmbientCircleVelocity C₀ (L₀.primitive k)) :=
    actualNativeStockMoment_globalSupport_of_centerFiberOrbit ψ Ω μ hμ p
      (actualMarkedAmbientCircleVelocity C₀ (L₀.primitive k)) hCv hFiber (hMax k)
  let U := actualOriginalPrimitiveAmbientReal C₀ L₀.realEquiv
  let Uℤ := actualOriginalPrimitiveAmbientIntegral C₀ L₀.lattice
  have hCal := actualOriginalPrimitiveAmbientReal_calibration C₀ L₀ hMark₀
  have hInt := actualOriginalPrimitiveAmbientReal_integral C₀ L₀
  have hRates (u:K→ℤ) :=
    actualOriginalPrimitiveIntegralClockSupport_iff_nonnegative C₀ L₀ μ p u hGlobal hAxis
  obtain ⟨k,_hE,hF,_hRange,_hClosed⟩ :=
    actualNativeHamiltonian_bookActiveMark ψ Ω μ hμ p L₀.fullPhase.toMulEquiv U Uℤ
      hCal hInt B R hR ν bound rows idx hImage hIdx hAct hRow hCover hRates
  obtain ⟨Y,T,χ,hMark,_hYZ,_hYi,hComp,hT,hTr,_hTaxis,hPos⟩ :=
    exists_actualOriginalBookTransverseLinearFrame ψ p C₀ χ₀ hMark₀ Ω μ hψ hμ
      W Q P L₀ hUW hP hQ B k hF b hPhase
  obtain ⟨r,hr,s,δ,e,hJet,hRaw,hδ,hSrc,hCenter,hEq,hOrbit,hInv⟩ :=
    exists_actualOriginalBookOrbitChart_with_nativeFullJet ψ p B R hR χ hMark Y T hT hTr hComp
  have hc : e (1,0)=p := by
    have h := (hCenter 1).2
    rw [map_one,ψ.one] at h
    exact h
  have hPos' (i:I) := hPos i
  simp only [actualNativeOrbitBilinear_eval] at hPos'
  let d : (D×(Y×(I→ℂ)))→L[ℝ]E :=
    mfderiv 𝓘(ℝ,D×(Y×(I→ℂ))) Iₘ (e:L×(Y×(I→ℂ))→M) (1,0)
  let J₀ : D→L[ℝ]E := mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (actualBookStockFreeMonomial B l) p) 1
  have hRaw' : d=J₀.coprod T := hRaw
  have hD (v:Y×(I→ℂ)) : d (0,v)=T v := by
    rw [hRaw']
    change J₀ 0+T v=T v
    rw [map_zero,zero_add]
  have hPosChart (i:I) : 0<Form.eval₂ Ω.form (e (1,0))
      (d (0,actualStockMomentAxisInclude (Y:=Y) i 1))
      (d (0,actualStockMomentAxisInclude (Y:=Y) i Complex.I)) := by
    rw [hc,hD,hD]
    exact hPos' i
  exact ⟨Y,T,χ,r,hr,s,δ,e,hMark,hPosChart,hRaw,hJet,hδ,hSrc,hc,hEq,hOrbit,hInv⟩

#print axioms exists_actualOriginalBookOrbitChart_with_nativeFullJet
#print axioms exists_actualOriginalLiteralBookWholeOrbitChart_with_positiveNativeJet
end CannasHarness.Chapter28ActualOriginalBookWholeOrbitFullJet
