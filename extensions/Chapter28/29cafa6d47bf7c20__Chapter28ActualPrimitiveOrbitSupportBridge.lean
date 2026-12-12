import CannasHarness.Chapter28ActualMomentSupportFromCentralFiber
import CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit
import CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximumExists

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit
open CannasHarness.Chapter28ActualMomentSupportFromCentralFiber
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximumExists

variable {N E M:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- Native original abelian equivariance is literal invariance of
the original vector-valued moment map, not a supplied hypothesis. -/
theorem actualNativeStockMoment_invariant
    (ψ:SmoothAction D G E M) (Ω:SymplecticForm E M)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ) (g:G) (q:M) :
    μ (ψ.action g q)=μ q := by
  apply ContinuousLinearMap.ext
  intro x
  exact (hμ.equivariant g q x).trans (congrArg (μ q) (abelian_adjoint g⁻¹ x))

/-- Transport a real original local maximum along the original
group orbit using the actual inverse action and moment invariance. -/
theorem actualNativeStockMoment_localMax_on_orbit
    (ψ:SmoothAction D G E M) (Ω:SymplecticForm E M)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ) (p:M) (v:D)
    (hLocal:IsLocalMax (fun x:M↦μ x v) p) (g:G) :
    IsLocalMax (fun x:M↦μ x v) (ψ.action g p) := by
  have hC : Continuous (ψ.action g⁻¹) :=
    (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous
  have he : ψ.action g⁻¹ (ψ.action g p)=p := by
    rw [←ψ.mul,inv_mul_cancel,ψ.one]
  have hT : Tendsto (ψ.action g⁻¹) (𝓝 (ψ.action g p)) (𝓝 p) := by
    have hC' : Tendsto (ψ.action g⁻¹) (𝓝 (ψ.action g p)) (𝓝 (ψ.action g⁻¹ (ψ.action g p))) :=
      hC.continuousAt
    rwa [he] at hC'
  change ∀ᶠ x in 𝓝 (ψ.action g p),μ x v≤μ (ψ.action g p) v
  have hF : ∀ᶠ x in 𝓝 (ψ.action g p),μ (ψ.action g⁻¹ x) v≤μ p v := hT.eventually hLocal
  filter_upwards [hF] with x hx
  rw [actualNativeStockMoment_invariant ψ Ω μ hμ g⁻¹ x] at hx
  rwa [actualNativeStockMoment_invariant ψ Ω μ hμ g p]

variable [T2Space M]

/-- One local fiber chart about one representative suffices to
prove the orbit is open in the original attained fiber. Saturate
that window by the actual torus translations and use exact
connected-fiber gluing. Connectedness is still an explicit input. -/
theorem actualNativeStockMoment_centerFiber_eq_orbit_of_local
    (ψ:SmoothAction D G E M) (Ω:SymplecticForm E M)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ) (p:M)
    (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set (D→L[ℝ]ℝ))))
    (W:Set M) (hW:IsOpen W) (hpW:p∈W)
    (hLoc:∀q∈W,μ q=μ p→q∈ψ.orbit p) :
    μ ⁻¹' ({μ p}:Set (D→L[ℝ]ℝ))=ψ.orbit p := by
  let a (g:G) := ψ.action g⁻¹
  let U := ⋃g:G,a g ⁻¹' W
  have hA (g:G) : Continuous (a g) :=
    (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous
  have hU : IsOpen U := isOpen_iUnion (fun g:G↦hW.preimage (hA g))
  let O := fun g:G↦ψ.action g p
  have hO : Continuous O := (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  have hSub : range O⊆U := by
    rintro _ ⟨g,rfl⟩
    refine mem_iUnion.mpr ⟨g,?_⟩
    change ψ.action g⁻¹ (ψ.action g p)∈W
    rwa [←ψ.mul,inv_mul_cancel,ψ.one]
  have hAll (x:M) (hx:x∈U) (hm:μ x=μ p) : x∈range O := by
    obtain ⟨g,hg⟩ := mem_iUnion.mp hx
    have hfx : μ (a g x)=μ p := (actualNativeStockMoment_invariant ψ Ω μ hμ g⁻¹ x).trans hm
    obtain ⟨k,hk⟩ := hLoc (a g x) hg hfx
    refine ⟨g*k,?_⟩
    change ψ.action (g*k) p=x
    change ψ.action k p=ψ.action g⁻¹ x at hk
    rw [ψ.mul,hk,←ψ.mul,mul_inv_cancel,ψ.one]
  exact connectedMomentFiber_eq_actualOpenOrbit μ (μ p) O hO
    (fun t↦actualNativeStockMoment_invariant ψ Ω μ hμ t p) hConn U hU hSub hAll

variable [CompactSpace M]

omit [T2Space M] in
/-- The pointwise local maximum globalizes on the original compact
source if the exact central vector fiber is a single orbit and
the original moment image is convex. No scalar level theory is
used in this bridge, and neither global assumption is invented. -/
theorem actualNativeStockMoment_globalSupport_of_centerFiberOrbit
    (ψ:SmoothAction D G E M) (Ω:SymplecticForm E M)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ) (p:M) (v:D)
    (hCv:Convex ℝ (range μ))
    (hFiber:μ ⁻¹' ({μ p}:Set (D→L[ℝ]ℝ))=ψ.orbit p)
    (hLocal:IsLocalMax (fun x:M↦μ x v) p) :
    ∀x:M,μ x v≤μ p v := by
  let ℓ : (D→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ v
  apply actualConvexMoment_globalSupport_of_fiberwise_localMax μ hμ.smooth.continuous hCv p ℓ
  intro q hq
  have hqF : q∈μ ⁻¹' ({μ p}:Set (D→L[ℝ]ℝ)) := hq
  rw [hFiber] at hqF
  obtain ⟨g,rfl⟩ := hqF
  exact actualNativeStockMoment_localMax_on_orbit ψ Ω μ hμ p v hLocal g

variable {I J:Type} [Fintype I] [DecidableEq I] [PreconnectedSpace M]

/-- The original positive primitive maxima give supporting
directions once the explicitly named original central-fiber and
convex-image certificates are available. No scalar connectedness
claim is smuggled into this interface. -/
theorem exists_actualOriginalPrimitiveGlobalSupports_of_localCentralOrbit
    (ψ:SmoothAction D G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*(I→Circle)) (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set (D→L[ℝ]ℝ))))
    (W₀:Set M) (hW₀:IsOpen W₀) (hpW₀:p∈W₀)
    (hLoc:∀q∈W₀,μ q=μ p→q∈ψ.orbit p) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(hK:Finite K)(_b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        letI : Finite K := hK
        letI : Fintype K := Fintype.ofFinite K
        ∃ L:ActualIntegralSliceCharacterBasis χ φ A,
          finrank ℂ W=Fintype.card I ∧ ∀k:K,∀q:M,
            μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))≤
              μ p (actualMarkedAmbientCircleVelocity C (L.primitive k)) := by
  have hF := actualNativeStockMoment_centerFiber_eq_orbit_of_local ψ Ω μ hμ p hConn W₀ hW₀ hpW₀ hLoc
  obtain ⟨W,P,K,hK,b,φ,A,L,_e,hRank,_hp,_h0,_hBase,hOriginal⟩ :=
    exists_actualOriginalPrimitiveMomentLocalMaxima ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  refine ⟨W,P,K,hK,b,φ,A,L,hRank,?_⟩
  intro k
  obtain ⟨_c,_A,_V,_hA,_hCA,_hV,_hp,_hVe,hm,_hEq⟩ := hOriginal k
  exact actualNativeStockMoment_globalSupport_of_centerFiberOrbit ψ Ω μ hμ p
    (actualMarkedAmbientCircleVelocity C (L.primitive k)) hCv hF hm

#print axioms actualNativeStockMoment_localMax_on_orbit
#print axioms actualNativeStockMoment_centerFiber_eq_orbit_of_local
#print axioms actualNativeStockMoment_globalSupport_of_centerFiberOrbit
#print axioms exists_actualOriginalPrimitiveGlobalSupports_of_localCentralOrbit
end CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
