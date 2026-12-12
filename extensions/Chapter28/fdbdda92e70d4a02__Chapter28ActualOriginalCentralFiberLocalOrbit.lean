import CannasHarness.Chapter28ActualPrimitiveCommonEqualityChart
import CannasHarness.Chapter28ActualResidualFiberIFT
import CannasHarness.Chapter28ActualOriginalResidualOrbitJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualPrimitiveCommonEqualityChart
open CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
open CannasHarness.Chapter28ActualResidualFiberIFT
open CannasHarness.Chapter28ActualOriginalResidualMomentJet
open CannasHarness.Chapter28ActualOriginalResidualOrbitJet

variable {N E M:Type} [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "D★" => (Dɢ→L[ℝ]ℝ)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- Actual comparison on the given original normalized chart. The
original central level lies in the fixed complement; its residual
equations there are solved by the actual orbit and its true jet. -/
theorem actualOriginalCentralFiber_localOrbit_on_normalizedChart
    (ψ:SmoothAction Dɢ G E M) (p:M) (Ω:SymplecticForm E M) (μ:M→D★)
    (hμ:IsMomentMap ψ Ω μ) (W:Submodule ℝ E)
    (e:PartialDiffeomorph Iₘ Iₘ M E ∞) (he:e p=0) (hi:e.symm 0=p)
    (hJet:(mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E)
    (V:Set M) (hV:IsOpen V) (hpV:p∈V) (hVs:V⊆e.source) :
    let U := (actualCenterOrbitJet ψ p).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    let Z := Wᵒ[B]
    U⊔W=Uᵒ[B] → IsCompl W Z → (∀q∈V,μ q=μ p→e q∈Z) →
    ∃A:Set M,IsOpen A ∧ p∈A ∧ A⊆V ∧ ∀q∈A,μ q=μ p↔q∈ψ.orbit p := by
  let O := actualCenterOrbitJet ψ p
  let U := O.toLinearMap.range
  let B := actualNativeOrbitBilinear Ω.form p
  let Z := Wᵒ[B]
  let U₀ := U.comap Z.subtype
  dsimp only
  intro hSplit hCW hNear
  obtain ⟨L,hUZ,hf,hDL,_hs,hKL⟩ :=
    actualOriginalResidualMoment_exactJet ψ p Ω μ hμ W e (hVs hpV) he hi hJet hSplit
  obtain ⟨g,o,_hg0,ho0,ho,hDo,hOrbit⟩ :=
    exists_actualOriginalResidualOrbitJet ψ p Ω μ hμ W e he hJet V hV hpV hVs hCW hUZ hNear
  let f : Z→D★ := fun z↦μ (e.symm z.val)
  have hF0 : f 0=μ p := congrArg μ hi
  let H : Set U₀ := {u|ψ.action (g u) p∈V ∧ (o u).val=e (ψ.action (g u) p)}
  have hH : H∈𝓝 (0:U₀) := hOrbit
  have hC : ∀ᶠ u in 𝓝 (0:U₀),f (o u)=f 0 := by
    filter_upwards [hOrbit] with u hu
    change μ (e.symm (o u).val)=f 0
    calc
      μ (e.symm (o u).val)=μ (ψ.action (g u) p) :=
        (congrArg (fun y:E↦μ (e.symm y)) hu.2).trans (congrArg μ (e.left_inv (hVs hu.1)))
      _=μ p := actualNativeStockMoment_invariant ψ Ω μ hμ (g u) p
      _=f 0 := hF0.symm
  obtain ⟨D,hD,hD0,hDOrbit⟩ :=
    exists_localFiber_in_orbit_of_exact_jets U₀ f o L (hf.of_le (by simp)) (ho.of_le (by simp))
      hDL hDo hKL ho0 hC H hH
  obtain ⟨B₁,hB₁,hEq⟩ := (isOpen_induced_iff (f:=(Subtype.val:Z→E))).mp hD
  let A := V∩(e.source∩e ⁻¹' B₁)
  have hA : IsOpen A := hV.inter (e.toOpenPartialHomeomorph.isOpen_inter_preimage hB₁)
  have hB0 : (0:E)∈B₁ := by
    have hZ0 : (0:Z)∈(Subtype.val:Z→E) ⁻¹' B₁ := hEq.symm ▸ hD0
    exact hZ0
  have hpA : p∈A := by
    refine ⟨hpV,hVs hpV,?_⟩
    change e p∈B₁
    rwa [he]
  refine ⟨A,hA,hpA,inter_subset_left,?_⟩
  intro q hq
  constructor
  · intro hqF
    let z : Z := ⟨e q,hNear q hq.1 hqF⟩
    have hzD : z∈D := hEq ▸ (show z∈(Subtype.val:Z→E) ⁻¹' B₁ from hq.2.2)
    have hzF : f z=f 0 := by
      change μ (e.symm (e q))=f 0
      exact (congrArg μ (e.left_inv hq.2.1)).trans (hqF.trans hF0.symm)
    obtain ⟨u,hu,huz⟩ := hDOrbit z hzD hzF
    refine ⟨g u,e.injOn (hVs hu.1) hq.2.1 ?_⟩
    exact hu.2.symm.trans (congrArg Subtype.val huz)
  · rintro ⟨g,rfl⟩
    exact actualNativeStockMoment_invariant ψ Ω μ hμ g p

variable {I J:Type} [Fintype I] [DecidableEq I] [T2Space M] [PreconnectedSpace M]

/-- The raw original central vector fiber is locally the actual
orbit. It uses the common equality locus in the same original
Bochner chart and the actual residual moment and orbit jets.
Neither global convexity nor any fiber connectedness is required. -/
theorem exists_actualOriginalCentralFiber_localOrbit
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*(I→Circle)) (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N) :
    ∃(e:PartialDiffeomorph Iₘ Iₘ M E ∞)(V:Set M),IsOpen V ∧ p∈V ∧ V⊆e.source ∧
      e p=0 ∧ e.symm 0=p ∧ (mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E ∧
      ∀ q∈V,μ q=μ p↔q∈ψ.orbit p := by
  obtain ⟨W,Q,P,K,hK,b,φ,A,L,hUW,_hD,hB,_hRank,hQ,hPhase,_hAmbient⟩ :=
    exists_actualOriginalNativeSliceIntegralCharacterBasis ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨e,V,hV,hpV,hVs,he,hi,hJet,hCW,hEq⟩ :=
    exists_actualOriginalPrimitiveCommonEqualityChart ψ p C χ hMark Ω μ hψ hμ W Q P L hUW hB hQ b hPhase
  have hNear (q:M) (hq:q∈V) (hF:μ q=μ p) : e q∈Wᵒ[actualNativeOrbitBilinear Ω.form p] :=
    (hEq q hq).mp (fun k↦congrArg (fun d:D★↦d (actualMarkedAmbientCircleVelocity C (L.primitive k))) hF)
  obtain ⟨A,hA,hpA,hAV,hOrbit⟩ :=
    actualOriginalCentralFiber_localOrbit_on_normalizedChart ψ p Ω μ hμ W e he hi hJet
      V hV hpV hVs hUW hCW hNear
  exact ⟨e,A,hA,hpA,hAV.trans hVs,he,hi,hJet,hOrbit⟩

variable [CompactSpace M]

/-- The previously explicit one-point original local orbit premise
is now derived. The original convex image and the original
preconnected vector center fiber remain separate inputs. -/
theorem exists_actualOriginalPrimitiveGlobalSupports_of_convexPreconnected
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*(I→Circle)) (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★))) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(hK:Finite K)(_b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        letI : Finite K := hK
        letI : Fintype K := Fintype.ofFinite K
        ∃ L:ActualIntegralSliceCharacterBasis χ φ A,
          finrank ℂ W=Fintype.card I ∧ ∀k:K,∀q:M,
            μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))≤
              μ p (actualMarkedAmbientCircleVelocity C (L.primitive k)) := by
  obtain ⟨_e,V,hV,hpV,_hVs,_he,_hi,_hJet,hOrbit⟩ :=
    exists_actualOriginalCentralFiber_localOrbit ψ p C χ hMark Ω μ hψ hμ hEff hToric
  exact exists_actualOriginalPrimitiveGlobalSupports_of_localCentralOrbit ψ p C χ hMark Ω μ hψ hμ
    hEff hToric hCv hConn V hV hpV (fun q hq hF↦(hOrbit q hq).mp hF)

#print axioms actualOriginalCentralFiber_localOrbit_on_normalizedChart
#print axioms exists_actualOriginalCentralFiber_localOrbit
#print axioms exists_actualOriginalPrimitiveGlobalSupports_of_convexPreconnected
end CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit
