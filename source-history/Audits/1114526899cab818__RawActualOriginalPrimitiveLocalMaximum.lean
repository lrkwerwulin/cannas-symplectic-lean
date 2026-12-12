import CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximumExists

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
open scoped Manifold ContDiff
namespace CannasHarness.RawActualOriginalPrimitiveLocalMaximum
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximumExists

variable {I J N E M:Type} [Fintype I] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- Nonempty original marked stabilizer produces a real
original local maximum with a nontrivial moving plane and
the literal nearby level equality test. -/
theorem raw_original_positive_rank_primitive_local_max
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hPos:0<Fintype.card I) :
    ∃(z:I→ℤ)(e:PartialDiffeomorph Iₘ Iₘ M E ∞)(c:E→L[ℝ]ℂ)(V:Set M),
      let f := fun q:M↦μ q (actualMarkedAmbientCircleVelocity C z)
      Surjective c ∧ IsOpen V ∧ p∈V ∧ V⊆e.source ∧ IsLocalMax f p ∧
        ∀q∈V,f q=f p↔c (e q)=0 := by
  obtain ⟨W,P,K,hK,b,φ,A,L,e,hRank,_hp,_h0,_hBase,hLocal⟩ :=
    exists_actualOriginalPrimitiveMomentLocalMaxima ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  have hc := (Module.finrank_eq_card_basis b).symm.trans hRank
  haveI : Nonempty K := Fintype.card_pos_iff.mp (hc.symm ▸ hPos)
  let k : K := Classical.choice inferInstance
  obtain ⟨c,A,V,_hA,hCA,hOpen,hpV,hVe,hm,hLevel⟩ := hLocal k
  exact ⟨L.primitive k,e,c,V,fun x↦⟨A x,hCA x⟩,hOpen,hpV,hVe,hm,hLevel⟩

#print axioms raw_original_positive_rank_primitive_local_max
end CannasHarness.RawActualOriginalPrimitiveLocalMaximum
