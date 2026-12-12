import CannasHarness.Chapter28ActualAffineWallMomentDerivative

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualAffineWallMomentSection
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualAffineMomentWallsStabilizer
open CannasHarness.Chapter28ActualAffineWallMomentSection
open CannasHarness.Chapter28ActualAffineWallMomentDerivative

variable {J N I K E M S Y : Type}
  [Fintype J] [Fintype N] [Fintype I] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "X" => (L×(Y×S))
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᵥ" => 𝓘(ℝ,V)
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockMixed : ChartedSpace (D×(Y×S)) X := prodChartedSpace D L (Y×S) (Y×S)

/-- At an actual nonempty face, a smooth section of the true moment
map takes values in the same embedded stabilizer stratum of the
original manifold. Neither the section nor its stratum is an input. -/
theorem raw_originalRelativeFace_momentSection_sameStabilizer
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (p:M) (hp:p∈chart.nativeChart.target) :
    let W := actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ p)
    let b := actualBookMarkedNativeBasis R
    ∃(U:Set V)(σ:V→M),IsOpen U ∧ μ p∈U ∧ ContMDiffOn Iᵥ Iₘ ∞ σ U ∧ σ (μ p)=p ∧
      ∀ q∈U,(∀ i∈W,q (b (Sum.inl i))=μ p (b (Sum.inl i))) →
        μ (σ q)=q ∧ ψ.stabilizer (σ q)=ψ.stabilizer p := by
  obtain ⟨U,σ,hU,hpU,hσ,hσ₀,hProp⟩ := exists_actualStockAffineWall_momentSection ψ μ H ρ Ψ κ B R γ hγ chart p hp
  refine ⟨U,σ,hU,hpU,hσ,hσ₀,?_⟩
  intro q hq he
  obtain ⟨hT,hW,_,_,_,hEq⟩ := hProp q hq
  refine ⟨hEq.mpr he,?_⟩
  apply Subgroup.ext
  intro a
  rw [actualStockAffineChart_target_full_stabilizer_iff_walls ψ μ H χ ρ Ψ κ B R hR hMark
     hPhase γ hγ chart (σ q) hT a,
   actualStockAffineChart_target_full_stabilizer_iff_walls ψ μ H χ ρ Ψ κ B R hR hMark
     hPhase γ hγ chart p hp a,hW]

omit [Fintype I] in
/-- A released marked direction has its actual unit dual covector
in the true native derivative image, even when another wall is
retained at that exact original point. -/
theorem raw_originalWallDerivative_released_unit_dual
    [IsManifold Iₘ ∞ M]
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hμ:ContMDiff Iₘ Iᵥ ∞ μ)
    (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (p:M) (hp:p∈chart.nativeChart.target)
    (j:I) (hj:j∉actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ p)) :
    let b := actualBookMarkedNativeBasis R
    ∃u:E,(mfderiv Iₘ Iᵥ μ p:E→L[ℝ]V) u=(b.coord (Sum.inl j)).toContinuousLinearMap ∧
      (show V from (mfderiv Iₘ Iᵥ μ p:E→L[ℝ]V) u) (b (Sum.inl j))=1 := by
  classical
  let b := actualBookMarkedNativeBasis R
  let a : V := (b.coord (Sum.inl j)).toContinuousLinearMap
  have h := actualStockAffineWall_moment_differential_range ψ μ hμ H ρ Ψ κ B R γ hγ chart p hp a
  have hz (i:I) (hi:i∈actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ p)) :
      a (b (Sum.inl i))=0 := by
    have hn : i≠j := fun e↦hj (e ▸ hi)
    change b.repr (b (Sum.inl i)) (Sum.inl j)=0
    rw [Basis.repr_self]
    simp [Ne.symm hn]
  obtain ⟨u,hu⟩ := h.mpr hz
  refine ⟨u,hu,?_⟩
  change (show V from (mfderiv Iₘ Iᵥ μ p:E→L[ℝ]V) u) (b (Sum.inl j))=1
  rw [show (mfderiv Iₘ Iᵥ μ p:E→L[ℝ]V) u=a from hu]
  change b.repr (b (Sum.inl j)) (Sum.inl j)=1
  rw [Basis.repr_self,Finsupp.single_eq_same]

#print axioms raw_originalRelativeFace_momentSection_sameStabilizer
#print axioms raw_originalWallDerivative_released_unit_dual
end CannasHarness.RawActualAffineWallMomentSection
