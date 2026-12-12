import CannasHarness.Chapter28ActualAffineWallStabilizerTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualAffineMomentWallStabilizers
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualAffineMomentWallsStabilizer
open CannasHarness.Chapter28ActualAffineWallStabilizerTorus

variable {J N I K E M S Y : Type}
  [Fintype J] [Fintype N] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "X" => (L×(Y×S))
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockMixed : ChartedSpace (D×(Y×S)) X := prodChartedSpace D L (Y×S) (Y×S)

variable (ψ:SmoothAction (CircleProductModel N) (N→Circle) E M) (μ:M→CircleProductModel N→L[ℝ]ℝ)
  (H:Subgroup (N→Circle)) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
  (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
  (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
  (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
    integerTorusHom (fun n i↦B (Sum.inl i) n) a)
  (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
  (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)

include χ hR hMark hPhase hγ

local notation "ι" => (integerTorusHom (fun n i↦B (Sum.inl i) n))
local notation "ctr" => μ (chart.nativeChart (1,0,0))
local notation "v" => (fun i:I↦actualStockPeriodExponentialJet (R (Sum.inl i)))

/-- One genuinely collapsed marker and another genuinely noncollapsed
marker at the same original point give different stabilizer outcomes. -/
theorem raw_original_same_point_retained_and_lost_wall
    (p:M) (hp:p∈chart.nativeChart.target) (i j:I)
    (hi:μ p (v i)=ctr (v i)) (hj:μ p (v j)≠ctr (v j))
    (a:Circle) (ha:a≠1) :
    ι (Pi.mulSingle i a)∈ψ.stabilizer p ∧ ι (Pi.mulSingle j a)∉ψ.stabilizer p := by
  have h := actualStockAffineChart_primitivePhase_fixes_iff_wall ψ μ H χ ρ Ψ κ B R hR hMark hPhase
    γ hγ chart p hp
  exact ⟨(h i a ha).mpr hi,fun hm↦hj ((h j a ha).mp hm)⟩

omit [DecidableEq I] in
/-- Two actual chart-target points on the same original moment level
have the same embedded subgroup, without assuming a missing orbit model. -/
theorem raw_same_literal_moment_same_embedded_stabilizer
    (p q:M) (hp:p∈chart.nativeChart.target) (hq:q∈chart.nativeChart.target) (he:μ p=μ q) :
    ψ.stabilizer p=ψ.stabilizer q := by
  apply Subgroup.ext
  intro g
  rw [actualStockAffineChart_target_full_stabilizer_iff_walls ψ μ H χ ρ Ψ κ B R hR hMark
      hPhase γ hγ chart p hp g,
    actualStockAffineChart_target_full_stabilizer_iff_walls ψ μ H χ ρ Ψ κ B R hR hMark
      hPhase γ hγ chart q hq g,he]

/-- Exactly one retained wall gives the literal marked circle, with
the actual inclusion, continuous inverse and no additional symmetry. -/
theorem raw_original_one_wall_genuine_circle
    (p:M) (hp:p∈chart.nativeChart.target) (i₀:I)
    (hw:∀ i:I,μ p (v i)=ctr (v i) ↔ i=i₀) :
    ∃e:Circle≃*ψ.stabilizer p,(∀a:Circle,(e a).val=ι (Pi.mulSingle i₀ a)) ∧
      Continuous e ∧ Continuous e.symm := by
  let W := actualAffineMomentWalls R ctr (μ p)
  obtain ⟨e,he,hc,hic⟩ := exists_actualStockAffineWallStabilizerTorus ψ μ H χ ρ Ψ κ B R hR hMark
    hPhase γ hγ chart p hp
  let z : W := ⟨i₀,(hw i₀).mpr rfl⟩
  have hz (b:W) : b=z := Subtype.ext ((hw b.val).mp b.property)
  let c : Circle≃*(W→Circle) :=
    { toFun := fun a _↦a
      invFun := fun b↦b z
      left_inv := fun _↦rfl
      right_inv := fun b↦funext fun i↦congrArg b (hz i).symm
      map_mul' := fun _ _↦rfl }
  have hExtend (a:Circle) : actualWallPhaseExtend W (c a)=Pi.mulSingle i₀ a := by
    funext i
    by_cases h:i=i₀
    · subst i
      rw [Pi.mulSingle_eq_same]
      exact actualWallPhaseExtend_at_wall W (c a) z
    · rw [Pi.mulSingle_eq_of_ne (M:=fun _ : I↦Circle) h a]
      exact actualWallPhaseExtend_off_wall W (c a) i (fun hi↦h ((hw i).mp hi))
  have hcc : Continuous c := continuous_pi (fun _↦continuous_id)
  have hci : Continuous c.symm := continuous_apply z
  refine ⟨c.trans e,?_,hc.comp hcc,hci.comp hic⟩
  intro a
  have h := he (c a)
  rwa [hExtend] at h

#print axioms raw_original_same_point_retained_and_lost_wall
#print axioms raw_same_literal_moment_same_embedded_stabilizer
#print axioms raw_original_one_wall_genuine_circle
end CannasHarness.RawActualAffineMomentWallStabilizers
