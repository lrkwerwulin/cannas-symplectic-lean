import CannasHarness.Chapter28ActualAffineMomentWallsStabilizer

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAffineWallStabilizerTorus
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualAffineMomentWallsStabilizer

variable {I:Type}

/-- Extension by the identity away from the actual retained wall
indices. This works at a corner and with no retained walls. -/
def actualWallPhaseExtend (W:Set I) : (W→Circle)→*(I→Circle) := by
  classical
  refine ⟨⟨fun a i↦if h:i∈W then a ⟨i,h⟩ else 1,?_⟩,?_⟩
  · funext i
    by_cases hi:i∈W <;> simp [hi]
  · intro a b
    funext i
    by_cases hi:i∈W <;> simp [hi]

theorem actualWallPhaseExtend_at_wall (W:Set I) (a:W→Circle) (i:W) :
    actualWallPhaseExtend W a i.val=a i := by
  classical
  simp [actualWallPhaseExtend,i.property]

theorem actualWallPhaseExtend_off_wall (W:Set I) (a:W→Circle) (i:I) (hi:i∉W) :
    actualWallPhaseExtend W a i=1 := by
  classical
  simp [actualWallPhaseExtend,hi]

theorem actualWallPhaseExtend_continuous (W:Set I) :
    Continuous (actualWallPhaseExtend W) := by
  apply continuous_pi
  intro i
  by_cases hi:i∈W
  · exact (continuous_apply (⟨i,hi⟩:W)).congr
      (fun a↦(actualWallPhaseExtend_at_wall W a ⟨i,hi⟩).symm)
  · exact continuous_const.congr (fun a↦(actualWallPhaseExtend_off_wall W a i hi).symm)

variable {J N K E M S Y : Type}
  [Fintype J] [Fintype N] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "X" => (L×(Y×S))
local notation "DI" => CircleProductModel I
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockLeft : ChartedSpace DI (I→Circle) := standardCircleProductChartedSpace I
local instance stockMixed : ChartedSpace (D×(Y×S)) X := prodChartedSpace D L (Y×S) (Y×S)

omit [Fintype J] in
theorem actualAffineMarkedActiveMonomial_injective
    (H:Subgroup G) (χ:H≃*(K→Circle)) (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ))
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a) :
    Injective (integerTorusHom (fun n i↦B (Sum.inl i) n)) := by
  intro a b h
  have he : χ.symm (fun k↦a (κ.symm k))=χ.symm (fun k↦b (κ.symm k)) :=
    Subtype.ext ((hMark a).trans (h.trans (hMark b).symm))
  have hχ := χ.symm.injective he
  funext i
  simpa only [κ.symm_apply_apply] using congrFun hχ (κ i)

/-- An actual topological group isomorphism onto the full original
stabilizer, with the physical ambient inclusion verified on every
phase. The result is not a Lie-algebra-only stabilizer statement. -/
theorem exists_actualStockAffineWallStabilizerTorus
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (p:M) (hp:p∈chart.nativeChart.target) :
    let W := actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ p)
    ∃ e : (W→Circle)≃*ψ.stabilizer p,
      (∀ a:W→Circle,(e a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) (actualWallPhaseExtend W a)) ∧
      Continuous e ∧ Continuous e.symm := by
  let W := actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ p)
  let α := integerTorusHom (fun n i↦B (Sum.inl i) n)
  let f := α.comp (actualWallPhaseExtend W)
  have hAt (g:G) := actualStockAffineChart_target_full_stabilizer_iff_walls ψ μ H χ ρ Ψ κ B R hR hMark
    hPhase γ hγ chart p hp g
  have hm (a:W→Circle) : f a∈ψ.stabilizer p :=
    (hAt _).mpr ⟨actualWallPhaseExtend W a,rfl,actualWallPhaseExtend_off_wall W a⟩
  let fH : (W→Circle)→*(ψ.stabilizer p) :=
    ⟨⟨fun a↦⟨f a,hm a⟩,Subtype.ext (map_one f)⟩,fun a b↦Subtype.ext (map_mul f a b)⟩
  have hInj : Injective fH := by
    intro a b he
    have hf : f a=f b := congrArg Subtype.val he
    have h := actualAffineMarkedActiveMonomial_injective H χ κ B hMark hf
    funext i
    exact (actualWallPhaseExtend_at_wall W a i).symm.trans
      ((congrFun h i.val).trans (actualWallPhaseExtend_at_wall W b i))
  have hSur : Surjective fH := by
    intro g
    obtain ⟨b,hb,hS⟩ := (hAt g.val).mp g.property
    let a : W→Circle := fun i↦b i.val
    have hE : actualWallPhaseExtend W a=b := by
      funext i
      by_cases hW:i∈W
      · exact actualWallPhaseExtend_at_wall W a ⟨i,hW⟩
      · exact (actualWallPhaseExtend_off_wall W a i hW).trans (hS i hW).symm
    refine ⟨a,Subtype.ext ?_⟩
    change α (actualWallPhaseExtend W a)=g.val
    exact (congrArg α hE).trans hb.symm
  let e : (W→Circle)≃*(ψ.stabilizer p) := MulEquiv.ofBijective fH ⟨hInj,hSur⟩
  have hf : Continuous f := (integerTorusHom_smooth (fun n i↦B (Sum.inl i) n)).continuous.comp
    (actualWallPhaseExtend_continuous W)
  have he : Continuous e := hf.subtype_mk _
  let u := Continuous.homeoOfEquivCompactToT2 (f:=e.toEquiv) he
  exact ⟨e,fun _↦rfl,he,u.continuous_symm⟩

#print axioms actualWallPhaseExtend_at_wall
#print axioms actualWallPhaseExtend_off_wall
#print axioms actualWallPhaseExtend_continuous
#print axioms actualAffineMarkedActiveMonomial_injective
#print axioms exists_actualStockAffineWallStabilizerTorus
end CannasHarness.Chapter28ActualAffineWallStabilizerTorus
