import CannasHarness.Chapter28ActualPositiveSliceRadiusVariation
import CannasHarness.Chapter28ActualAffineMomentWallsStabilizer

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAffineWallMomentSection
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualAffineMomentWallsStabilizer
open CannasHarness.Chapter28ActualPositiveSliceRadiusVariation

variable {J N I K E M S Y : Type}
  [Fintype J] [Fintype N] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "X" => (L×(Y×S))
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Iᵥ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₓ" => 𝓘(ℝ,D×(Y×S))
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockMixed : ChartedSpace (D×(Y×S)) X := prodChartedSpace D L (Y×S) (Y×S)

omit [Fintype K] in
theorem actualAffineChart_signed_component_value
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (γ:ℝ) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (x:X) (hx:x∈chart.nativeChart.source) (i:I) :
    let b := actualBookMarkedNativeBasis R
    μ (chart.nativeChart x) (b (Sum.inl i))=
      μ (chart.nativeChart (1,0,0)) (b (Sum.inl i))-γ*Complex.normSq (Ψ x.2.2 (κ i)) := by
  dsimp only
  rw [chart.affine x hx,actualBookMarkedNativeBasis_apply]
  simp only [add_apply,chart.linear_active,add_zero,chart.tail_active,sub_eq_add_neg]

/-- A genuinely native local smooth moment section through any
actual chart point, along its literal relative affine face. The
map is constructed on an ambient open set; it leaves all retained
wall coordinates fixed, exactly reads all other coordinates, and
does not pass through a square root at a collapsed axis. -/
theorem exists_actualStockAffineWall_momentSection
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (p:M) (hp:p∈chart.nativeChart.target) :
    let c := μ p
    let c₀ := μ (chart.nativeChart (1,0,0))
    let b := actualBookMarkedNativeBasis R
    let W := actualAffineMomentWalls R c₀ c
    ∃ (U:Set V) (σ:V→M), IsOpen U ∧ c∈U ∧ ContMDiffOn Iᵥ Iₘ ∞ σ U ∧ σ c=p ∧
      ∀q∈U,σ q∈chart.nativeChart.target ∧
        actualAffineMomentWalls R c₀ (μ (σ q))=W ∧
        (∀i∈W,μ (σ q) (b (Sum.inl i))=c (b (Sum.inl i))) ∧
        (∀i∉W,μ (σ q) (b (Sum.inl i))=q (b (Sum.inl i))) ∧
        (∀j:J,μ (σ q) (b (Sum.inr j))=q (b (Sum.inr j))) ∧
        (μ (σ q)=q ↔ ∀i∈W,q (b (Sum.inl i))=c (b (Sum.inl i))) := by
  let x := chart.nativeChart.symm p
  have hx : x∈chart.nativeChart.source := chart.nativeChart.symm.map_source hp
  have hp₀ : chart.nativeChart x=p := chart.nativeChart.right_inv hp
  let c := μ p
  let c₀ := μ (chart.nativeChart (1,0,0))
  let b := actualBookMarkedNativeBasis R
  let W := actualAffineMomentWalls R c₀ c
  let z := Ψ x.2.2
  let r (q:V) (k:K) := (c₀ (b (Sum.inl (κ.symm k)))-q (b (Sum.inl (κ.symm k))))/γ
  have hDiff (k:K) : ContDiff ℝ ∞ (fun q:V↦r q k) := by
    exact (contDiff_const.sub ((ContinuousLinearMap.apply ℝ ℝ (b (Sum.inl (κ.symm k)))).contDiff)).div_const γ
  have hCₓ (i:I) : c (b (Sum.inl i))=c₀ (b (Sum.inl i))-γ*Complex.normSq (z (κ i)) := by
    have h := actualAffineChart_signed_component_value ψ μ H ρ Ψ κ B R γ chart x hx i
    change μ (chart.nativeChart x) (b (Sum.inl i))=c₀ (b (Sum.inl i))-γ*Complex.normSq (z (κ i)) at h
    rwa [hp₀] at h
  have hr₀ (k:K) : r c k=Complex.normSq (z k) := by
    change (c₀ (b (Sum.inl (κ.symm k)))-c (b (Sum.inl (κ.symm k))))/γ=Complex.normSq (z k)
    rw [hCₓ,κ.apply_symm_apply]
    apply (div_eq_iff hγ).mpr
    ring
  obtain ⟨O,hO,hcO,hζ,hζ₀,hζp⟩ := exists_actualPositiveSliceRadiusVariation z r hDiff c hr₀
  let ζ (q:V) (k:K) := actualPositiveSliceRadiusVariation (z k) (r q k)
  let w (q:V) := Ψ.symm (ζ q)
  have hw : ContDiffOn ℝ ∞ w O := Ψ.symm.contDiff.comp_contDiffOn hζ
  have hwζ (q:V) : Ψ (w q)=ζ q := Ψ.apply_symm_apply (ζ q)
  have hw₀ : w c=x.2.2 := by
    change Ψ.symm (ζ c)=x.2.2
    rw [show ζ c=z from hζ₀]
    exact Ψ.symm_apply_apply x.2.2
  let g (q:V) (j:J) := (q-c₀-chart.tail (w q)) (b (Sum.inr j))
  let y (q:V) := chart.coframe.symm (g q)
  have htail : ContDiffOn ℝ ∞ (fun q:V↦chart.tail (w q)) O :=
    chart.tail_smooth.comp_contDiffOn hw
  have hg : ContDiffOn ℝ ∞ g O := by
    apply contDiffOn_pi.mpr
    intro j
    exact (ContinuousLinearMap.apply ℝ ℝ (b (Sum.inr j))).contDiff.comp_contDiffOn
      ((contDiffOn_id.sub contDiffOn_const).sub htail)
  have hy : ContDiffOn ℝ ∞ y O := chart.coframe.symm.contDiff.comp_contDiffOn hg
  have hcChart : c=c₀+chart.lin x.2.1+chart.tail x.2.2 := by
    have h := chart.affine x hx
    rwa [hp₀] at h
  have hg₀ : g c=chart.coframe x.2.1 := by
    funext j
    change (c-c₀-chart.tail (w c)) (b (Sum.inr j))=chart.coframe x.2.1 j
    have he : c-c₀-chart.tail (w c)=chart.lin x.2.1 := by
      rw [hw₀,hcChart]
      abel
    rw [he,actualBookMarkedNativeBasis_apply,chart.linear_free]
  have hy₀ : y c=x.2.1 := (congrArg chart.coframe.symm hg₀).trans (chart.coframe.symm_apply_apply _)
  let F (q:V) : X := (x.1,y q,w q)
  have hF : ContMDiffOn Iᵥ Iₓ ∞ F O := by
    rw [modelWithCornersSelf_prod (E:=D) (F:=Y×S)]
    exact (contMDiffOn_const : ContMDiffOn Iᵥ 𝓘(ℝ,D) ∞ (fun _ : V↦x.1) O).prodMk
      (hy.prodMk hw).contMDiffOn
  have hF₀ : F c=x := Prod.ext rfl (Prod.ext hy₀ hw₀)
  let U := O∩F ⁻¹' chart.nativeChart.source
  let σ (q:V) := chart.nativeChart (F q)
  have hU : IsOpen U := hF.continuousOn.isOpen_inter_preimage hO chart.nativeChart.open_source
  have hUc : c∈U := ⟨hcO,by change F c∈chart.nativeChart.source; rwa [hF₀]⟩
  have hσ : ContMDiffOn Iᵥ Iₘ ∞ σ U :=
    chart.nativeChart.contMDiffOn.comp (hF.mono inter_subset_left) inter_subset_right
  refine ⟨U,σ,hU,hUc,hσ,?_,?_⟩
  · change chart.nativeChart (F c)=p
    rw [hF₀]
    exact hp₀
  · intro q hq
    have hqF : F q∈chart.nativeChart.source := hq.2
    have hC (i:I) : μ (σ q) (b (Sum.inl i))=
        c₀ (b (Sum.inl i))-γ*Complex.normSq (ζ q (κ i)) := by
      have h := actualAffineChart_signed_component_value ψ μ H ρ Ψ κ B R γ chart (F q) hqF i
      change μ (σ q) (b (Sum.inl i))=c₀ (b (Sum.inl i))-γ*Complex.normSq (Ψ (w q) (κ i)) at h
      rwa [hwζ] at h
    have hW (i:I) : i∈W ↔ z (κ i)=0 := by
      have h := actualStockAffineChart_wall_iff_zeroSlice ψ μ H ρ Ψ κ B R γ hγ chart x hx i
      rwa [hp₀] at h
    have hPres : actualAffineMomentWalls R c₀ (μ (σ q))=W := by
      ext i
      have h := actualStockAffineChart_wall_iff_zeroSlice ψ μ H ρ Ψ κ B R γ hγ chart (F q) hqF i
      change i∈actualAffineMomentWalls R c₀ (μ (σ q)) ↔ Ψ (w q) (κ i)=0 at h
      rw [hwζ] at h
      exact h.trans (((hζp q hq.1 (κ i)).1).trans (hW i).symm)
    have hKeep (i:I) (hi:i∈W) : μ (σ q) (b (Sum.inl i))=c (b (Sum.inl i)) := by
      have hz := (hW i).mp hi
      have hzq : ζ q (κ i)=0 := ((hζp q hq.1 (κ i)).1).mpr hz
      rw [hC,hCₓ,hzq,hz]
    have hRead (i:I) (hi:i∉W) : μ (σ q) (b (Sum.inl i))=q (b (Sum.inl i)) := by
      have hz : z (κ i)≠0 := fun he↦hi ((hW i).mpr he)
      have hrq : Complex.normSq (ζ q (κ i))=r q (κ i) := (hζp q hq.1 (κ i)).2 hz
      rw [hC,hrq]
      change c₀ (b (Sum.inl i))-γ*((c₀ (b (Sum.inl (κ.symm (κ i))))-
        q (b (Sum.inl (κ.symm (κ i)))))/γ)=q (b (Sum.inl i))
      rw [κ.symm_apply_apply,mul_div_cancel₀ _ hγ]
      ring
    have hFree (j:J) : μ (σ q) (b (Sum.inr j))=q (b (Sum.inr j)) := by
      have hh : μ (σ q)=c₀+chart.lin (y q)+chart.tail (w q) := chart.affine (F q) hqF
      have hz : chart.coframe (y q) j=g q j := congrFun (chart.coframe.apply_symm_apply (g q)) j
      have hlin : chart.lin (y q) (b (Sum.inr j))=g q j := by
        rw [actualBookMarkedNativeBasis_apply,chart.linear_free,hz]
      rw [hh]
      simp only [add_apply,hlin,g,sub_apply]
      ring
    refine ⟨chart.nativeChart.map_source hqF,hPres,hKeep,hRead,hFree,?_⟩
    constructor
    · intro h i hi
      simpa only [h] using hKeep i hi
    · intro h
      have he : (μ (σ q)).toLinearMap=q.toLinearMap := b.ext (fun k↦by
        change μ (σ q) (b k)=q (b k)
        cases k with
        | inl i =>
          by_cases hi:i∈W
          · exact (hKeep i hi).trans (h i hi).symm
          · exact hRead i hi
        | inr j => exact hFree j)
      exact ContinuousLinearMap.ext (fun a↦LinearMap.congr_fun he a)

#print axioms actualAffineChart_signed_component_value
#print axioms exists_actualStockAffineWall_momentSection
end CannasHarness.Chapter28ActualAffineWallMomentSection
