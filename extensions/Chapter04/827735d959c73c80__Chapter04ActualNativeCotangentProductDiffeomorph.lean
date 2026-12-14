import CannasHarness.Chapter04ActualNativeCotangentProductCharts
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Turn the literal same-carrier splitting into the native
diffeomorphism by using the true product and inverse cotangent
chart germs for both directions. No topology is replaced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,E×F)
local notation "CA" => NativeCot (E := E) (M := M)
local notation "CB" => NativeCot (E := F) (M := N)
local notation "CC" => NativeCot (E := E×F) (M := M×N)
local notation "ICA" => ModelWithCorners.prod IE 𝓘(ℝ,CDual E)
local notation "ICB" => ModelWithCorners.prod IF 𝓘(ℝ,CDual F)
local notation "ICC" => ModelWithCorners.prod IB 𝓘(ℝ,CDual (E×F))
local notation "ICQ" => ModelWithCorners.prod ICA ICB
local notation "IP" => 𝓘(ℝ,CPhase (E×F))
local notation "IQ" => 𝓘(ℝ,CPhase E × CPhase F)

theorem cotActualExt_source_iff {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
    (a : X) (z : NativeCot (E := V) (M := X)) :
    z ∈ (cotExtChart (E := V) a).source ↔ z.proj ∈ (chartAt V a).source := by
  rw [cotExt_toPartialEquiv]
  change z ∈ (cotChart (E := V) a).source ↔ _
  rw [cotChart_source]
  rfl

theorem cotActualExt_smoothAt_source {V H Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace Z] [ChartedSpace H Z]
    (I₀ : ModelWithCorners ℝ V H) [IsManifold I₀ ∞ Z]
    (a z : Z) (hz : z ∈ (extChartAt I₀ a).source) :
    ContMDiffAt I₀ 𝓘(ℝ,V) ∞ (extChartAt I₀ a) z := by
  have hs : z ∈ (chartAt H a).source := (extChartAt_source I₀ a) ▸ hz
  exact ((contMDiffOn_extChartAt (I := I₀) (n := ∞) (x := a)) z hs).contMDiffAt
    ((chartAt H a).open_source.mem_nhds hs)

theorem cotProductSplit_contMDiff :
    ContMDiff ICC ICQ ∞ (cotProductSplit : CC → CA × CB) := by
  intro z
  let a := z.proj.1
  let b := z.proj.2
  let K := cotExtChart (E := E×F) (a,b)
  let KA := cotExtChart (E := E) a
  let KB := cotExtChart (E := F) b
  let L := KA.prod KB
  let T : CC → CA × CB := cotProductSplit
  let J : CPhase (E×F) →L[ℝ] CPhase E × CPhase F := splitPhaseCLM
  have hKsrc : z ∈ K.source :=
    cotProduct_ext_source a b z ⟨mem_chart_source E a,mem_chart_source F b⟩
  have hKso : IsOpen K.source := isOpen_extChartAt_source _
  have hK : ContMDiffAt ICC IP ∞ K z :=
    cotActualExt_smoothAt_source ICC (zeroCot (E := E×F) (a,b)) z hKsrc
  have hLsource (w : CC) (hw : w ∈ K.source) : T w ∈ L.source := by
    have h : w.proj ∈ cotProductMarked (E := E) (F := F) a b :=
      (cotActualExt_source_iff (V := E×F) (a,b) w).1 hw
    exact ⟨cotSingle_ext_source a (T w).1 h.1,cotSingle_ext_source b (T w).2 h.2⟩
  have hchart (w : CC) (hw : w ∈ K.source) : L (T w) = J (K w) :=
    cotProductSplit_in_chart a b w ((cotActualExt_source_iff (V := E×F) (a,b) w).1 hw)
  have ht : J (K z) ∈ L.target := (hchart z hKsrc) ▸ L.map_source (hLsource z hKsrc)
  have he : extChartAt ICQ (zeroCot (E := E) a,zeroCot (E := F) b) = L :=
    cotProduct_target_chart a b
  have hOut : ContMDiffAt IQ ICQ ∞ L.symm (J (K z)) := by
    rw [← he] at ht ⊢
    exact ((contMDiffOn_extChartAt_symm (I := ICQ) (n := ∞)
      (zeroCot (E := E) a,zeroCot (E := F) b)) _ ht).contMDiffAt
        ((isOpen_extChartAt_target _).mem_nhds ht)
  have hJ : ContMDiffAt IP IQ ∞ J (K z) := J.contDiff.contDiffAt.contMDiffAt
  have hC : ContMDiffAt ICC ICQ ∞ (L.symm ∘ J ∘ K) z := hOut.comp z (hJ.comp z hK)
  have hlocal : T =ᶠ[𝓝 z] L.symm ∘ J ∘ K := by
    filter_upwards [hKso.mem_nhds hKsrc] with w hw
    exact (L.left_inv (hLsource w hw)).symm.trans (congrArg L.symm (hchart w hw))
  exact hC.congr_of_eventuallyEq hlocal

theorem cotProductJoin_contMDiff :
    ContMDiff ICQ ICC ∞ (cotProductJoin : CA × CB → CC) := by
  intro z
  let a := z.1.proj
  let b := z.2.proj
  let K := cotExtChart (E := E×F) (a,b)
  let KA := cotExtChart (E := E) a
  let KB := cotExtChart (E := F) b
  let L := KA.prod KB
  let T : CA × CB → CC := cotProductJoin
  let J : (CPhase E × CPhase F) →L[ℝ] CPhase (E×F) := joinPhaseCLM
  have hLsrc : z ∈ L.source :=
    ⟨cotSingle_ext_source a z.1 (mem_chart_source E a),
      cotSingle_ext_source b z.2 (mem_chart_source F b)⟩
  have he : extChartAt ICQ (zeroCot (E := E) a,zeroCot (E := F) b) = L :=
    cotProduct_target_chart a b
  have hLo : IsOpen L.source := by rw [← he]; exact isOpen_extChartAt_source _
  have hL : ContMDiffAt ICQ IQ ∞ L z := by
    rw [← he] at hLsrc ⊢
    exact cotActualExt_smoothAt_source ICQ (zeroCot (E := E) a,zeroCot (E := F) b) z hLsrc
  have hKsource (w : CA × CB) (hw : w ∈ L.source) : T w ∈ K.source :=
    cotProduct_ext_source a b (T w)
      ⟨(cotActualExt_source_iff a w.1).1 hw.1,(cotActualExt_source_iff b w.2).1 hw.2⟩
  have hchart (w : CA × CB) (hw : w ∈ L.source) : K (T w) = J (L w) :=
    cotProductJoin_in_chart a b w
      ((cotActualExt_source_iff a w.1).1 hw.1) ((cotActualExt_source_iff b w.2).1 hw.2)
  have ht : J (L z) ∈ K.target := (hchart z hLsrc) ▸ K.map_source (hKsource z hLsrc)
  have hOut : ContMDiffAt IP ICC ∞ K.symm (J (L z)) :=
    ((contMDiffOn_extChartAt_symm (I := ICC) (n := ∞) (zeroCot (E := E×F) (a,b)))
      _ ht).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds ht)
  have hJ : ContMDiffAt IQ IP ∞ J (L z) := J.contDiff.contDiffAt.contMDiffAt
  have hC : ContMDiffAt ICQ ICC ∞ (K.symm ∘ J ∘ L) z := hOut.comp z (hJ.comp z hL)
  have hlocal : T =ᶠ[𝓝 z] K.symm ∘ J ∘ L := by
    filter_upwards [hLo.mem_nhds hLsrc] with w hw
    exact (K.left_inv (hKsource w hw)).symm.trans (congrArg K.symm (hchart w hw))
  exact hC.congr_of_eventuallyEq hlocal

/-- The actual global identification T*(X₁×X₂) ≃ T*X₁×T*X₂
on their original stock smooth structures. -/
def nativeCotangentProductDiffeomorph : CC ≃ₘ⟮ICC,ICQ⟯ (CA × CB) where
  toEquiv := cotProductEquiv
  contMDiff_toFun := cotProductSplit_contMDiff
  contMDiff_invFun := cotProductJoin_contMDiff

theorem nativeCotangentProductDiffeomorph_base (z : CC) :
    (((nativeCotangentProductDiffeomorph : CC ≃ₘ⟮ICC,ICQ⟯ (CA × CB)) z).1.proj,
      ((nativeCotangentProductDiffeomorph : CC ≃ₘ⟮ICC,ICQ⟯ (CA × CB)) z).2.proj) = z.proj := rfl

#print axioms cotProductSplit_contMDiff
#print axioms cotProductJoin_contMDiff
#print axioms nativeCotangentProductDiffeomorph
#print axioms nativeCotangentProductDiffeomorph_base
end CannasHarness.Smooth.Ch04ActualCotangentProduct
