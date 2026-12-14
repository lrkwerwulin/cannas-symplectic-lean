import CannasHarness.Chapter04ActualNativeCotangentProductCanonical

/-! Identify the two blocks of the true product-chart derivative with
the actual derivatives of the two original cotangent charts. This
gives the canonical formula on literal factor tangents, not just
coordinate projections of a model product. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]

local notation "TA" => NativeCot (E := E) (M := X)
local notation "TB" => NativeCot (E := F) (M := Y)
local notation "TS" => NativeCot (E := E×F) (M := X×Y)
local notation "IA" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,E×F) 𝓘(ℝ,CDual (E×F))
local notation "IQ" => ModelWithCorners.prod IA IC
local notation "JA" => 𝓘(ℝ,CPhase E)
local notation "JC" => 𝓘(ℝ,CPhase F)
local notation "JP" => 𝓘(ℝ,CPhase (E×F))
local notation "JQ" => 𝓘(ℝ,CPhase E × CPhase F)

theorem nativeProductCot_chart_jet_blocks (a : X) (b : Y) (z : TA × TB)
    (h₁ : z.1.proj ∈ (chartAt E a).source) (h₂ : z.2.proj ∈ (chartAt F b).source) :
    let K₁ := cotExtChart (E := E) a
    let K₂ := cotExtChart (E := F) b
    (mfderiv IQ JQ (K₁.prod K₂) z : (CPhase E × CPhase F) →L[ℝ] (CPhase E × CPhase F)) =
      (mfderiv IA JA K₁ z.1).prodMap (mfderiv IC JC K₂ z.2) := by
  let K₁ := cotExtChart (E := E) a
  let K₂ := cotExtChart (E := F) b
  have hA : MDifferentiableAt IA JA K₁ z.1 :=
    (cotActualExt_smoothAt_source IA (zeroCot (E := E) a) z.1
      (cotSingle_ext_source a z.1 h₁)).mdifferentiableAt (by simp)
  have hB : MDifferentiableAt IC JC K₂ z.2 :=
    (cotActualExt_smoothAt_source IC (zeroCot (E := F) b) z.2
      (cotSingle_ext_source b z.2 h₂)).mdifferentiableAt (by simp)
  have H : (mfderiv IQ (ModelWithCorners.prod JA JC) (Prod.map K₁ K₂) z :
      (CPhase E × CPhase F) →L[ℝ] (CPhase E × CPhase F)) =
        (mfderiv IA JA K₁ z.1).prodMap (mfderiv IC JC K₂ z.2) :=
    mfderiv_prodMap (p := z) hA hB
  rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod] at H
  exact H

theorem nativeCotangentProduct_canonical_sum_of_actual_factor_pulls
    (a : X) (b : Y) (z : TS) (hz : z.proj ∈ cotProductMarked (E := E) (F := F) a b)
    (u v : TangentSpace IS z) :
    let z' := cotProductSplit z
    let du := mfderiv IS IQ cotProductSplit z u
    let dv := mfderiv IS IQ cotProductSplit z v
    let K₁ := cotExtChart (E := E) a
    let K₂ := cotExtChart (E := F) b
    let K := cotExtChart (E := E×F) (a,b)
    bookCanonical (mfderiv IS JP K z u) (mfderiv IS JP K z v) =
      bookCanonical (mfderiv IA JA K₁ z'.1 du.1) (mfderiv IA JA K₁ z'.1 dv.1) +
      bookCanonical (mfderiv IC JC K₂ z'.2 du.2) (mfderiv IC JC K₂ z'.2 dv.2) := by
  let z' := cotProductSplit z
  let D₁ : CPhase E →L[ℝ] CPhase E := mfderiv IA JA (cotExtChart (E := E) a) z'.1
  let D₂ : CPhase F →L[ℝ] CPhase F := mfderiv IC JC (cotExtChart (E := F) b) z'.2
  let K := cotExtChart (E := E×F) (a,b)
  let L := (cotExtChart (E := E) a).prod (cotExtChart (E := F) b)
  let S := cotProductSplit (E := E) (F := F) (M := X) (N := Y)
  have h := nativeCotangentProduct_canonical_split_in_charts a b z hz u v
  have hl : (mfderiv IQ JQ L z' : (CPhase E × CPhase F) →L[ℝ] (CPhase E × CPhase F)) =
      D₁.prodMap D₂ :=
    nativeProductCot_chart_jet_blocks a b z' hz.1 hz.2
  let U : CPhase E × CPhase F := mfderiv IS IQ S z u
  let V : CPhase E × CPhase F := mfderiv IS IQ S z v
  have hU : mfderiv IQ JQ L z' U = (D₁ U.1,D₂ U.2) :=
    congrArg (fun D : (CPhase E × CPhase F) →L[ℝ] (CPhase E × CPhase F) => D U) hl
  have hV : mfderiv IQ JQ L z' V = (D₁ V.1,D₂ V.2) :=
    congrArg (fun D : (CPhase E × CPhase F) →L[ℝ] (CPhase E × CPhase F) => D V) hl
  change canonicalPhase (mfderiv IS JP K z u) (mfderiv IS JP K z v) =
    canonicalPhase (mfderiv IQ JQ L z' U).1 (mfderiv IQ JQ L z' V).1 +
      canonicalPhase (mfderiv IQ JQ L z' U).2 (mfderiv IQ JQ L z' V).2 at h
  rw [hU,hV] at h
  exact h

#print axioms nativeProductCot_chart_jet_blocks
#print axioms nativeCotangentProduct_canonical_sum_of_actual_factor_pulls
end CannasHarness.Smooth.Ch04ActualCotangentProduct
