import CannasHarness.Chapter04ActualNativeCotangentProductDiffeomorph
import CannasHarness.Chapter18ActualCotangentClockHamiltonian

/-! Genuine differential of the actual same-chart split, and the
literal signed canonical two-form on the three native cotangent
bundle charts, using the exact independently verified product atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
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

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,E×F)
local notation "TA" => NativeCot (E := E) (M := X)
local notation "TB" => NativeCot (E := F) (M := Y)
local notation "TS" => NativeCot (E := E×F) (M := X×Y)
local notation "IA" => ModelWithCorners.prod IE 𝓘(ℝ,CDual E)
local notation "IC" => ModelWithCorners.prod IF 𝓘(ℝ,CDual F)
local notation "IS" => ModelWithCorners.prod IB 𝓘(ℝ,CDual (E×F))
local notation "IQ" => ModelWithCorners.prod IA IC
local notation "JP" => 𝓘(ℝ,CPhase (E×F))
local notation "JQ" => 𝓘(ℝ,CPhase E × CPhase F)

theorem nativeCotangentProduct_split_jet (a : X) (b : Y) (z : TS)
    (hz : z.proj ∈ cotProductMarked (E := E) (F := F) a b) :
    let K := cotExtChart (E := E×F) (a,b)
    let L := (cotExtChart (E := E) a).prod (cotExtChart (E := F) b)
    (mfderiv IQ JQ L (cotProductSplit z)).comp (mfderiv IS IQ cotProductSplit z) =
      (splitPhaseCLM (E := E) (F := F)).comp (mfderiv IS JP K z) := by
  let K := cotExtChart (E := E×F) (a,b)
  let L := (cotExtChart (E := E) a).prod (cotExtChart (E := F) b)
  let S : TS → TA × TB := cotProductSplit
  let J : CPhase (E×F) →L[ℝ] CPhase E × CPhase F := splitPhaseCLM
  have hKsrc : z ∈ K.source := cotProduct_ext_source a b z hz
  have hKo : IsOpen K.source := isOpen_extChartAt_source _
  have hK : MDifferentiableAt IS JP K z :=
    (cotActualExt_smoothAt_source IS (zeroCot (E := E×F) (a,b)) z hKsrc).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt IS IQ S z :=
    ((cotProductSplit_contMDiff (E := E) (F := F) z)).mdifferentiableAt (by simp)
  have hl : S z ∈ L.source :=
    ⟨cotSingle_ext_source a (S z).1 hz.1,cotSingle_ext_source b (S z).2 hz.2⟩
  have he : extChartAt IQ (zeroCot (E := E) a,zeroCot (E := F) b) = L :=
    cotProduct_target_chart a b
  have hL : MDifferentiableAt IQ JQ L (S z) := by
    rw [← he] at hl ⊢
    exact (cotActualExt_smoothAt_source IQ (zeroCot (E := E) a,zeroCot (E := F) b)
      (S z) hl).mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt JP JQ J (K z) := J.differentiableAt.mdifferentiableAt
  have hE : L ∘ S =ᶠ[𝓝 z] (J : CPhase (E×F) → CPhase E × CPhase F) ∘ K := by
    filter_upwards [hKo.mem_nhds hKsrc] with y hy
    exact cotProductSplit_in_chart a b y ((cotActualExt_source_iff (a,b) y).1 hy)
  have hD : (mfderiv JP JQ J (K z) : CPhase (E×F) →L[ℝ] (CPhase E × CPhase F)) = J :=
    mfderiv_eq_fderiv.trans J.hasFDerivAt.fderiv
  have heD :
      (mfderiv IS JQ (L ∘ S) z : CPhase (E×F) →L[ℝ] (CPhase E × CPhase F)) =
        mfderiv IS JQ ((J : CPhase (E×F) → CPhase E × CPhase F) ∘ K) z := hE.mfderiv_eq
  exact (mfderiv_comp z hL hS).symm.trans (heD.trans
    ((mfderiv_comp z hJ hK).trans
      (congrArg (fun U : CPhase (E×F) →L[ℝ] (CPhase E × CPhase F) =>
        U.comp (mfderiv IS JP K z)) hD)))

theorem nativeCotangentProduct_canonical_split_in_charts (a : X) (b : Y) (z : TS)
    (hz : z.proj ∈ cotProductMarked (E := E) (F := F) a b) (u v : TangentSpace IS z) :
    let K := cotExtChart (E := E×F) (a,b)
    let L := (cotExtChart (E := E) a).prod (cotExtChart (E := F) b)
    let W (w : TangentSpace IS z) := mfderiv IQ JQ L (cotProductSplit z)
      (mfderiv IS IQ cotProductSplit z w)
    canonicalPhase (mfderiv IS JP K z u) (mfderiv IS JP K z v) =
      canonicalPhase (W u).1 (W v).1 + canonicalPhase (W u).2 (W v).2 := by
  have h := nativeCotangentProduct_split_jet a b z hz
  let K := cotExtChart (E := E×F) (a,b)
  let L := (cotExtChart (E := E) a).prod (cotExtChart (E := F) b)
  let W (w : CPhase (E×F)) :=
    mfderiv IQ JQ L (cotProductSplit z) (mfderiv IS IQ cotProductSplit z w)
  have hW (w : CPhase (E×F)) : W w = splitPhaseCLM (mfderiv IS JP K z w) :=
    congrArg (fun Q : CPhase (E×F) →L[ℝ] (CPhase E × CPhase F) => Q w) h
  change canonicalPhase (mfderiv IS JP K z u) (mfderiv IS JP K z v) =
    canonicalPhase (W u).1 (W v).1 + canonicalPhase (W u).2 (W v).2
  rw [hW u,hW v]
  exact canonicalPhase_split _ _

/-- The one scalar convention used above is definitionally the
accepted native cotangent canonical coefficient and hence literally
minus the derivative of its tautological coefficient. -/
theorem nativeProductCanonical_model_eq_negative_exterior (z u v : CPhase (E×F)) :
    canonicalPhase u v =
      fderiv ℝ (bookTautological (E := E×F)) z v u -
        fderiv ℝ (bookTautological (E := E×F)) z u v :=
  bookCanonical_eq_negative_exterior z u v

#print axioms nativeProductCanonical_model_eq_negative_exterior
#print axioms nativeCotangentProduct_split_jet
#print axioms nativeCotangentProduct_canonical_split_in_charts
end CannasHarness.Smooth.Ch04ActualCotangentProduct
