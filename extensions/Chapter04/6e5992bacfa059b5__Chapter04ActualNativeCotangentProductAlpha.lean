import CannasHarness.Chapter04ActualNativeCotangentProductDiffeomorph
import CannasHarness.Chapter18ActualNativeCotangentZeroTimeGerm

/-! Intrinsic alpha on exactly the three original native total
spaces. The alpha splitting is a statement about the true manifold
derivatives of the two old projections, not just phase coordinates.
The actual native product is reused after independent verification. -/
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

theorem nativeSplit_alpha_left_projection (z : TS) :
    (mfderiv IA IE (fun v : TA => v.proj) (cotProductSplit z).1).comp
      (mfderiv IS IA (fun v : TS => (cotProductSplit v).1) z) =
    (ContinuousLinearMap.fst ℝ E F).comp
      (mfderiv IS IB (fun v : TS => v.proj) z) := by
  let A := fun v : TA => v.proj
  let B := fun v : TS => v.proj
  let g := fun v : TS => (cotProductSplit v).1
  let p := Prod.fst (α := X) (β := Y)
  have hA : ContMDiff IA IE ∞ A := Bundle.contMDiff_proj (fun x : X => CotFiber (E := E) x)
  have hB : ContMDiff IS IB ∞ B := Bundle.contMDiff_proj (fun x : X×Y => CotFiber (E := E×F) x)
  have hg : ContMDiff IS IA ∞ g := contMDiff_fst.comp cotProductSplit_contMDiff
  have hp : ContMDiff IB IE ∞ p := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hpred : (mfderiv IB IE p (B z) : E×F →L[ℝ] E) =
      ContinuousLinearMap.fst ℝ E F := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have he : A ∘ g = p ∘ B := rfl
  have h1 := mfderiv_comp z ((hA (g z)).mdifferentiableAt (by simp))
    ((hg z).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp z ((hp (B z)).mdifferentiableAt (by simp))
    ((hB z).mdifferentiableAt (by simp))
  have heD : (mfderiv IS IE (A ∘ g) z : CPhase (E×F) →L[ℝ] E) = mfderiv IS IE (p ∘ B) z :=
    mfderiv_congr he
  rw [hpred] at h2
  exact h1.symm.trans (heD.trans h2)

theorem nativeSplit_alpha_right_projection (z : TS) :
    (mfderiv IC IF (fun v : TB => v.proj) (cotProductSplit z).2).comp
      (mfderiv IS IC (fun v : TS => (cotProductSplit v).2) z) =
    (ContinuousLinearMap.snd ℝ E F).comp
      (mfderiv IS IB (fun v : TS => v.proj) z) := by
  let A := fun v : TB => v.proj
  let B := fun v : TS => v.proj
  let g := fun v : TS => (cotProductSplit v).2
  let p := Prod.snd (α := X) (β := Y)
  have hA : ContMDiff IC IF ∞ A := Bundle.contMDiff_proj (fun x : Y => CotFiber (E := F) x)
  have hB : ContMDiff IS IB ∞ B := Bundle.contMDiff_proj (fun x : X×Y => CotFiber (E := E×F) x)
  have hg : ContMDiff IS IC ∞ g := contMDiff_snd.comp cotProductSplit_contMDiff
  have hp : ContMDiff IB IF ∞ p := by rw [modelWithCornersSelf_prod]; exact contMDiff_snd
  have hpred : (mfderiv IB IF p (B z) : E×F →L[ℝ] F) =
      ContinuousLinearMap.snd ℝ E F := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have he : A ∘ g = p ∘ B := rfl
  have h1 := mfderiv_comp z ((hA (g z)).mdifferentiableAt (by simp))
    ((hg z).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp z ((hp (B z)).mdifferentiableAt (by simp))
    ((hB z).mdifferentiableAt (by simp))
  have heD : (mfderiv IS IF (A ∘ g) z : CPhase (E×F) →L[ℝ] F) = mfderiv IS IF (p ∘ B) z :=
    mfderiv_congr he
  rw [hpred] at h2
  exact h1.symm.trans (heD.trans h2)

theorem nativeCotangentProduct_tautological_split (z : TS) (u : TangentSpace IS z) :
    nativeCotangentClockTautological z u =
      nativeCotangentClockTautological (cotProductSplit z).1
        (mfderiv IS IA (fun v : TS => (cotProductSplit v).1) z u) +
      nativeCotangentClockTautological (cotProductSplit z).2
        (mfderiv IS IC (fun v : TS => (cotProductSplit v).2) z u) := by
  let p : CDual (E×F) := z.snd
  let w : E×F := mfderiv IS IB (fun v : TS => v.proj) z u
  have hX := congrArg (fun L : CPhase (E×F) →L[ℝ] E => L u)
    (nativeSplit_alpha_left_projection z)
  have hY := congrArg (fun L : CPhase (E×F) →L[ℝ] F => L u)
    (nativeSplit_alpha_right_projection z)
  change mfderiv IA IE (fun v : TA => v.proj) (cotProductSplit z).1
    (mfderiv IS IA (fun v : TS => (cotProductSplit v).1) z u) = w.1 at hX
  change mfderiv IC IF (fun v : TB => v.proj) (cotProductSplit z).2
    (mfderiv IS IC (fun v : TS => (cotProductSplit v).2) z u) = w.2 at hY
  change p w = (dualSplit p).1
    (mfderiv IA IE (fun v : TA => v.proj) (cotProductSplit z).1
      (mfderiv IS IA (fun v : TS => (cotProductSplit v).1) z u)) +
    (dualSplit p).2
      (mfderiv IC IF (fun v : TB => v.proj) (cotProductSplit z).2
        (mfderiv IS IC (fun v : TS => (cotProductSplit v).2) z u))
  rw [hX,hY]
  exact dual_eval_decompose p w

#print axioms nativeSplit_alpha_left_projection
#print axioms nativeSplit_alpha_right_projection
#print axioms nativeCotangentProduct_tautological_split
end CannasHarness.Smooth.Ch04ActualCotangentProduct
