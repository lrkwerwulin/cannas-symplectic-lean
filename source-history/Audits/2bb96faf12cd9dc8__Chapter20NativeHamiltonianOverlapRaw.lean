import CannasHarness.Chapter20NativeHamiltonianOverlap

/- Literal independent patch inputs, same original carrier and derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Bundle
open scoped ContDiff Manifold

namespace CannasHarness.RAW.Chapter20NativeHamiltonianOverlap

open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20NativeFiberLegendre
open CannasHarness.Chapter20NativeLegendrePartial
open CannasHarness.Chapter20NativeHamiltonianPatch
open CannasHarness.Chapter20NativeHamiltonianOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "D" => E →L[ℝ] ℝ
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,D)
local notation "TR" => TangentBundle IE M
local notation "CR" => NativeCot (E := E) (M := M)

theorem raw_independent_conditions_same_native_inverse_and_H
    (p q : M) (F : TR → ℝ)
    (hp : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (extChartAt IT (zeroTan (E := E) p)).source)
    (hbp : FibersBijective (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm))
    (hrp : FibersRegular (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm))
    (hq : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (extChartAt IT (zeroTan (E := E) q)).source)
    (hbq : FibersBijective (chartAt E q).target (F ∘ (extChartAt IT (zeroTan (E := E) q)).symm))
    (hrq : FibersRegular (chartAt E q).target (F ∘ (extChartAt IT (zeroTan (E := E) q)).symm))
    (w : CR) (hwp : w.proj ∈ (chartAt E p).source) (hwq : w.proj ∈ (chartAt E q).source) :
    (nativeLegendrePatch p F hp hbp hrp).symm w = (nativeLegendrePatch q F hq hbq hrq).symm w ∧
    nativeHamiltonianPatch p F hp hbp hrp w = nativeHamiltonianPatch q F hq hbq hrq w ∧
    mfderiv IC 𝓘(ℝ,ℝ) (nativeHamiltonianPatch p F hp hbp hrp : CR → ℝ) w =
      mfderiv IC 𝓘(ℝ,ℝ) (nativeHamiltonianPatch q F hq hbq hrq : CR → ℝ) w := by
  let a : PatchData (E := E) (M := M) F := ⟨p,hp,hbp,hrp⟩
  let b : PatchData (E := E) (M := M) F := ⟨q,hq,hbq,hrq⟩
  have h : w ∈ a.overlap b := ⟨hwp,hwq⟩
  exact ⟨a.inverse_agrees_on_overlap b w h,a.native_H_agrees_on_overlap b w h,
    a.native_H_mfderiv_agrees_on_overlap b w h⟩

theorem raw_two_actual_chart_differentials_on_same_cotangent_tangent_fiber
    {F : TR → ℝ} (a b : PatchData (E := E) (M := M) F) (w : CR)
    (ha : w.proj ∈ (chartAt E a.center).source) (hb : w.proj ∈ (chartAt E b.center).source) :
    let C₁ : CR → E × D := extChartAt IC (zeroCot (E := E) a.center)
    let C₂ : CR → E × D := extChartAt IC (zeroCot (E := E) b.center)
    let K₁ := hamiltonianOn (chartAt E a.center).target
      (F ∘ (extChartAt IT (zeroTan (E := E) a.center)).symm) a.fibersBijective
    let K₂ := hamiltonianOn (chartAt E b.center).target
      (F ∘ (extChartAt IT (zeroTan (E := E) b.center)).symm) b.fibersBijective
    (fderiv ℝ K₁ (C₁ w)).comp (mfderiv IC 𝓘(ℝ,E × D) C₁ w) =
      (fderiv ℝ K₂ (C₂ w)).comp (mfderiv IC 𝓘(ℝ,E × D) C₂ w) :=
  a.both_actual_chart_differentials_agree b w ⟨ha,hb⟩

#print axioms raw_independent_conditions_same_native_inverse_and_H
#print axioms raw_two_actual_chart_differentials_on_same_cotangent_tangent_fiber

end CannasHarness.RAW.Chapter20NativeHamiltonianOverlap
