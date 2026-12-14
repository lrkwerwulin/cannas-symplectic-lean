import CannasHarness.Chapter17ActualKahlerComplexProductAtlas
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Literal projection pullbacks on the genuine Cartesian product. The
native chart pullback and signed exterior use continuous bilinear coefficients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch17ActualKahlerProduct

open ContinuousLinearMap

abbrev RealPairing (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

abbrev NativePairing (V M : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] :=
  (p : M) → TangentSpace 𝓘(ℝ,V) p →L[ℝ] TangentSpace 𝓘(ℝ,V) p →L[ℝ] ℝ

section LinearModel

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Continuous linear pullback on the space of coefficients, not just on pointwise evaluations. -/
def pairingPullbackL (f : F →L[ℝ] E) (g : G →L[ℝ] E) :
    RealPairing E →L[ℝ] F →L[ℝ] G →L[ℝ] ℝ :=
  let K : (E →L[ℝ] ℝ) →L[ℝ] G →L[ℝ] ℝ := (compL ℝ G E ℝ).flip g
  let L : RealPairing E →L[ℝ] E →L[ℝ] G →L[ℝ] ℝ :=
    compL ℝ E (E →L[ℝ] ℝ) (G →L[ℝ] ℝ) K
  let H : (E →L[ℝ] G →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] G →L[ℝ] ℝ :=
    (compL ℝ F E (G →L[ℝ] ℝ)).flip f
  H.comp L

theorem pairingPullbackL_apply (f : F →L[ℝ] E) (g : G →L[ℝ] E)
    (B : RealPairing E) (u : F) (v : G) :
    pairingPullbackL f g B u v = B (f u) (g v) := rfl

end LinearModel

section SplitCoefficients

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeSplitCoefficients (A : E → RealPairing E) (B : F → RealPairing F)
    (z : E × F) : RealPairing (E × F) :=
  pairingPullbackL (fst ℝ E F) (fst ℝ E F) (A z.1) +
    pairingPullbackL (snd ℝ E F) (snd ℝ E F) (B z.2)

theorem nativeSplitCoefficients_smooth (A : E → RealPairing E) (B : F → RealPairing F)
    {U : Set E} {V : Set F} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B V) :
    ContDiffOn ℝ ∞ (nativeSplitCoefficients A B) (U ×ˢ V) := by
  let f : E × F →L[ℝ] E := fst ℝ E F
  let g : E × F →L[ℝ] F := snd ℝ E F
  let P₁ : RealPairing E →L[ℝ] RealPairing (E × F) := pairingPullbackL f f
  let P₂ : RealPairing F →L[ℝ] RealPairing (E × F) := pairingPullbackL g g
  have ha : MapsTo f (U ×ˢ V) U := fun _ x => x.1
  have hb : MapsTo g (U ×ˢ V) V := fun _ x => x.2
  have hL : ContDiffOn ℝ ∞ (A ∘ f) (U ×ˢ V) := hA.comp f.contDiff.contDiffOn ha
  have hR : ContDiffOn ℝ ∞ (B ∘ g) (U ×ˢ V) := hB.comp g.contDiff.contDiffOn hb
  have hP₁ : ContDiff ℝ ∞ (P₁ : RealPairing E → RealPairing (E × F)) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=RealPairing E) (F:=RealPairing (E × F)) (n:=∞) P₁
  have hP₂ : ContDiff ℝ ∞ (P₂ : RealPairing F → RealPairing (E × F)) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=RealPairing F) (F:=RealPairing (E × F)) (n:=∞) P₂
  have h₁ : ContDiffOn ℝ ∞ (P₁ ∘ A ∘ f) (U ×ˢ V) := ContDiff.comp_contDiffOn hP₁ hL
  have h₂ : ContDiffOn ℝ ∞ (P₂ ∘ B ∘ g) (U ×ˢ V) := ContDiff.comp_contDiffOn hP₂ hR
  exact h₁.add h₂

theorem nativeSplitCoefficients_fderiv_slots (A : E → RealPairing E) (B : F → RealPairing F)
    (z u v w : E × F) (hA : DifferentiableAt ℝ A z.1) (hB : DifferentiableAt ℝ B z.2) :
    fderiv ℝ (nativeSplitCoefficients A B) z u v w =
      fderiv ℝ A z.1 u.1 v.1 w.1 + fderiv ℝ B z.2 u.2 v.2 w.2 := by
  let f : E × F →L[ℝ] E := fst ℝ E F
  let g : E × F →L[ℝ] F := snd ℝ E F
  let P₁ : RealPairing E →L[ℝ] RealPairing (E × F) := pairingPullbackL f f
  let P₂ : RealPairing F →L[ℝ] RealPairing (E × F) := pairingPullbackL g g
  let dA : E →L[ℝ] RealPairing E := fderiv ℝ A z.1
  let dB : F →L[ℝ] RealPairing F := fderiv ℝ B z.2
  have hfa : HasFDerivAt (f : E × F → E) f z := ContinuousLinearMap.hasFDerivAt f
  have hga : HasFDerivAt (g : E × F → F) g z := ContinuousLinearMap.hasFDerivAt g
  have hda : HasFDerivAt A dA (f z) := hA.hasFDerivAt
  have hdb : HasFDerivAt B dB (g z) := hB.hasFDerivAt
  have h₁a : HasFDerivAt (A ∘ f) (dA.comp f) z := HasFDerivAt.comp (f:=(f : E × F → E)) (f':=f) (g:=A) (g':=dA) z hda hfa
  have h₂a : HasFDerivAt (B ∘ g) (dB.comp g) z := HasFDerivAt.comp (f:=(g : E × F → F)) (f':=g) (g:=B) (g':=dB) z hdb hga
  have hP₁ : HasFDerivAt (P₁ : RealPairing E → RealPairing (E × F)) P₁ (A (f z)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=RealPairing E) (F:=RealPairing (E × F)) (x:=A (f z)) P₁
  have hP₂ : HasFDerivAt (P₂ : RealPairing F → RealPairing (E × F)) P₂ (B (g z)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=RealPairing F) (F:=RealPairing (E × F)) (x:=B (g z)) P₂
  have h₁ : HasFDerivAt (P₁ ∘ A ∘ f) (P₁.comp (dA.comp f)) z := HasFDerivAt.comp (𝕜:=ℝ) (E:=E × F) (F:=RealPairing E) (G:=RealPairing (E × F)) (f:=A ∘ f) (f':=dA.comp f) (g:=(P₁ : RealPairing E → RealPairing (E × F))) (g':=P₁) z hP₁ h₁a
  have h₂ : HasFDerivAt (P₂ ∘ B ∘ g) (P₂.comp (dB.comp g)) z := HasFDerivAt.comp (𝕜:=ℝ) (E:=E × F) (F:=RealPairing F) (G:=RealPairing (E × F)) (f:=B ∘ g) (f':=dB.comp g) (g:=(P₂ : RealPairing F → RealPairing (E × F))) (g':=P₂) z hP₂ h₂a
  have hadd := HasFDerivAt.add (𝕜:=ℝ) (E:=E × F) (F:=RealPairing (E × F))
    (f':=P₁.comp (dA.comp f)) (g':=P₂.comp (dB.comp g)) (x:=z) h₁ h₂
  have hder := HasFDerivAt.fderiv (𝕜:=ℝ) (E:=E × F) (F:=RealPairing (E × F)) hadd
  exact congrArg (fun K : (E × F) →L[ℝ] RealPairing (E × F) => K u v w) hder

end SplitCoefficients

section NativeCharts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

def nativeChartPairing (A : NativePairing E M) (a : M) (x : E) : RealPairing E :=
  let c := chartAt E a
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm x
  let B : RealPairing E := A (c.symm x)
  B.bilinearComp D D

theorem nativeChartPairing_eval (A : NativePairing E M) (a : M) (x u v : E) :
    let c := chartAt E a
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm x
    nativeChartPairing A a x u v = A (c.symm x) (D u) (D v) := rfl

def chartCyclicExterior (B : E → RealPairing E) (x u v w : E) : ℝ :=
  fderiv ℝ B x u v w - fderiv ℝ B x v u w + fderiv ℝ B x w u v

def NativeChartSmooth (A : NativePairing E M) : Prop :=
  ∀ a, ContDiffOn ℝ ∞ (nativeChartPairing A a) (chartAt E a).target

def NativeChartClosed (A : NativePairing E M) : Prop :=
  ∀ a x, x ∈ (chartAt E a).target → ∀ u v w, chartCyclicExterior (nativeChartPairing A a) x u v w = 0

end NativeCharts

section Product

variable {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,E × F)

def nativeProductPairing (A : NativePairing E M) (B : NativePairing F N) :
    NativePairing (E × F) (M × N) := fun p =>
  let D₁ : (E × F) →L[ℝ] E := mfderiv IP IE (@Prod.fst M N) p
  let D₂ : (E × F) →L[ℝ] F := mfderiv IP IF (@Prod.snd M N) p
  let L : RealPairing E := A p.1
  let R : RealPairing F := B p.2
  show RealPairing (E × F) from L.bilinearComp D₁ D₁ + R.bilinearComp D₂ D₂

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem nativeKahlerProduct_fst_derivative (p : M × N) :
    (mfderiv IP IE (@Prod.fst M N) p : E × F →L[ℝ] E) = fst ℝ E F := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem nativeKahlerProduct_snd_derivative (p : M × N) :
    (mfderiv IP IF (@Prod.snd M N) p : E × F →L[ℝ] F) = snd ℝ E F := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_snd

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem nativeProductPairing_eval (A : NativePairing E M) (B : NativePairing F N)
    (p : M × N) (u v : E × F) :
    nativeProductPairing A B p u v = A p.1 u.1 v.1 + B p.2 u.2 v.2 := by
  let d₁ : E × F →L[ℝ] E := mfderiv IP IE (@Prod.fst M N) p
  let d₂ : E × F →L[ℝ] F := mfderiv IP IF (@Prod.snd M N) p
  change A p.1 (d₁ u) (d₁ v) + B p.2 (d₂ u) (d₂ v) = _
  rw [show d₁ = fst ℝ E F from nativeKahlerProduct_fst_derivative p,
    show d₂ = snd ℝ E F from nativeKahlerProduct_snd_derivative p]
  rfl

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem nativeProductChartTarget (a : M × N) :
    (chartAt (E × F) a).target = (chartAt E a.1).target ×ˢ (chartAt F a.2).target := by
  rw [nativeProductChartAt,OpenPartialHomeomorph.prod_target]

end Product

#print axioms pairingPullbackL_apply
#print axioms nativeSplitCoefficients_smooth
#print axioms nativeSplitCoefficients_fderiv_slots
#print axioms nativeChartPairing_eval
#print axioms nativeKahlerProduct_fst_derivative
#print axioms nativeKahlerProduct_snd_derivative
#print axioms nativeProductPairing_eval
#print axioms nativeProductChartTarget

end CannasHarness.Ch17ActualKahlerProduct
