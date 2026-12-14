import CannasHarness.Chapter17ActualKahlerNativeProductForm

/-! Actual inverse product chart jets and closedness of the split tensor,
with genuine chart maps and their actual manifold derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch17ActualKahlerProduct

open ContinuousLinearMap

section Product

variable {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,E × F)

variable [CompleteSpace E] [CompleteSpace F]
    [IsManifold 𝓘(ℂ,E) ω M] [IsManifold 𝓘(ℂ,F) ω N]

theorem nativeKahlerProduct_invc_derivative (a : M × N) (z : E × F)
    (hz : z ∈ (chartAt (E × F) a).target) :
    let d : E × F →L[ℝ] E × F := mfderiv IP IP (chartAt (E × F) a).symm z
    let d₁ : E →L[ℝ] E := mfderiv IE IE (chartAt E a.1).symm z.1
    let d₂ : F →L[ℝ] F := mfderiv IF IF (chartAt F a.2).symm z.2
    (fst ℝ E F).comp d = d₁.comp (fst ℝ E F) ∧
    (snd ℝ E F).comp d = d₂.comp (snd ℝ E F) := by
  letI : IsManifold IE ∞ M := nativeRealManifoldOfComplex
  letI : IsManifold IF ∞ N := nativeRealManifoldOfComplex
  let C := chartAt (E × F) a
  let C₁ := chartAt E a.1
  let C₂ := chartAt F a.2
  let f : E → M := C₁.symm
  let g : F → N := C₂.symm
  have hz' : z.1 ∈ C₁.target ∧ z.2 ∈ C₂.target := by rwa [nativeProductChartTarget] at hz
  have hf : MDifferentiableAt IE IE f z.1 :=
    (mdifferentiable_chart (I:=IE) a.1).mdifferentiableAt_symm hz'.1
  have hg : MDifferentiableAt IF IF g z.2 :=
    (mdifferentiable_chart (I:=IF) a.2).mdifferentiableAt_symm hz'.2
  let D₁ : E →L[ℝ] E := mfderiv IE IE f z.1
  let D₂ : F →L[ℝ] F := mfderiv IF IF g z.2
  have hj : (mfderiv (ModelWithCorners.prod IE IF) (ModelWithCorners.prod IE IF) (Prod.map f g) z : E × F →L[ℝ] E × F) =
      D₁.prodMap D₂ := mfderiv_prodMap hf hg
  rw [chartedSpaceSelf_prod] at hj
  rw [← modelWithCornersSelf_prod] at hj
  have heq : (C.symm : E × F → M × N) = Prod.map f g := rfl
  rw [← heq] at hj
  let D : E × F →L[ℝ] E × F := mfderiv IP IP C.symm z
  change (fst ℝ E F).comp D = D₁.comp (fst ℝ E F) ∧
    (snd ℝ E F).comp D = D₂.comp (snd ℝ E F)
  change D = D₁.prodMap D₂ at hj
  rw [hj]
  exact ⟨rfl,rfl⟩

theorem nativeProductChartPairing_exact (A : NativePairing E M) (B : NativePairing F N)
    (a : M × N) (z : E × F) (hz : z ∈ (chartAt (E × F) a).target) :
    nativeChartPairing (nativeProductPairing A B) a z =
      nativeSplitCoefficients (nativeChartPairing A a.1) (nativeChartPairing B a.2) z := by
  let C := chartAt (E × F) a
  let L := chartAt E a.1
  let R := chartAt F a.2
  let D : E × F →L[ℝ] E × F := mfderiv IP IP C.symm z
  let DL : E →L[ℝ] E := mfderiv IE IE L.symm z.1
  let DR : F →L[ℝ] F := mfderiv IF IF R.symm z.2
  have hD : (fst ℝ E F).comp D = DL.comp (fst ℝ E F) ∧
      (snd ℝ E F).comp D = DR.comp (snd ℝ E F) := nativeKahlerProduct_invc_derivative a z hz
  have hL (u : E × F) : (D u).1 = DL u.1 :=
    congrArg (fun B : (E × F) →L[ℝ] E => B u) hD.1
  have hR (u : E × F) : (D u).2 = DR u.2 :=
    congrArg (fun B : (E × F) →L[ℝ] F => B u) hD.2
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change nativeProductPairing A B (C.symm z) (D u) (D v) =
    A (L.symm z.1) (DL u.1) (DL v.1) + B (R.symm z.2) (DR u.2) (DR v.2)
  rw [nativeProductPairing_eval,hL,hL,hR,hR]
  rfl

theorem nativeProductPairing_smooth (A : NativePairing E M) (B : NativePairing F N)
    (hA : NativeChartSmooth A) (hB : NativeChartSmooth B) :
    NativeChartSmooth (nativeProductPairing A B) := by
  intro a
  have hs : ContDiffOn ℝ ∞
      (nativeSplitCoefficients (nativeChartPairing A a.1) (nativeChartPairing B a.2))
      (chartAt (E × F) a).target := by
    rw [nativeProductChartTarget]
    exact nativeSplitCoefficients_smooth _ _ (hA a.1) (hB a.2)
  exact hs.congr (nativeProductChartPairing_exact A B a)

theorem nativeProductPairing_closed (A : NativePairing E M) (B : NativePairing F N)
    (hA : NativeChartSmooth A) (hB : NativeChartSmooth B)
    (hAc : NativeChartClosed A) (hBc : NativeChartClosed B) :
    NativeChartClosed (nativeProductPairing A B) := by
  intro a z hz u v w
  let L := nativeChartPairing A a.1
  let R := nativeChartPairing B a.2
  have hz' : z.1 ∈ (chartAt E a.1).target ∧ z.2 ∈ (chartAt F a.2).target := by
    rwa [nativeProductChartTarget] at hz
  have hL : DifferentiableAt ℝ L z.1 :=
    ((hA a.1 z.1 hz'.1).contDiffAt ((chartAt E a.1).open_target.mem_nhds hz'.1)).differentiableAt (by simp)
  have hR : DifferentiableAt ℝ R z.2 :=
    ((hB a.2 z.2 hz'.2).contDiffAt ((chartAt F a.2).open_target.mem_nhds hz'.2)).differentiableAt (by simp)
  have hEq : nativeChartPairing (nativeProductPairing A B) a =ᶠ[𝓝 z] nativeSplitCoefficients L R := by
    filter_upwards [(chartAt (E × F) a).open_target.mem_nhds hz] with y hy
    exact nativeProductChartPairing_exact A B a y hy
  rw [chartCyclicExterior,hEq.fderiv_eq,nativeSplitCoefficients_fderiv_slots _ _ _ _ _ _ hL hR,
    nativeSplitCoefficients_fderiv_slots _ _ _ _ _ _ hL hR,
    nativeSplitCoefficients_fderiv_slots _ _ _ _ _ _ hL hR]
  have hL0 : chartCyclicExterior L z.1 u.1 v.1 w.1 = 0 :=
    hAc a.1 z.1 hz'.1 u.1 v.1 w.1
  have hR0 : chartCyclicExterior R z.2 u.2 v.2 w.2 = 0 :=
    hBc a.2 z.2 hz'.2 u.2 v.2 w.2
  unfold chartCyclicExterior at hL0 hR0
  linarith only [hL0,hR0]

end Product

#print axioms nativeKahlerProduct_invc_derivative
#print axioms nativeProductChartPairing_exact
#print axioms nativeProductPairing_smooth
#print axioms nativeProductPairing_closed

end CannasHarness.Ch17ActualKahlerProduct
