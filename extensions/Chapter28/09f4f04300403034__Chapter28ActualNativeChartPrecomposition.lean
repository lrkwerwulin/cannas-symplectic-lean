import CannasHarness.Chapter28ActualOrbitTensorFromCenter

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeChartPrecomposition
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitTensorFromCenter

variable {D E X M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace D X]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₓ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)

/-- The genuine native chart after precomposition by the actual
ambient source diffeomorphism. The inverse is the actual backwards
chart followed by the native inverse, with the same original target. -/
def actualNativeChartPrecompose (C : Diffeomorph Iₓ Iₓ X X ∞) (e : PartialDiffeomorph Iₓ Iₘ X M ∞) :
    PartialDiffeomorph Iₓ Iₘ X M ∞ := by
  let P : PartialEquiv X M := PartialEquiv.trans C.toHomeomorph.toPartialEquiv e.toPartialEquiv
  have hs : P.source=(C:X→X) ⁻¹' e.source := by
    unfold P
    rw [PartialEquiv.trans_source]
    exact univ_inter _
  have ht : P.target=e.target := by
    unfold P
    rw [PartialEquiv.trans_target]
    change e.target∩((e.toPartialEquiv.symm:M→X) ⁻¹' (univ:Set X))=e.target
    rw [preimage_univ,inter_univ]
  refine ⟨P,hs.symm ▸ e.open_source.preimage C.continuous,ht.symm ▸ e.open_target,?_,?_⟩
  · change ContMDiffOn Iₓ Iₘ ∞ ((e:X→M) ∘ (C:X→X)) P.source
    rw [hs]
    exact e.contMDiffOn_toFun.comp C.contMDiff.contMDiffOn (fun _ hx↦hx)
  · change ContMDiffOn Iₘ Iₓ ∞ ((C.symm:X→X) ∘ (e.toPartialEquiv.symm:M→X)) P.target
    rw [ht]
    exact C.symm.contMDiff.comp_contMDiffOn e.contMDiffOn_invFun

theorem actualNativeChartPrecompose_source (C : Diffeomorph Iₓ Iₓ X X ∞) (e : PartialDiffeomorph Iₓ Iₘ X M ∞) : (actualNativeChartPrecompose C e).source=
    (C:X→X) ⁻¹' e.source := by
  change (PartialEquiv.trans C.toHomeomorph.toPartialEquiv e.toPartialEquiv).source=_
  rw [PartialEquiv.trans_source]
  exact univ_inter _

theorem actualNativeChartPrecompose_target (C : Diffeomorph Iₓ Iₓ X X ∞) (e : PartialDiffeomorph Iₓ Iₘ X M ∞) : (actualNativeChartPrecompose C e).target=e.target := by
  change (PartialEquiv.trans C.toHomeomorph.toPartialEquiv e.toPartialEquiv).target=_
  rw [PartialEquiv.trans_target]
  change e.target∩((e.toPartialEquiv.symm:M→X) ⁻¹' (univ:Set X))=e.target
  rw [preimage_univ,inter_univ]

theorem actualNativeChartPrecompose_apply (C : Diffeomorph Iₓ Iₓ X X ∞) (e : PartialDiffeomorph Iₓ Iₘ X M ∞) (x:X) :
    actualNativeChartPrecompose C e x=e (C x) := rfl

theorem actualNativeChartPrecompose_mfderiv (C : Diffeomorph Iₓ Iₓ X X ∞) (e : PartialDiffeomorph Iₓ Iₘ X M ∞) (x:X) (hx:C x∈e.source) :
    (mfderiv Iₓ Iₘ (actualNativeChartPrecompose C e:X→M) x : D→L[ℝ]E)=
      (mfderiv Iₓ Iₘ (e:X→M) (C x) : D→L[ℝ]E).comp
        (mfderiv Iₓ Iₓ (C:X→X) x) := by
  have he := (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp : (∞:ℕ∞ω)≠0)
  exact mfderiv_comp x he (C.contMDiff.mdifferentiableAt (by simp))

/-- Exact original tensor chain rule under the real chart
composition, using the unmodified native tangent models. -/
theorem actualNativeChartPrecompose_tensor (C : Diffeomorph Iₓ Iₓ X X ∞) (e : PartialDiffeomorph Iₓ Iₘ X M ∞) (η : Form E M 2) (x:X) (hx:C x∈e.source) (u v:D) :
    let d : D→L[ℝ]D := mfderiv Iₓ Iₓ (C:X→X) x
    actualChartTensor (actualNativeChartPrecompose C e) η x u v=
      actualChartTensor e η (C x) (d u) (d v) := by
  let d : D→L[ℝ]D := mfderiv Iₓ Iₓ (C:X→X) x
  change Form.eval₂ η (e (C x))
      ((mfderiv Iₓ Iₘ (actualNativeChartPrecompose C e:X→M) x : D→L[ℝ]E) u)
      ((mfderiv Iₓ Iₘ (actualNativeChartPrecompose C e:X→M) x : D→L[ℝ]E) v)=_
  rw [actualNativeChartPrecompose_mfderiv C e x hx]
  rfl

end CannasHarness.Chapter28ActualNativeChartPrecomposition

